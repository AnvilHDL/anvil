open Lang
open ErrorCollector

(* Endpoints and registers of a process share one namespace. *)
let check_duplicate_names proc_name (header : (string option * endpoint_def ast_node) list) (body : proc_def_body) =
  let declared =
    List.map (fun (file, (ep : endpoint_def ast_node)) -> (ep.d.name, false, file, ep.span)) header
    @ List.concat_map (fun (ch : channel_def ast_node) ->
        [(ch.d.endpoint_left, false, None, ch.span); (ch.d.endpoint_right, false, None, ch.span)]) body.channels
    @ List.map (fun (reg : reg_def ast_node) -> (reg.d.name, true, None, reg.span)) body.regs in
  let report name (reg1, file1, span1) (reg2, file2, span2) : unit =
    let open Except in
    if reg1 <> reg2 then
      raise (TypeError [
        Text (Printf.sprintf "`%s` names both an endpoint and a register in `%s`" name proc_name);
        Label (file1, span1, Printf.sprintf "`%s` is an endpoint here" name);
        Label (file2, span2, Printf.sprintf "`%s` is a register here" name);
        Help "rename the endpoint or the register"])
    else if span1 = span2 then
      raise (TypeError [
        Text (Printf.sprintf "both endpoints of a channel are named `%s` in `%s`" name proc_name);
        Label (file1, span1, "the two endpoints need different names");
        Help "rename one of the two endpoints"])
    else
      let kind = if reg1 then "register" else "endpoint" in
      raise (TypeError [
        Text (Printf.sprintf "%s `%s` is declared more than once in `%s`" kind name proc_name);
        Label (file1, span1, "first declared here");
        Label (file2, span2, "declared again here");
        Help (Printf.sprintf "rename or remove one of the two %ss" kind)])
  in
  ignore (List.fold_left (fun seen (name, is_reg, file, span) ->
    match Utils.StringMap.find_opt name seen with
    | Some first -> report name first (is_reg, file, span); seen
    | None -> Utils.StringMap.add name (is_reg, file, span) seen
  ) Utils.StringMap.empty declared)

(** Check AST for well-formedness *)
let syntax_tree_precheck (_config : Config.compile_config) cunit =
  let open Except in
  (* just check if the channel definitions have well-formed sync modes *)
  List.iter (fun cc ->
    let msg_set = ref Utils.StringSet.empty in
    List.iter (fun (msg : message_def) ->
      if Utils.StringSet.mem msg.name !msg_set then
        raise (TypeError [Text "Duplicate message!"; codespan_local msg.span])
      else (
        msg_set := Utils.StringSet.add msg.name !msg_set
      )
    ) cc.messages;
    List.iter (fun (msg : message_def) ->
      List.iter (fun {lifetime = lt_d; _} ->
        match lt_d.e with
        | `Cycles _ | `Eternal -> ()
        | `Message_with_offset (msg_name, _, _) ->
          if not @@ Utils.StringSet.mem msg_name !msg_set then
            raise (TypeError [Text "Undefined message specified in delay pattern!"; codespan_local msg.span])
      ) msg.sig_types;
      let check_dependent_msg msg_name =
        if msg_name = msg.name then
          raise (TypeError [Text "Self-referential dependent sync mode is not allowed!"; codespan_local msg.span]);
        if not @@ Utils.StringSet.mem msg_name !msg_set then
          raise (TypeError [Text "Undefined message specified in dynamic sync mode!"; codespan_local msg.span])
      in
      match msg.send_sync, msg.recv_sync with
      | Static (o_n, n), Static (o_m, m) ->
        if n <> m || o_n <> o_m then
          raise (TypeError [Text "Static sync mode must be symmetric!"; codespan_local msg.span])
      | Static _, Dependent (msg_name, _)
      | Dependent (msg_name, _), Static _
      | Dynamic, Dependent (msg_name, _) ->
        check_dependent_msg msg_name
      | Dependent _, Dynamic ->
        raise (TypeError [Text "Dependent sync mode cannot be mixed with other sync mode!"; codespan_local msg.span])
      | Dependent (msg1, n1), Dependent (msg2, n2) ->
        if msg1 <> msg2 || n1 <> n2 then
          raise (TypeError [Text "Dependent sync mode must be symmetric!"; codespan_local msg.span]);
        check_dependent_msg msg1
      | _ -> ()
    ) cc.messages
  ) cunit.channel_classes;
  List.iter (fun (proc : proc_def) ->
    match proc.body with
    | Extern _ -> ()
    | Native body -> check_duplicate_names proc.name (List.map (fun ep -> (None, ep)) proc.args) body
  ) cunit.procs
