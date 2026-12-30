//! The elaborated modules kept across builds (#1401): the elaborator's
//! state once a program's imports are loaded, written to `.checkers/elab/`
//! and read back by a later build whose imports are the same, so that
//! only the program's own module is elaborated again.

use super::*;
use crate::persist::{Persist, R, W};

/// The elaborator's state, written whole: every field is listed (a field
/// added and not listed is a compile error). Read back, it is the state
/// written, but for what belongs to the process: its number (`uid`), and
/// caches of what is worked out from addresses or this process's numbers
/// of texts (`module_keys`), worked out again.
impl Persist for Elab {
    fn put(&self, w: &mut W) {
        let Elab {
            g,
            levels,
            modules,
            reexporters,
            sources,
            paths,
            index,
            index_of,
            index_all,
            uid: _,
            decl_at,
            redefined,
            decl_sig,
            def_class,
            diags,
            declaring,
            with_errors,
            given_twice,
            twice_in,
            takes_twice,
            error_free,
            decl_spans,
            seen,
            cur,
            loading,
            base_dir,
            user_modules,
            module_deps,
            instance_deps,
            deps_changes,
            module_pkg,
            deferred,
            // Empty between declarations.
            seq_sites: _,
            seq_kinds: _,
            arith_results,
            ranges,
            joins,
            join_monads,
            last_checked,
            operand_types,
            fn_meta,
            cur_fn,
            cur_const,
            calls,
            dict_for,
            pending_uses,
            def_refs,
            module_fns,
            obligations,
            probes,
            vacuities,
            sig_vacuity,
            iface,
            root,
            refs,
            observed,
            in_tag,
            ctx_missing,
            eq_missing,
            eq_tid,
            tag_calls,
            decl_table,
            dead,
            specs,
            transparent,
            con_invs,
            field_types_at,
            con_teqs,
            class_teqs,
            inst_type_spans,
            givens,
            wanted,
            ty_conds,
            ty_teqs,
            ty_param_typings,
            ty_cond_defer,
            sig_types,
            holder,
            alias_preds,
            bounds,
            known_cache,
            runnable_defs,
            early,
            module_proofs,
            module_keys: _,
            proving,
            ill_sorted,
            alias_teqs,
            result_metas,
            arg_of,
            head_fns,
            in_spec,
            in_proof,
            in_erased,
            in_have,
            ghost_uses,
            desc_reqs,
            dicts_to_describe,
            insts,
            desc_uses,
            desc_reported,
            dict_insts,
            class_call_insts,
            elem_pending,
            pending_bounds,
            pending_inst,
            app_use,
            in_app_head,
            poly_use,
            tail_owes,
            proof_goal,
            admits,
            app_expected,
            value_expected,
            alias_covered,
            operand,
            untyped,
            check_covered,
            head_checks_aliases,
            last_inferred,
            measure_obs,
            rec_calls,
            spec_vias,
            guess_groups,
            guessed,
            ends_everywhere,
            saturated_heads,
            closed_lemmas,
            tests,
            resource_vars,
            local_spans,
            binder_spans,
            lam_domains,
            guard_vars,
            stdlib_mode,
            map_elem_sub,
            use_ctx,
            param_uses,
            body_fns,
            elem_conds,
            elem_cond_at,
            body_elems,
            memberships,
            def_polarity,
            dict_tys,
            dict_ty_at,
            match_span,
            match_binding,
            pm,
            class_defs,
            assoc_defs,
            assoc_edges,
            class_type_preds,
            class_type_checks,
            lemma_stmts,
            class_type_bases_at,
            in_class_type_pred,
            member_heads,
            unmentioned,
            inst_refines,
            transparent_members,
            default_decls,
            default_copies,
            default_defs,
            copy_defs,
            default_ref_spans,
            own_refs,
            copied_from,
            default_refs,
            failed_defaults,
            copy_diags,
            refined_inst_fns,
            pending_class_pres,
            pending_distinct,
            pending_new,
            settled_metas,
            pending_par,
            class_calls,
            alias_dicts,
            class_value_uses,
            class_local_calls,
            sig_inst,
            instance_sig,
            inst_fn_sig,
            sig_lemma,
            inst_implied,
            waiting,
            waiting_late,
            late_refinements,
            mark_wants,
            pending_classes,
            local_class_supers,
            class_mults,
            inst_heads,
            class_types_at_inst,
            part_reported,
            arg_dest,
            once_part,
            once_through,
            lam_body,
            once_lifted,
            once_call,
            no_lift,
            do_line_given,
            do_line_calls,
            own_later,
            own_tyvars,
            resource_uses,
            call_uses,
            copied_in,
            fn_result,
            lam_doms,
            resources_to_show,
            own_generic,
            pending_insts,
            local_ty_params,
            local_ty_headers,
            local_names,
            decl_origin,
            class_methods,
            class_methods_described,
            class_lemmas,
            dict_defs,
            inst_fns,
            cycle_tys,
            inst_member_of,
            instances,
            inst_reqs,
            type_checks,
            type_uses,
            after_type_checks,
            wrong_types,
            taken_defaults,
            type_defaults,
            taken_checks,
            refills,
            default_names,
            refill_at,
            left_to_instances,
            default_dict,
            type_dict_reqs,
            forall_ok,
            cur_hyps,
            name_span,
            do_monad,
            do_last,
            text_override,
            synthetic,
            blamed,
            completion,
            completing
        } = self;
        g.put(w);
        levels.put(w);
        modules.put(w);
        reexporters.put(w);
        sources.put(w);
        paths.put(w);
        index.put(w);
        index_of.put(w);
        index_all.put(w);
        decl_at.put(w);
        redefined.put(w);
        decl_sig.put(w);
        def_class.put(w);
        diags.put(w);
        declaring.put(w);
        with_errors.put(w);
        given_twice.put(w);
        twice_in.put(w);
        takes_twice.put(w);
        error_free.put(w);
        decl_spans.put(w);
        seen.put(w);
        cur.put(w);
        loading.put(w);
        base_dir.put(w);
        user_modules.put(w);
        module_deps.put(w);
        instance_deps.put(w);
        deps_changes.put(w);
        module_pkg.put(w);
        deferred.put(w);
        arith_results.put(w);
        ranges.put(w);
        joins.put(w);
        join_monads.put(w);
        last_checked.put(w);
        operand_types.put(w);
        fn_meta.put(w);
        cur_fn.put(w);
        cur_const.put(w);
        calls.put(w);
        dict_for.put(w);
        pending_uses.put(w);
        def_refs.put(w);
        module_fns.put(w);
        obligations.put(w);
        probes.put(w);
        vacuities.put(w);
        sig_vacuity.put(w);
        iface.put(w);
        root.put(w);
        refs.put(w);
        observed.put(w);
        in_tag.put(w);
        ctx_missing.put(w);
        eq_missing.put(w);
        eq_tid.put(w);
        tag_calls.put(w);
        decl_table.put(w);
        dead.put(w);
        specs.put(w);
        transparent.put(w);
        con_invs.put(w);
        field_types_at.put(w);
        con_teqs.put(w);
        class_teqs.put(w);
        inst_type_spans.put(w);
        givens.put(w);
        wanted.put(w);
        ty_conds.put(w);
        ty_teqs.put(w);
        ty_param_typings.put(w);
        ty_cond_defer.put(w);
        sig_types.put(w);
        holder.put(w);
        alias_preds.put(w);
        bounds.put(w);
        known_cache.put(w);
        runnable_defs.put(w);
        early.put(w);
        module_proofs.put(w);
        proving.put(w);
        ill_sorted.put(w);
        alias_teqs.put(w);
        result_metas.put(w);
        arg_of.put(w);
        head_fns.put(w);
        in_spec.put(w);
        in_proof.put(w);
        in_erased.put(w);
        in_have.put(w);
        ghost_uses.put(w);
        desc_reqs.put(w);
        dicts_to_describe.put(w);
        insts.put(w);
        desc_uses.put(w);
        desc_reported.put(w);
        dict_insts.put(w);
        class_call_insts.put(w);
        elem_pending.put(w);
        pending_bounds.put(w);
        pending_inst.put(w);
        app_use.put(w);
        in_app_head.put(w);
        poly_use.put(w);
        tail_owes.put(w);
        proof_goal.put(w);
        admits.put(w);
        app_expected.put(w);
        value_expected.put(w);
        alias_covered.put(w);
        operand.put(w);
        untyped.put(w);
        check_covered.put(w);
        head_checks_aliases.put(w);
        last_inferred.put(w);
        measure_obs.put(w);
        rec_calls.put(w);
        spec_vias.put(w);
        guess_groups.put(w);
        guessed.put(w);
        ends_everywhere.put(w);
        saturated_heads.put(w);
        closed_lemmas.put(w);
        tests.put(w);
        resource_vars.put(w);
        local_spans.put(w);
        binder_spans.values().cloned().collect::<Vec<(Name, Span)>>().put(w);
        if !lam_domains.is_empty() { w.refuse("lam_domains") }
        guard_vars.put(w);
        stdlib_mode.put(w);
        map_elem_sub.put(w);
        use_ctx.put(w);
        param_uses.put(w);
        body_fns.put(w);
        elem_conds.put(w);
        elem_cond_at.put(w);
        body_elems.put(w);
        memberships.put(w);
        def_polarity.put(w);
        dict_tys.put(w);
        dict_ty_at.put(w);
        match_span.put(w);
        match_binding.put(w);
        if !pm.is_initial() { w.refuse("pm") }
        class_defs.put(w);
        assoc_defs.put(w);
        assoc_edges.put(w);
        class_type_preds.put(w);
        class_type_checks.put(w);
        lemma_stmts.put(w);
        class_type_bases_at.put(w);
        in_class_type_pred.put(w);
        member_heads.put(w);
        unmentioned.put(w);
        inst_refines.put(w);
        transparent_members.put(w);
        default_decls.put(w);
        default_copies.put(w);
        default_defs.put(w);
        copy_defs.put(w);
        default_ref_spans.put(w);
        own_refs.put(w);
        copied_from.put(w);
        default_refs.put(w);
        failed_defaults.put(w);
        copy_diags.put(w);
        refined_inst_fns.put(w);
        pending_class_pres.put(w);
        if !pending_distinct.is_empty() {
            w.refuse("pending_distinct")
        }
        if !pending_new.is_empty() {
            w.refuse("pending_new")
        }
        settled_metas.put(w);
        pending_par.put(w);
        class_calls.put(w);
        alias_dicts.put(w);
        class_value_uses.put(w);
        class_local_calls.put(w);
        sig_inst.put(w);
        instance_sig.put(w);
        inst_fn_sig.put(w);
        sig_lemma.put(w);
        inst_implied.put(w);
        waiting.put(w);
        waiting_late.put(w);
        late_refinements.put(w);
        mark_wants.put(w);
        pending_classes.put(w);
        local_class_supers.put(w);
        class_mults.put(w);
        inst_heads.put(w);
        class_types_at_inst.put(w);
        part_reported.put(w);
        arg_dest.put(w);
        once_part.put(w);
        once_through.put(w);
        lam_body.put(w);
        once_lifted.put(w);
        once_call.put(w);
        no_lift.put(w);
        do_line_given.put(w);
        do_line_calls.put(w);
        own_later.put(w);
        own_tyvars.put(w);
        resource_uses.put(w);
        call_uses.put(w);
        copied_in.put(w);
        fn_result.put(w);
        lam_doms.put(w);
        resources_to_show.put(w);
        own_generic.put(w);
        pending_insts.put(w);
        local_ty_params.put(w);
        local_ty_headers.put(w);
        local_names.put(w);
        decl_origin.put(w);
        class_methods.put(w);
        class_methods_described.put(w);
        class_lemmas.put(w);
        dict_defs.put(w);
        inst_fns.put(w);
        cycle_tys.put(w);
        inst_member_of.put(w);
        instances.put(w);
        inst_reqs.put(w);
        type_checks.put(w);
        type_uses.put(w);
        after_type_checks.put(w);
        wrong_types.put(w);
        taken_defaults.put(w);
        type_defaults.put(w);
        taken_checks.put(w);
        refills.put(w);
        default_names.put(w);
        refill_at.put(w);
        left_to_instances.put(w);
        default_dict.put(w);
        type_dict_reqs.put(w);
        forall_ok.put(w);
        cur_hyps.put(w);
        name_span.put(w);
        do_monad.put(w);
        do_last.put(w);
        text_override.put(w);
        synthetic.put(w);
        blamed.put(w);
        if completion.is_some() { w.refuse("completion") }
        completing.put(w);
    }

    fn get(r: &mut R) -> Option<Elab> {
        let mut e = Elab::new();
        e.g = Persist::get(r)?;
        e.levels = Persist::get(r)?;
        e.modules = Persist::get(r)?;
        e.reexporters = Persist::get(r)?;
        e.sources = Persist::get(r)?;
        e.paths = Persist::get(r)?;
        e.index = Persist::get(r)?;
        e.index_of = Persist::get(r)?;
        e.index_all = Persist::get(r)?;
        e.decl_at = Persist::get(r)?;
        e.redefined = Persist::get(r)?;
        e.decl_sig = Persist::get(r)?;
        e.def_class = Persist::get(r)?;
        e.diags = Persist::get(r)?;
        e.declaring = Persist::get(r)?;
        e.with_errors = Persist::get(r)?;
        e.given_twice = Persist::get(r)?;
        e.twice_in = Persist::get(r)?;
        e.takes_twice = Persist::get(r)?;
        e.error_free = Persist::get(r)?;
        e.decl_spans = Persist::get(r)?;
        e.seen = Persist::get(r)?;
        e.cur = Persist::get(r)?;
        e.loading = Persist::get(r)?;
        e.base_dir = Persist::get(r)?;
        e.user_modules = Persist::get(r)?;
        e.module_deps = Persist::get(r)?;
        e.instance_deps = Persist::get(r)?;
        e.deps_changes = Persist::get(r)?;
        e.module_pkg = Persist::get(r)?;
        e.deferred = Persist::get(r)?;
        e.arith_results = Persist::get(r)?;
        e.ranges = Persist::get(r)?;
        e.joins = Persist::get(r)?;
        e.join_monads = Persist::get(r)?;
        e.last_checked = Persist::get(r)?;
        e.operand_types = Persist::get(r)?;
        e.fn_meta = Persist::get(r)?;
        e.cur_fn = Persist::get(r)?;
        e.cur_const = Persist::get(r)?;
        e.calls = Persist::get(r)?;
        e.dict_for = Persist::get(r)?;
        e.pending_uses = Persist::get(r)?;
        e.def_refs = Persist::get(r)?;
        e.module_fns = Persist::get(r)?;
        e.obligations = Persist::get(r)?;
        e.probes = Persist::get(r)?;
        e.vacuities = Persist::get(r)?;
        e.sig_vacuity = Persist::get(r)?;
        e.iface = Persist::get(r)?;
        e.root = Persist::get(r)?;
        e.refs = Persist::get(r)?;
        e.observed = Persist::get(r)?;
        e.in_tag = Persist::get(r)?;
        e.ctx_missing = Persist::get(r)?;
        e.eq_missing = Persist::get(r)?;
        e.eq_tid = Persist::get(r)?;
        e.tag_calls = Persist::get(r)?;
        e.decl_table = Persist::get(r)?;
        e.dead = Persist::get(r)?;
        e.specs = Persist::get(r)?;
        e.transparent = Persist::get(r)?;
        e.con_invs = Persist::get(r)?;
        e.field_types_at = Persist::get(r)?;
        e.con_teqs = Persist::get(r)?;
        e.class_teqs = Persist::get(r)?;
        e.inst_type_spans = Persist::get(r)?;
        e.givens = Persist::get(r)?;
        e.wanted = Persist::get(r)?;
        e.ty_conds = Persist::get(r)?;
        e.ty_teqs = Persist::get(r)?;
        e.ty_param_typings = Persist::get(r)?;
        e.ty_cond_defer = Persist::get(r)?;
        e.sig_types = Persist::get(r)?;
        e.holder = Persist::get(r)?;
        e.alias_preds = Persist::get(r)?;
        e.bounds = Persist::get(r)?;
        e.known_cache = Persist::get(r)?;
        e.runnable_defs = Persist::get(r)?;
        e.early = Persist::get(r)?;
        e.module_proofs = Persist::get(r)?;
        e.proving = Persist::get(r)?;
        e.ill_sorted = Persist::get(r)?;
        e.alias_teqs = Persist::get(r)?;
        e.result_metas = Persist::get(r)?;
        e.arg_of = Persist::get(r)?;
        e.head_fns = Persist::get(r)?;
        e.in_spec = Persist::get(r)?;
        e.in_proof = Persist::get(r)?;
        e.in_erased = Persist::get(r)?;
        e.in_have = Persist::get(r)?;
        e.ghost_uses = Persist::get(r)?;
        e.desc_reqs = Persist::get(r)?;
        e.dicts_to_describe = Persist::get(r)?;
        e.insts = Persist::get(r)?;
        e.desc_uses = Persist::get(r)?;
        e.desc_reported = Persist::get(r)?;
        e.dict_insts = Persist::get(r)?;
        e.class_call_insts = Persist::get(r)?;
        e.elem_pending = Persist::get(r)?;
        e.pending_bounds = Persist::get(r)?;
        e.pending_inst = Persist::get(r)?;
        e.app_use = Persist::get(r)?;
        e.in_app_head = Persist::get(r)?;
        e.poly_use = Persist::get(r)?;
        e.tail_owes = Persist::get(r)?;
        e.proof_goal = Persist::get(r)?;
        e.admits = Persist::get(r)?;
        e.app_expected = Persist::get(r)?;
        e.value_expected = Persist::get(r)?;
        e.alias_covered = Persist::get(r)?;
        e.operand = Persist::get(r)?;
        e.untyped = Persist::get(r)?;
        e.check_covered = Persist::get(r)?;
        e.head_checks_aliases = Persist::get(r)?;
        e.last_inferred = Persist::get(r)?;
        e.measure_obs = Persist::get(r)?;
        e.rec_calls = Persist::get(r)?;
        e.spec_vias = Persist::get(r)?;
        e.guess_groups = Persist::get(r)?;
        e.guessed = Persist::get(r)?;
        e.ends_everywhere = Persist::get(r)?;
        e.saturated_heads = Persist::get(r)?;
        e.closed_lemmas = Persist::get(r)?;
        e.tests = Persist::get(r)?;
        e.resource_vars = Persist::get(r)?;
        e.local_spans = Persist::get(r)?;
        e.binder_spans = Vec::<(Name, Span)>::get(r)?.into_iter().map(|(n, s)| (Rc::as_ptr(&n) as *const u8 as usize, (n, s))).collect();
        e.guard_vars = Persist::get(r)?;
        e.stdlib_mode = Persist::get(r)?;
        e.map_elem_sub = Persist::get(r)?;
        e.use_ctx = Persist::get(r)?;
        e.param_uses = Persist::get(r)?;
        e.body_fns = Persist::get(r)?;
        e.elem_conds = Persist::get(r)?;
        e.elem_cond_at = Persist::get(r)?;
        e.body_elems = Persist::get(r)?;
        e.memberships = Persist::get(r)?;
        e.def_polarity = Persist::get(r)?;
        e.dict_tys = Persist::get(r)?;
        e.dict_ty_at = Persist::get(r)?;
        e.match_span = Persist::get(r)?;
        e.match_binding = Persist::get(r)?;
        e.class_defs = Persist::get(r)?;
        e.assoc_defs = Persist::get(r)?;
        e.assoc_edges = Persist::get(r)?;
        e.class_type_preds = Persist::get(r)?;
        e.class_type_checks = Persist::get(r)?;
        e.lemma_stmts = Persist::get(r)?;
        e.class_type_bases_at = Persist::get(r)?;
        e.in_class_type_pred = Persist::get(r)?;
        e.member_heads = Persist::get(r)?;
        e.unmentioned = Persist::get(r)?;
        e.inst_refines = Persist::get(r)?;
        e.transparent_members = Persist::get(r)?;
        e.default_decls = Persist::get(r)?;
        e.default_copies = Persist::get(r)?;
        e.default_defs = Persist::get(r)?;
        e.copy_defs = Persist::get(r)?;
        e.default_ref_spans = Persist::get(r)?;
        e.own_refs = Persist::get(r)?;
        e.copied_from = Persist::get(r)?;
        e.default_refs = Persist::get(r)?;
        e.failed_defaults = Persist::get(r)?;
        e.copy_diags = Persist::get(r)?;
        e.refined_inst_fns = Persist::get(r)?;
        e.pending_class_pres = Persist::get(r)?;
        e.settled_metas = Persist::get(r)?;
        e.pending_par = Persist::get(r)?;
        e.class_calls = Persist::get(r)?;
        e.alias_dicts = Persist::get(r)?;
        e.class_value_uses = Persist::get(r)?;
        e.class_local_calls = Persist::get(r)?;
        e.sig_inst = Persist::get(r)?;
        e.instance_sig = Persist::get(r)?;
        e.inst_fn_sig = Persist::get(r)?;
        e.sig_lemma = Persist::get(r)?;
        e.inst_implied = Persist::get(r)?;
        e.waiting = Persist::get(r)?;
        e.waiting_late = Persist::get(r)?;
        e.late_refinements = Persist::get(r)?;
        e.mark_wants = Persist::get(r)?;
        e.pending_classes = Persist::get(r)?;
        e.local_class_supers = Persist::get(r)?;
        e.class_mults = Persist::get(r)?;
        e.inst_heads = Persist::get(r)?;
        e.class_types_at_inst = Persist::get(r)?;
        e.part_reported = Persist::get(r)?;
        e.arg_dest = Persist::get(r)?;
        e.once_part = Persist::get(r)?;
        e.once_through = Persist::get(r)?;
        e.lam_body = Persist::get(r)?;
        e.once_lifted = Persist::get(r)?;
        e.once_call = Persist::get(r)?;
        e.no_lift = Persist::get(r)?;
        e.do_line_given = Persist::get(r)?;
        e.do_line_calls = Persist::get(r)?;
        e.own_later = Persist::get(r)?;
        e.own_tyvars = Persist::get(r)?;
        e.resource_uses = Persist::get(r)?;
        e.call_uses = Persist::get(r)?;
        e.copied_in = Persist::get(r)?;
        e.fn_result = Persist::get(r)?;
        e.lam_doms = Persist::get(r)?;
        e.resources_to_show = Persist::get(r)?;
        e.own_generic = Persist::get(r)?;
        e.pending_insts = Persist::get(r)?;
        e.local_ty_params = Persist::get(r)?;
        e.local_ty_headers = Persist::get(r)?;
        e.local_names = Persist::get(r)?;
        e.decl_origin = Persist::get(r)?;
        e.class_methods = Persist::get(r)?;
        e.class_methods_described = Persist::get(r)?;
        e.class_lemmas = Persist::get(r)?;
        e.dict_defs = Persist::get(r)?;
        e.inst_fns = Persist::get(r)?;
        e.cycle_tys = Persist::get(r)?;
        e.inst_member_of = Persist::get(r)?;
        e.instances = Persist::get(r)?;
        e.inst_reqs = Persist::get(r)?;
        e.type_checks = Persist::get(r)?;
        e.type_uses = Persist::get(r)?;
        e.after_type_checks = Persist::get(r)?;
        e.wrong_types = Persist::get(r)?;
        e.taken_defaults = Persist::get(r)?;
        e.type_defaults = Persist::get(r)?;
        e.taken_checks = Persist::get(r)?;
        e.refills = Persist::get(r)?;
        e.default_names = Persist::get(r)?;
        e.refill_at = Persist::get(r)?;
        e.left_to_instances = Persist::get(r)?;
        e.default_dict = Persist::get(r)?;
        e.type_dict_reqs = Persist::get(r)?;
        e.forall_ok = Persist::get(r)?;
        e.cur_hyps = Persist::get(r)?;
        e.name_span = Persist::get(r)?;
        e.do_monad = Persist::get(r)?;
        e.do_last = Persist::get(r)?;
        e.text_override = Persist::get(r)?;
        e.synthetic = Persist::get(r)?;
        e.blamed = Persist::get(r)?;
        e.completing = Persist::get(r)?;
        Some(e)
    }
}

use crate::{persist_enum, persist_struct};

persist_enum!(Sym { Def(a), Ty(a), Con(a), Len, Univ });
persist_enum!(Vis { Private, Package, Public });
persist_struct!(ModuleInfo {
    name,
    types,
    values,
    exported_types,
    exported_values,
    internal_types,
    internal_values,
    reexported_types,
    reexported_values,
    reexported_at,
    imported_at,
    listed,
    alias_at,
    import_types,
    import_values,
    qualifiers,
    unread,
    instances,
    broken
});
persist_struct!(Unread { names, qualifiers, modules, any_name, any_qualifier });
persist_struct!(Listed { module, path, names });
persist_struct!(ListedName { name, at, local });
persist_struct!(FnMeta { name, span, partial, decreasing, is_fn, member, params, n_implicit, inner, builtin, result });
persist_struct!(ClosedLemma { module, span, def, pres, tm, sides, open });
persist_struct!(CallRec { caller, callee, args, same, span, conds, through, used, code, compared });
persist_struct!(PendingUse { cx, call, span, head, owner, ghost, called, givens });
persist_struct!(Called { elem, ty });
persist_struct!(ElemSub { p, cond });
persist_struct!(ElemPromise { k, j, pred, c, s });
persist_struct!(Local { name, ty, mult, bound, param, sub, sub_cond, span, refined, def, part_of, known, in_place });
persist_struct!(DeferredCond { span, tid, env, cx });
persist_struct!(Deferred { ty, kind, span, what, lvl, names, owner, givens, scope, lit, site, none_test });
persist_struct!(OpSite { op, meta, head, cx, span, result });
persist_enum!(SiteOp { Binary(a), Neg });
persist_enum!(OpClass { Numeric, Ordered, Concat, HasLen, Comparable, Class });
persist_struct!(Inst { caller, callee, args, lvl, names, described, span });
persist_struct!(EqReq { root, param });
persist_struct!(AliasParam { name, gives, only, accepts, example });
persist_enum!(ObKind {
    Pre { callee },
    Post { func, at },
    Invariant { con },
    TypeParams { ty, written },
    BuiltParams { ty },
    BuiltInside { ty, want },
    PreInside { callee, want },
    CownInvariant { alias },
    Refined { alias, value },
    Weaken { role, value, sub, sup, callee, exact },
    TypeEq { why, sub, sup },
    DistinctCowns { first, second, held, caller, unlike },
    NatSub,
    Measure { func, measure, via, uneven },
    Div,
    Index,
    Lemma { name },
    ClassType { name, given, base },
    Refines { class, member, pre, declared, at },
    AtAlias { class, inst, alias, base, member, call, param, inside, whole },
    KnownResult { call, alias, inside, pres, inst, member },
    Auto,
    Have,
    Uncovered { case, binding }
});
persist_struct!(Uneven { callee, measure, parts, of });
persist_struct!(Vacuity { ob, kind, name, at, conds, within });
persist_enum!(VacuityKind { Pre { params, lemma }, TypeParams, Fields, Alias { subject }, ClassType { subject } });
persist_enum!(ProbeKind { Arm, Then, Else, Types, Body });
persist_struct!(Probe { ob, kind, region, before });
persist_enum!(WeakenRole { Element, Param, Result, Taken });
persist_struct!(Exact { found, expected, note, help });
persist_struct!(ObLocals { env, locals });
persist_struct!(Fact { lvl, v, by });
persist_enum!(By { Scope, Have });
persist_struct!(ObFacts { shared, from, to, more });
persist_struct!(Obligation { module, span, kind, text, ctx, facts, goal, by_size, built, only_if_nat, owner, notes, labels, reps, fresh, post_types, free });
persist_struct!(FreeFacts { copies, at });
persist_struct!(ObCx { env, locals, facts, goal_vars });
persist_struct!(Built { of, params, args, about });
persist_struct!(KeptOb { cx, givens, reps, module, owner, span, kind, text, goal, by_size, built, only_if_nat, facts, notes, labels, proved });
persist_struct!(ArithResult { result, operands, lvl, op, left, right, left_ty, right_ty, cx, span, givens, owner, site });
persist_struct!(Pred { tm, text, span, is_post, alias, via });
persist_struct!(Spec { preds, n_binders, n_implicit, lets, ensures, measure, sized, late, elems, inner, teqs, ty_teqs, binder_names });
persist_struct!(Late { binder, ty, deps, n });
persist_struct!(PendingPre { cx, call, span, owner, in_spec, typed, spans });
persist_enum!(TailOwes { Posts(a), Goal });
persist_struct!(PostTarget { posts, func, binders, result, invariants });
persist_struct!(CownInv { alias, preds, proj });
persist_struct!(Admit { module, span, what });
persist_struct!(ArgDest { span, callee, param, head, k });
persist_struct!(OnceLift { k, span, given, cx, lost, dest, fn_result, at });

persist_struct!(refine::Chain { names, at });
persist_struct!(marks::MarkWant { cx, value, kind, span, asked, givens, owner });
persist_struct!(refine::LateRefinement { cx, expected, found, span, check, arg_of, givens, owner });
persist_enum!(refine::LateCheck { Top { own, tm }, Parts, Inferred { v, asked } });
persist_struct!(names::Untyped { names, uses });
persist_struct!(names::NameUse { cx, value, at, span, in_spec, covered });
persist_struct!(inferred::Asked { span, kind, built });
persist_struct!(tyeq::TyEq { lhs, rhs, text, span });
persist_struct!(tyeq::ClassTeq { on, sides });
persist_struct!(tyeq::Given { a, b, text, dict });
persist_struct!(tyeq::Wanted { lvl, names, lhs, rhs, span, text, kind, owner, givens, cx, in_spec });
persist_enum!(tyeq::WantedKind {
    Call { callee, params },
    Instance { inst, types, through, label },
    Build { con, tid, args, fixes, taken_by },
    Passed { value, taken_by, param, assumed }
});
persist_struct!(tyeq::AliasTeq { lhs, rhs, text, ty, params, shown });
persist_struct!(tyeq::TypeTeq { tid, args, q });
persist_struct!(hidden::ConUse { con, cx, args, spans, span, owner, givens, own_tyvars });
persist_struct!(hidden::CownUse { cx, ty, made, actor, span, owner, givens, own_tyvars });
persist_enum!(hidden::ResourceUse { Con(a), Cown(a), Call(a) });
persist_struct!(given::CallUse { def, cx, args, spans, span, line, owner, givens, own_tyvars });
persist_struct!(join::JoinBranch { ty, cx, tm, span });
persist_struct!(reach::Origin { ty, con, field });
persist_enum!(eq::Bad { NoEq(a), Unsure(a), Unknown(a, b), Var(a) });
persist_struct!(settle::Early { settled, unsettled, proving, fields, guesses });
persist_struct!(crate::verify::Verified { diags, proved, asked, reused });
persist_struct!(termination::NotedCall { caller, callee, args, at });
persist_struct!(termination::GuessGroup { module, members, candidates, calls, prefer, unshrunk });
persist_struct!(termination::RecCall { caller, callee, args, ob });
persist_struct!(index::NameUse { module, span, what });
persist_enum!(index::Use { Global(a), Local { name, def, ty, param, ty_head }, Module(a) });
persist_enum!(index::Target { Def(a), Ty(a), Con(a), Field(a, b), Univ });
persist_struct!(unused::Ref { module, span, target, kind });
persist_enum!(unused::RefKind { Use, Build, Match, Read });
persist_struct!(unused::Entry { span, name, what, sym, export, internal, origin });
persist_struct!(exposed::Iface { who, member, vis, part });
persist_enum!(exposed::Part { Signature, Pre, Post, Statement, Fields, Invariant, Clause, Definition, Type, Base, Condition, Default });
persist_struct!(classes::ClassDef { module, name, params, members, kinds, tid, span, clauses, supers });
persist_struct!(classes::InstRefine { class, member, result, constraints, declared });
persist_struct!(classes::DefaultCopy { key, inst, class, module, at, header, name, hidden });
persist_struct!(classes::AliasDict { meta, cx, span, owner, in_spec, class, tys, pos, dict, members });
persist_struct!(classes::SigInst { class, heads });
persist_struct!(classes::PendingInst { class, class_name, heads, head_names, vars, context, span, text, members });
persist_enum!(classes::Origin { Written, ClassRecord, ClassMethod, ClassLemma, ClassDefault, InstType, InstDict(a), InstMember(a), ClassLeftOut });
persist_struct!(dict_tys::DictTy { inst, read, module, uses, negative });
persist_struct!(dict_tys::Uses { positive, phantom, links, fixed });
persist_struct!(classes::InstInfo { class, def, module, span, n_vars, pats, context, members, text });
persist_enum!(classes::InstPat { Head(a, b), Var(a) });
persist_struct!(classes::Refill { own, given, default });
persist_struct!(classes::TypeDefault { key, class, name, span, value, bases, preds, relied });
persist_struct!(classes::Holder { class, fields });
persist_struct!(classes::InstReq {
    meta,
    class,
    tys,
    lvl,
    names,
    described,
    span,
    owner,
    in_spec,
    ghost,
    given,
    holder,
    assoc,
    fallback,
    cx,
    of_type,
    instance_sig,
    delayed,
    taken,
    used_by,
    logic
});

/// A context: which locals hold which shared values and applications is
/// kept by those values' addresses (`shared_node`, `app_key`), so it is
/// written as the locals' levels and its keys worked out again from the
/// values read back.
impl Persist for Cx {
    fn put(&self, w: &mut W) {
        let Cx { env, locals, bound, names, type_pos, facts, named, holding, holding_apps, goal_vars, described, known_as } = self;
        env.put(w);
        locals.put(w);
        bound.put(w);
        names.put(w);
        type_pos.put(w);
        facts.put(w);
        named.put(w);
        let levels = |w: &mut W, entries: Vec<(&u64, &PVec<usize>)>, key: &dyn Fn(&Val) -> Option<u64>| {
            let ok = entries.iter().all(|(k, ls)| ls.iter().all(|l| env.get(*l).and_then(key) == Some(**k)));
            if !ok {
                w.refuse("a context's held values");
            }
            w.u64(entries.len() as u64);
            for (_, ls) in entries {
                ls.put(w);
            }
        };
        let held: Vec<(u64, &PVec<usize>)> = holding.entries().into_iter().map(|(k, v)| (*k as u64, v)).collect();
        levels(w, held.iter().map(|(k, v)| (k, *v)).collect(), &|v| shared_node(v).map(|k| k as u64));
        levels(w, holding_apps.entries(), &|v| app_key(v));
        goal_vars.put(w);
        described.put(w);
        known_as.put(w);
    }

    fn get(r: &mut R) -> Option<Cx> {
        let env: Env = Persist::get(r)?;
        let locals = Persist::get(r)?;
        let bound = Persist::get(r)?;
        let names = Persist::get(r)?;
        let type_pos = Persist::get(r)?;
        let facts = Persist::get(r)?;
        let named = Persist::get(r)?;
        let mut holding = crate::pmap::PMap::new();
        for ls in Vec::<PVec<usize>>::get(r)? {
            holding.insert(shared_node(env.get(*ls.last()?)?)?, ls);
        }
        let mut holding_apps = crate::pmap::PMap::new();
        for ls in Vec::<PVec<usize>>::get(r)? {
            holding_apps.insert(app_key(env.get(*ls.last()?)?)?, ls);
        }
        Some(Cx {
            env,
            locals,
            bound,
            names,
            type_pos,
            facts,
            named,
            holding,
            holding_apps,
            goal_vars: Persist::get(r)?,
            described: Persist::get(r)?,
            known_as: Persist::get(r)?,
        })
    }
}

// ── kept across builds ──────────────────────────────────────────────────────

const HEADER: &str = "checkers elab 1";

/// Variables that only show the work as it is done: with one set, nothing
/// is kept or reused, so that the work is done and shown.
const SHOW_WORK: &[&str] = &[
    "CHECKERS_ELAB_TIME",
    "CHECKERS_KNOWN_TRACE",
    "CHECKERS_KNOWN_DUMP",
    "CHECKERS_SMT_DUMP",
    "CHECKERS_SMT_TIME",
    "CHECKERS_NATIVE_DUMP",
    "CHECKERS_NAME_CHECK",
];

/// Variables that can't change what elaboration gives: what is measured
/// and reported, and the running program's own.
const IGNORED: &[&str] = &[
    "CHECKERS_PHASE_TIME",
    "CHECKERS_CACHE_STATS",
    "CHECKERS_PEAK_HEAP",
    "CHECKERS_ALLOCATED",
    "CHECKERS_RC_ATOMICS",
    "CHECKERS_THREADS",
    "CHECKERS_RC_CHECK",
    "CHECKERS_STD_CACHE",
    "CHECKERS_NO_CACHE",
    "CHECKERS_VERIFY_NATIVE",
    "CHECKERS_ELAB_ROUNDTRIP",
    "CHECKERS_UNKNOWNS",
];

/// Where kept elaborations are, if anywhere: beside Z3's answers (#591).
fn dir() -> Option<std::path::PathBuf> {
    if SHOW_WORK.iter().any(|v| std::env::var_os(v).is_some()) {
        return None;
    }
    crate::verify::cache_dir().map(|d| d.join("elab"))
}

/// What the state once module `name`'s imports are loaded (`Elab::preload`)
/// depends on besides the texts read: `ckc` itself, the module's name, the
/// directories looked in, the packages, the variables that can change
/// checking, and what the module imports. Its texts are compared on their
/// own (`Kept::texts`).
fn key(name: &str, m: &ast::Module, base: Option<&std::path::Path>, steps: usize) -> String {
    let mut k = format!("{HEADER}\n{}\nmodule {name}\nbase {:?}\nstd {:?}\n", crate::verify::tool_identity(), base, stdlib::dir().ok());
    let pkgs = stdlib::packages();
    let mut dirs: Vec<_> = pkgs.dirs.iter().collect();
    dirs.sort();
    let mut uses: Vec<_> = pkgs.uses.iter().collect();
    uses.sort();
    k += &format!("packages {dirs:?} {uses:?}\n");
    let mut vars: Vec<(String, String)> = std::env::vars_os()
        .filter_map(|(n, v)| Some((n.into_string().ok()?, v.to_string_lossy().into_owned())))
        .filter(|(n, _)| n.starts_with("CHECKERS_") && !IGNORED.contains(&n.as_str()))
        .collect();
    vars.sort();
    for (n, v) in vars {
        k += &format!("env {n}={v:?}\n");
    }
    k += &format!("templates {}\n", m.templates);
    for imp in m.imports.iter().take(steps.saturating_sub(1)) {
        k += &format!("import {}\n", imp.path.dotted());
    }
    k += &format!("steps {steps}\n");
    k
}

/// Every text the state was made from, with where it is read from now:
/// every standard-library module's (loaded or not: one may look at
/// another's source), and each other module's file.
fn texts(e: &Elab) -> Vec<(String, String)> {
    let mut out: Vec<(String, String)> = stdlib::modules().into_iter().map(|m| (format!("std {m}"), stdlib::source(&m).unwrap_or_default())).collect();
    let mut own: Vec<(String, String)> = e
        .sources
        .iter()
        .filter(|(m, _)| !m.starts_with("std."))
        .map(|(m, f)| (format!("file {}", e.paths.get(m).map(|p| p.to_string_lossy().into_owned()).unwrap_or_default()), f.text.clone()))
        .collect();
    own.sort();
    out.extend(own);
    out
}

/// Whether each text is as it was: read again where it was read from.
fn unchanged(texts: &[(String, String)]) -> bool {
    let std: Vec<String> = stdlib::modules();
    let kept_std: Vec<&str> = texts.iter().filter_map(|(w, _)| w.strip_prefix("std ")).collect();
    if kept_std.len() != std.len() || kept_std.iter().zip(&std).any(|(a, b)| a != b) {
        return false;
    }
    texts.iter().all(|(w, t)| match (w.strip_prefix("std "), w.strip_prefix("file ")) {
        (Some(m), _) => stdlib::source(m).is_some_and(|s| s == *t),
        (_, Some(p)) => crate::overlay::read(std::path::Path::new(p)).is_ok_and(|s| s == *t),
        _ => false,
    })
}

/// The file a key's state is kept in: named by the key's digest, holding
/// the key whole (compared), so that one key's state replaces its last.
fn file_of(dir: &std::path::Path, key: &str) -> std::path::PathBuf {
    dir.join(crate::verify::digest(key))
}

/// Times the state once a module's imports were loaded was reused, and
/// kept, in this process (`CHECKERS_CACHE_STATS`).
static REUSED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static KEPT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
/// Modules elaborated in this process.
static ELABORATED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// A module is being elaborated.
pub(super) fn elaborating() {
    ELABORATED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
}

/// How many modules this process elaborated, and how many times it reused
/// and kept a state once some imports were loaded.
pub fn stats() -> (usize, usize, usize) {
    let get = |c: &std::sync::atomic::AtomicUsize| c.load(std::sync::atomic::Ordering::Relaxed);
    (get(&ELABORATED), get(&REUSED), get(&KEPT))
}

/// The state once some of module `name`'s imports are loaded
/// (`Elab::preload`), kept by an earlier build, and the number of steps
/// it took: the most kept whose texts are all as they were.
pub fn restore(name: &str, m: &ast::Module, base: Option<&std::path::Path>) -> Option<(Elab, usize)> {
    let dir = dir()?;
    crate::phase::time("imports read", || restore_from(&dir, name, m, base))
}

fn restore_from(dir: &std::path::Path, name: &str, m: &ast::Module, base: Option<&std::path::Path>) -> Option<(Elab, usize)> {
    for steps in (1..=m.imports.len() + 1).rev() {
        let key = key(name, m, base, steps);
        let Ok(bytes) = std::fs::read(file_of(dir, &key)) else { continue };
        let mut r = R::new(&bytes);
        if String::get(&mut r).is_none_or(|k| k != key) {
            continue;
        }
        let Some(texts) = Vec::<(String, String)>::get(&mut r) else { continue };
        if !unchanged(&texts) {
            continue;
        }
        let Some(e) = Elab::get(&mut r).filter(|_| r.at_end()) else { continue };
        REUSED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        return Some((e, steps));
    }
    None
}

/// Keep `e`, the state once `steps` steps of loading module `name`'s
/// imports are taken, for later builds: unless it has errors (the next
/// build's are where a change is made) or holds something that can't be
/// written.
pub fn keep(e: &Elab, name: &str, m: &ast::Module, base: Option<&std::path::Path>, steps: usize) {
    let Some(dir) = dir() else { return };
    if e.diags.iter().any(|(_, d)| d.is_error()) {
        return;
    }
    crate::phase::time("imports kept", || keep_in(&dir, e, name, m, base, steps))
}

fn keep_in(dir: &std::path::Path, e: &Elab, name: &str, m: &ast::Module, base: Option<&std::path::Path>, steps: usize) {
    let key = key(name, m, base, steps);
    e.release_metas();
    let mut w = W::default();
    key.put(&mut w);
    texts(e).put(&mut w);
    e.put(&mut w);
    if w.refused.is_some() || std::fs::create_dir_all(dir).is_err() {
        return;
    }
    // Written whole, then renamed: a reader never sees half of it.
    let path = file_of(dir, &key);
    let tmp = path.with_extension(crate::known_cache::unique());
    if std::fs::write(&tmp, &w.buf).is_ok() && std::fs::rename(&tmp, &path).is_ok() {
        KEPT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    } else {
        let _ = std::fs::remove_file(&tmp);
    }
}

/// `e` written and read back (`CHECKERS_ELAB_ROUNDTRIP`, for the tests:
/// every program checked from the state read back, as a later build would
/// be): `None`, with why on standard error, if it can't be written.
pub fn round_trip(e: &Elab) -> Option<Elab> {
    let mut w = W::default();
    e.put(&mut w);
    if let Some(why) = &w.refused {
        eprintln!("elab round trip: not written: {why}");
        return None;
    }
    let mut r = R::new(&w.buf);
    let back = Elab::get(&mut r);
    if back.is_none() || !r.at_end() {
        eprintln!("elab round trip: not read back");
    }
    back
}


impl Elab {
    /// Drop the solutions of the unknowns nothing refers to any more
    /// (#1471): a module's terms keep only some of the unknowns made
    /// elaborating it, unsolved or solved (left to be filled in where a
    /// term is used: proofs, messages), and the rest held their solutions
    /// for good.
    ///
    /// What refers to an unknown is found by walking the elaborator's
    /// whole state as it is written (`W::marking`), so every field is
    /// walked, as every field is kept; then each solution and origin of an
    /// unknown found, for the unknowns they refer to in turn. Any other is
    /// `Released`: using it after is a checkers bug, reported where it
    /// happens (`Globals::meta`). Nothing is released if the state can't be
    /// walked whole (a value written later, such as a fact still to be
    /// decided, that holds unknowns).
    ///
    /// Called where the state is handed on, and nothing outside it holds an
    /// unknown: elaboration done, before the checks and proofs; and before
    /// it is kept.
    pub fn release_metas(&self) {
        let mut w = W::marking();
        self.put(&mut w);
        if w.refused.is_some() {
            return unknowns(self);
        }
        let n = self.g.metas.borrow().len();
        let mut live = vec![false; n];
        let mut found = w.metas.replace(Vec::new()).unwrap_or_default();
        {
            let metas = self.g.metas.borrow();
            let origins = self.g.meta_origins.borrow();
            while let Some(m) = found.pop() {
                let k = m as usize;
                if live[k] {
                    continue;
                }
                live[k] = true;
                if let crate::core::MetaEntry::Solved(v) = &metas[k] {
                    v.put(&mut w);
                }
                if let Some(o) = origins.get(&crate::core::MetaId(m)) {
                    o.put(&mut w);
                }
                found.append(w.metas.as_mut().unwrap());
            }
        }
        if w.refused.is_some() {
            return unknowns(self);
        }
        for (k, e) in self.g.metas.borrow_mut().iter_mut().enumerate() {
            if !live[k] {
                *e = crate::core::MetaEntry::Released;
            }
        }
        let mut origins = self.g.meta_origins.borrow_mut();
        origins.retain(|m, _| live[m.0 as usize]);
        origins.shrink_to_fit();
        drop(origins);
        unknowns(self);
    }
}

/// `CHECKERS_UNKNOWNS=1`: how many unknowns were made, and how many
/// solutions are still held, after each `release_metas`
/// (`tests/scaling.rs` counts them with it).
fn unknowns(e: &Elab) {
    if std::env::var_os("CHECKERS_UNKNOWNS").is_some() {
        let metas = e.g.metas.borrow();
        let held = metas.iter().filter(|m| matches!(m, crate::core::MetaEntry::Solved(_))).count();
        eprintln!("unknowns: {} made, {held} solutions held", metas.len());
    }
}
