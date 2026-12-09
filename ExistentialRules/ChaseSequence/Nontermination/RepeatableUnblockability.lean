/-
Copyright 2026 Lukas Gerlach
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

import ExistentialRules.ChaseSequence.CriticalInstance
public import ExistentialRules.ChaseSequence.Nontermination.Unblockability
public import ExistentialRules.ChaseSequence.Nontermination.ReversibleConstantMappings
public import ExistentialRules.ChaseSequence.Nontermination.TermSkeleton
import ExistentialRules.ChaseSequence.ParallelDeterminizedChase

open CustomBasicDatastructures

/-!
# Repeatable Unblockability

Here we define a generic notion of `RepeatableUnblockability` that can be instatiated with specific notions later.
This is similar to how the `ObsoloscenceCondition` captures `SkolemObsolescence` and `RestrictedObsoloscence` at the same time.
The difference in the specific conditions is a key difference of RPC and DRPC.
-/

public section

variable {sig : Signature} [DecidableEq sig.P] [DecidableEq sig.C] [DecidableEq sig.V]

/-- This is the function signature that our specific unblockability overapproximations will follow. -/
abbrev OverapproximationFunction
  (Fresh : Type u) [DecidableEq Fresh]
  (obs : ObsolescenceCondition sig) [ObsolescenceCondition.StableAcrossSignatureCast Fresh obs] :=
  (rs : RuleSet sig) -> rs.finite -> HeadChoice rs -> RTrigger rs -> FactSet (sig.withFreshConstants Fresh)

namespace OverapproximationFunction

variable {Fresh : Type u} [DecidableEq Fresh] {obs : ObsolescenceCondition sig} [ObsolescenceCondition.StableAcrossSignatureCast Fresh obs]

/-- A trigger is unblockable with respect to a specific overapproximation function
if it is deterministic Datalog or if it is not obsolete for the overapproxmiation. -/
def trigger_unblockable (overapprox : OverapproximationFunction Fresh obs)
    (rs : RuleSet sig) (rs_fin : rs.finite) (hc : HeadChoice rs) (trg : RTrigger rs) : Prop :=
  (trg.val.rule.isDatalog ∧ trg.val.rule.isDeterministic) ∨ ¬ obs.cast_withFreshConstants.cond trg.val.cast_withFreshConstants (overapprox rs rs_fin hc trg)

/-- This rather involved condition makes sure that a trigger can be repeated in the sense that applying a reversible constant mapping after
the substitution yields a trigger that is unblockable, given that the original trigger was also unblockable.
This is the condition proven in Lemma 4 in the [RPC] paper. -/
@[expose]
def trigger_repeatable [Inhabited sig.C] (overapprox : OverapproximationFunction Fresh obs)
    (rs : RuleSet sig) (rs_fin : rs.finite) (hc : HeadChoice rs) (trg : RTrigger rs) : Prop :=
  ∀ (g : ConstantMapping sig), g.isReversible trg.val.termSkeleton.toSet ->
    (overapprox.trigger_unblockable rs rs_fin hc trg) ->
    (overapprox.trigger_unblockable rs rs_fin hc (trg.extend_with_groundTermMapping g.apply_ground_term))

end OverapproximationFunction

/-- A `RepeatableUnblockability` condition is an overapproximation function for that we know that the function result adheres to `is_rpc_overapproximation` and for that the `trigger_unblockable` property holds for each trigger. -/
structure RepeatableUnblockability [Inhabited sig.C]
    (Fresh : Type u) [DecidableEq Fresh]
    (obs : ObsolescenceCondition sig) [ObsolescenceCondition.StableAcrossSignatureCast Fresh obs] where
  overapprox : OverapproximationFunction Fresh obs
  rpc_overapprox : ∀ rs rs_fin hc (trg : RTrigger rs), (overapprox rs rs_fin hc trg).is_rpc_overapproximation obs rs hc trg
  repeatable : ∀ rs rs_fin hc (trg : RTrigger rs), overapprox.trigger_repeatable rs rs_fin hc trg

namespace RepeatableUnblockability

variable [Inhabited sig.C] {Fresh : Type u} [DecidableEq Fresh] {obs : ObsolescenceCondition sig} [ObsolescenceCondition.StableAcrossSignatureCast Fresh obs]

/-- We lift the `OverapproximationFunction.trigger_unblockable` property to `RepeatableUnblockability` in the obvious way. -/
@[expose]
def trigger_unblockable (unblk : RepeatableUnblockability Fresh obs)
    (rs : RuleSet sig) (rs_fin : rs.finite) (hc : HeadChoice rs) (trg : RTrigger rs) : Prop :=
  unblk.overapprox.trigger_unblockable rs rs_fin hc trg

/--
If `RepeatableUnblockability.trigger_unblockable` holds for a trigger, then `Trigger.rsUnblockable` follows for each equivalent trigger.
This is due to the `RepeatableUnblockability.rpc_overapprox` condition and
follows mainly from `RTrigger.rsUnblockable_of_equiv_trigger_not_obsolete_for_overapproximation`.
-/
theorem rsUnblockable_of_equiv_of_trigger_unblockable
    (obs_propagates : (obs.cast_withFreshConstants (Fresh := Fresh)).propagates_under_term_mapping_of_no_fresh_term_occurs)
    {unblk : RepeatableUnblockability Fresh obs}
    {rs : RuleSet sig} {rs_fin : rs.finite} {hc : HeadChoice rs}
    (hc_consistent : hc.consistent_for_equivalent_triggers)
    (trg : RTrigger rs) :
    unblk.trigger_unblockable rs rs_fin hc trg -> ∀ trg', trg.equiv trg' -> trg'.rsUnblockable obs rs hc := by
  intro unblockable_for_condition trg' equiv
  cases unblockable_for_condition with
  | inl isDetDatalog => rw [equiv.left] at isDetDatalog; exact RTrigger.rsUnblockable_of_isDatalog_of_isDeterministic isDetDatalog.left isDetDatalog.right
  | inr not_obs =>
    apply trg.rsUnblockable_of_equiv_trigger_not_obsolete_for_overapproximation obs_propagates hc_consistent (unblk.rpc_overapprox rs rs_fin hc trg)
    . exact not_obs
    . exact equiv

/--
As a special case of the above theorem, we obtain that `RepeatableUnblockability.trigger_unblockable` implies `Trigger.rsUnblockable` for the same trigger.
-/
theorem rsUnblockable_of_trigger_unblockable
    (obs_propagates : (obs.cast_withFreshConstants (Fresh := Fresh)).propagates_under_term_mapping_of_no_fresh_term_occurs)
    {unblk : RepeatableUnblockability Fresh obs}
    {rs : RuleSet sig} {rs_fin : rs.finite} {hc : HeadChoice rs}
    (hc_consistent : hc.consistent_for_equivalent_triggers)
    (trg : RTrigger rs) :
    unblk.trigger_unblockable rs rs_fin hc trg -> trg.rsUnblockable obs rs hc := by
  intro unblk; exact rsUnblockable_of_equiv_of_trigger_unblockable obs_propagates hc_consistent trg unblk trg trg.val.equiv_refl

section RestrictedObsolescenceOnly

/--
As for general unblockability, if a trigger features at least one existentially quantified variable and
only constants as frontier terms, then it cannot be unblockable.
This follows directly from `Trigger.not_rsUnblockable_of_hc_exis_of_frontier_only_constants` and
the contraposition of `rsUnblockable_of_trigger_unblockable`.
-/
-- TODO: Again, a similar result should also hold for general ObsolescenceConditions but this requires further machinery. See note on Trigger.not_rsUnblockable_of_hc_exis_of_frontier_only_constants.
theorem not_unblockable_of_hc_exis_of_frontier_only_constants
    {unblk : RepeatableUnblockability Fresh (RestrictedObsolescence sig)}
    {rs : RuleSet sig} {hc : HeadChoice rs}
    {rs_fin : rs.finite}
    (hc_consistent : hc.consistent_for_equivalent_triggers)
    (trg : RTrigger rs)
    (hc_exis : trg.val.rule.existential_vars_for_head_disjunct (hc trg).val (hc trg).isLt ≠ [])
    (frontier_only_constants : ∀ t ∈ trg.val.mapped_frontier, ∃ c, t = .const c) :
    ¬ unblk.trigger_unblockable rs rs_fin hc trg := by
  intro contra
  rcases Trigger.not_rsUnblockable_of_hc_exis_of_frontier_only_constants rs_fin hc_consistent hc_exis frontier_only_constants with ⟨trg', equiv, not_unblk⟩
  apply not_unblk
  exact rsUnblockable_of_equiv_of_trigger_unblockable RestrictedObsolescence.propagates_under_term_mapping_of_no_fresh_term_occurs hc_consistent trg contra _ equiv

end RestrictedObsolescenceOnly

end RepeatableUnblockability


section SpecificConditions

/-- TODO -/
noncomputable def UniqueConstantRemapping [Inhabited sig.C] {rs : RuleSet sig} (trg : RTrigger rs) :
    GroundTermMapping (sig.withFreshConstants (SkolemFS sig)) := fun t =>
  if t ∈ (trg.val.termSkeleton.map GroundTerm.cast_withFreshConstants)
  then t
  else match t with
    | .const (.inl c) =>
      -- TODO: This sould not need classical but for this probably really need to pass a list of rules instead of a set...
      have dec := Classical.propDecidable (c ∈ rs.constants)
      if c ∈ rs.constants then t else .const default
    | .const (.inr c) => t
    | ⟨.inner func ts, _⟩ =>
      -- TODO: This sould not need classical but for this probably really need to pass a list of rules instead of a set...
      have dec := Classical.propDecidable (func.rule ∈ rs.cast_withFreshConstants)
      if r_mem : func.rule ∈ rs.cast_withFreshConstants
      then .const (.inr (func.cast_back_withFreshConstants (by
        simp only [RuleSet.cast_withFreshConstants, Set.mem_map] at r_mem
        rcases r_mem with ⟨r, _, r_mem⟩
        exists r; rw [r_mem])))
      else .const default -- This case can not happen in the parallel chase. Every function symbol always stems from the original rule set.

/-- TODO -/
theorem UniqueConstantRemapping_fresh_const [Inhabited sig.C] {rs : RuleSet sig} {trg : RTrigger rs} :
    ∀ {c}, (UniqueConstantRemapping trg) (.const (.inr c)) = .const (.inr c) := by
  intro c
  simp only [UniqueConstantRemapping]
  split <;> simp [GroundTerm.const]

/-- TODO -/
theorem UniqueConstantRemapping_orig_const_of_nmem_skeleton_of_nmem_rs_constants [Inhabited sig.C] {rs : RuleSet sig} {trg : RTrigger rs} :
    ∀ {c}, .const c ∉ trg.val.termSkeleton -> c ∉ rs.constants ->
    (UniqueConstantRemapping trg) (GroundTerm.const c).cast_withFreshConstants = .const default := by
  intro c nmem_skel nmem_rs
  have nmem' : (GroundTerm.const c).cast_withFreshConstants ∉ (trg.val.termSkeleton.map (GroundTerm.cast_withFreshConstants (Fresh := SkolemFS sig))) := by
    intro contra; rw [List.mem_map] at contra; rcases contra with ⟨t, t_mem, contra⟩
    apply nmem_skel; rw [← GroundTerm.cast_withFreshConstants_inj contra]; exact t_mem
  simp only [UniqueConstantRemapping, nmem']
  simp only [GroundTerm.cast_withFreshConstants_const]
  simp [GroundTerm.const, nmem_rs]

/-- TODO -/
theorem UniqueConstantRemapping_of_mem_skeleton [Inhabited sig.C] {rs : RuleSet sig} {trg : RTrigger rs} :
    ∀ {t}, t ∈ trg.val.termSkeleton.map GroundTerm.cast_withFreshConstants -> (UniqueConstantRemapping trg) t = t := by
  intro t t_mem
  simp [UniqueConstantRemapping, t_mem]

/-- TODO -/
theorem UniqueConstantRemapping_of_mem_rs_constants [Inhabited sig.C] {rs : RuleSet sig} {trg : RTrigger rs} :
    ∀ {c}, c ∈ rs.constants -> (UniqueConstantRemapping trg) (GroundTerm.const c).cast_withFreshConstants = (GroundTerm.const c).cast_withFreshConstants := by
  intro c c_mem
  simp only [UniqueConstantRemapping]; split; rfl
  simp only [GroundTerm.cast_withFreshConstants_const]
  simp [GroundTerm.const, c_mem]

/-- TODO -/
theorem UniqueConstantRemapping_func_of_nmem_skeleton_of_mem_rules [Inhabited sig.C] {rs : RuleSet sig} {trg : RTrigger rs} :
    ∀ {func} {ts} {arity_ok}, .func func ts arity_ok ∉ trg.val.termSkeleton -> func.rule ∈ rs ->
    (UniqueConstantRemapping trg) (GroundTerm.func func ts arity_ok).cast_withFreshConstants = .const (.inr func) := by
  intro func ts arity_ok nmem r_mem
  have nmem' : (GroundTerm.func func ts arity_ok).cast_withFreshConstants ∉
    (trg.val.termSkeleton.map (GroundTerm.cast_withFreshConstants (Fresh := SkolemFS sig))) := by
    intro contra; rw [List.mem_map] at contra; rcases contra with ⟨t, t_mem, contra⟩
    apply nmem; rw [← GroundTerm.cast_withFreshConstants_inj contra]; exact t_mem
  simp only [UniqueConstantRemapping, nmem']
  rw [GroundTerm.cast_withFreshConstants_func]
  have r_mem' : (func.cast_withFreshConstants (Fresh := SkolemFS sig)).rule ∈ rs.cast_withFreshConstants := by
    apply Set.mem_map_of_mem; exact r_mem
  simp [GroundTerm.func, r_mem']

/-- TODO -/
@[simp, grind =]
theorem UniqueConstantRemapping_idempotent [Inhabited sig.C] {rs : RuleSet sig} {trg : RTrigger rs} :
    ∀ {t}, (UniqueConstantRemapping trg) ((UniqueConstantRemapping trg) t) = UniqueConstantRemapping trg t := by sorry

/-- TODO -/
def UniqueConstantObsolescence [Inhabited sig.C] {rs : RuleSet sig} (hc : HeadChoice rs) (trg : RTrigger rs) :
    LaxObsolescenceCondition (sig.withFreshConstants (SkolemFS sig)) where
  cond := fun trg' _ => (h : trg'.rule ∈ rs.cast_withFreshConstants) ->
    RTrigger.output_for_headChoice ⟨trg', h⟩ hc.cast_withFreshConstants_rule_only =
      trg.cast_withFreshConstants.output_for_headChoice hc.cast_withFreshConstants_rule_only
  monotone := by simp

/-- TODO -/
def UniqueConstantOverapproximationStart [Inhabited sig.C] {rs : RuleSet sig} (rs_fin : rs.finite) (trg : RTrigger rs) :
    FactSet (sig.withFreshConstants (SkolemFS sig)) :=
  -- NOTE: The generalizedCriticalInstance automatically takes all rule constants into account.
  let criticalConstants : List sig.C := default :: (trg.val.termSkeleton.flatMap GroundTerm.constants)
  let criticalInstance := (rs.cast_withFreshConstants).generalizedCriticalInstance (by simpa using rs_fin) (criticalConstants.map .inl)
  let birthFacts := trg.val.birthFacts.map GroundTerm.cast_withFreshConstants.apply_generalized_atom
  (criticalInstance.val.map FunctionFreeFact.toFact) ∪ birthFacts.toSet

/-- TODO -/
theorem UniqueConstantOverapproximationStart_finite [Inhabited sig.C] {rs : RuleSet sig} {rs_fin : rs.finite} {trg : RTrigger rs} :
    (UniqueConstantOverapproximationStart rs_fin trg).finite := by
  apply Set.union_finite_of_both_finite
  . apply Set.map_finite_of_finite
    exact RuleSet.generalizedCriticalInstance_finite
  . exact List.finite_toSet _

/-- This is the function for uc-unblockability from the [RPC] paper. -/
def UniqueConstantOverapproximationFunction [Inhabited sig.C]
    (obs : ObsolescenceCondition sig) [ObsolescenceCondition.StableAcrossSignatureCast (SkolemFS sig) obs] :
    OverapproximationFunction (SkolemFS sig) obs := fun rs rs_fin hc trg =>
  parallelDeterminizedDerivation_result rs.cast_withFreshConstants (UniqueConstantObsolescence hc trg) (some hc.cast_withFreshConstants_rule_only) (UniqueConstantRemapping trg) (UniqueConstantOverapproximationStart rs_fin trg)

set_option pp.proofs true

/-- TODO -/
theorem UniqueConstantOverapproximationFunction.rpc_overapprox [Inhabited sig.C]
    {obs : ObsolescenceCondition sig} [ObsolescenceCondition.StableAcrossSignatureCast (SkolemFS sig) obs] :
    ∀ rs rs_fin hc trg, hc.consistent_for_same_rule ->
    (UniqueConstantOverapproximationFunction obs rs rs_fin hc trg).is_rpc_overapproximation obs rs hc trg := by
  intro rs rs_fin hc trg hc_consistent
  exists UniqueConstantRemapping trg
  constructor; intro c c_mem; apply UniqueConstantRemapping_of_mem_rs_constants; exists trg.val.rule; constructor; exact trg.property; apply Rule.head_constants_subset_constants; exact c_mem
  constructor; intro t t_mem; apply UniqueConstantRemapping_of_mem_skeleton; apply List.mem_map_of_mem; apply PreTrigger.mapped_frontier_sub_termSkeleton; exact t_mem
  intro kb rules_eq ct node node_mem
  let node' : (ct.subderivation_for_headChoice (hc.cast_of_rules_eq rules_eq)).Node := ⟨node, node_mem⟩
  show ¬List.toSet (trg.output_for_headChoice hc) ⊆ node'.val.facts →
    (UniqueConstantRemapping trg).applyFactSet (GroundTerm.cast_withFreshConstants.apply_generalized_atom_set node'.val.facts) ⊆
    UniqueConstantOverapproximationFunction obs rs rs_fin hc trg
  induction node' using ChaseDerivation.mem_rec with
  | head =>
    intro _
    simp only [ct.head_subderivation_for_headChoice]; rw [← RegularChaseNode.ingoingFacts_eq, ct.database_first.left]
    simp only [UniqueConstantOverapproximationFunction]
    intro f f_mem
    exists _, InfiniteList.head_mem
    rw [parallelDeterminizedDerivation_head]
    apply Set.mem_union_of_mem_left
    simp only [GroundTermMapping.applyFactSet, ← TermMapping.apply_generalized_atom_set_compose', TermMapping.mem_apply_generalized_atom_set] at f_mem
    rcases f_mem with ⟨f2, f2_mem, f_eq⟩
    have f_func_free : f.isFunctionFree := by
      rw [f_eq]; intro t; simp only [TermMapping.apply_generalized_atom, List.mem_map]
      intro ⟨s, s_mem, t_eq⟩
      rcases kb.db.toFactSet.property.right f2 f2_mem s s_mem with ⟨d, d_mem⟩
      rw [d_mem, Function.comp_apply] at t_eq
      -- TODO: This should also work without classical, if rs would already be a list...
      cases Classical.em (d ∈ rs.constants) with
      | inl d_mem_rs =>
        rw [UniqueConstantRemapping_of_mem_rs_constants d_mem_rs, GroundTerm.cast_withFreshConstants_const] at t_eq; exists (.inl d); rw [t_eq]
      | inr d_nmem_rs =>
        cases Decidable.em (.const d ∈ trg.val.termSkeleton) with
        | inl d_mem_skeleton =>
          rw [UniqueConstantRemapping_of_mem_skeleton (List.mem_map_of_mem d_mem_skeleton), GroundTerm.cast_withFreshConstants_const] at t_eq
          exists (.inl d); rw [t_eq]
        | inr d_nmem_skeleton =>
          rw [UniqueConstantRemapping_orig_const_of_nmem_skeleton_of_nmem_rs_constants d_nmem_skeleton d_nmem_rs] at t_eq
          exists default; rw [t_eq]
    rw [Set.mem_map]
    exists f.toFunctionFreeFact f_func_free; constructor
    . apply RuleSet.functionFreeFact_mem_generalizedCriticalInstance_of_constants_mem
      . sorry -- This will need an extra condition I think. First try to solve the induction step below.
      . intro c; simp only [List.mem_toSet, Fact.toFunctionFreeFact, List.map_attach_eq_pmap, List.mem_pmap]
        intro ⟨t, t_mem, c_eq⟩
        simp only [f_eq, TermMapping.apply_generalized_atom, List.mem_map] at t_mem
        rcases t_mem with ⟨s, s_mem, t_mem⟩
        rcases kb.db.toFactSet.property.right f2 f2_mem s s_mem with ⟨d, d_mem⟩
        rw [d_mem, Function.comp_apply] at t_mem
        -- TODO: This should also work without classical, if rs would already be a list...
        cases Classical.em (d ∈ rs.constants) with
        | inl d_mem_rs =>
          rw [UniqueConstantRemapping_of_mem_rs_constants d_mem_rs, GroundTerm.cast_withFreshConstants_const] at t_mem
          simp only [← t_mem] at c_eq; rw [← c_eq, GroundTerm.toConst_const]
          apply Set.mem_union_of_mem_right; rw [RuleSet.constants_cast_withFreshConstants]; apply Set.mem_map_of_mem; exact d_mem_rs
        | inr d_nmem_rs =>
          cases Decidable.em (.const d ∈ trg.val.termSkeleton) with
          | inl d_mem_skeleton =>
            rw [UniqueConstantRemapping_of_mem_skeleton (List.mem_map_of_mem d_mem_skeleton), GroundTerm.cast_withFreshConstants_const] at t_mem
            simp only [← t_mem] at c_eq; rw [← c_eq, GroundTerm.toConst_const]
            apply Set.mem_union_of_mem_left; rw [List.mem_toSet]; apply List.mem_map_of_mem; apply List.mem_cons_of_mem
            apply List.mem_flatMap_of_mem d_mem_skeleton; simp
          | inr d_nmem_skeleton =>
            rw [UniqueConstantRemapping_orig_const_of_nmem_skeleton_of_nmem_rs_constants d_nmem_skeleton d_nmem_rs] at t_mem
            simp only [← t_mem] at c_eq; rw [← c_eq, GroundTerm.toConst_const]
            apply Set.mem_union_of_mem_left; rw [List.mem_toSet]; apply List.mem_map_of_mem; simp
    . simp
  | step cd2 suffix ih next next_mem =>
    intro trg_result_not_sub
    simp only [GroundTermMapping.applyFactSet, ← TermMapping.apply_generalized_atom_set_compose']
    simp only [GroundTermMapping.applyFactSet, ← TermMapping.apply_generalized_atom_set_compose'] at ih
    specialize ih (by
      intro contra; apply trg_result_not_sub; apply Set.subset_trans contra; apply RegularChaseDerivation.facts_node_subset_every_mem
      apply cd2.next_mem_of_mem; exact next_mem)
    rw [← RegularChaseNode.ingoingFacts_eq]
    rw [cd2.facts_next next_mem]
    rw [TermMapping.apply_generalized_atom_set_union]
    rw [Set.union_subset_iff_both_subset]; constructor; exact ih
    have cd2_adheres : cd2.adheres_to_headChoice (hc.cast_of_rules_eq rules_eq) := by
      intro _ mem; apply ct.subderivation_for_headChoice_adheres_to_headChoice; exact ChaseDerivationSkeleton.mem_of_mem_suffix suffix _ mem
    have head_fin : cd2.head.facts.finite := by
      have mem := ChaseDerivationSkeleton.mem_of_mem_suffix suffix _ cd2.head_mem
      exact RegularChaseBranch.facts_finite_of_mem ⟨cd2.head, mem⟩
    suffices ∃ fs ∈ parallelDeterminizedDerivation rs.cast_withFreshConstants (UniqueConstantObsolescence hc trg) (some hc.cast_withFreshConstants_rule_only) (UniqueConstantRemapping trg) (UniqueConstantOverapproximationStart rs_fin trg), (TermMapping.apply_generalized_atom_set (UniqueConstantRemapping trg ∘ GroundTerm.cast_withFreshConstants) cd2.head.facts) ⊆ fs by
      rcases this with ⟨fs, fs_mem, head_sub_fs⟩
      intro f f_mem
      exists parallelDeterminizedDerivation_step rs.cast_withFreshConstants (UniqueConstantObsolescence hc trg) (some hc.cast_withFreshConstants_rule_only) (UniqueConstantRemapping trg) fs
      constructor; apply parallelDeterminizedDerivation_step_mem_of_mem; exact fs_mem
      rw [parallelDeterminizedDerivation_step_hc_some]
      apply Set.mem_union_of_mem_right
      rw [ChaseNode.origin_result_eq_of_adheres_to_headChoice (cd2.isSome_origin_next next_mem) (cd2_adheres _ (cd2.next_mem_of_mem _ next_mem))] at f_mem
      let origin := next.origin.get (cd2.isSome_origin_next next_mem)
      have f_mem : f ∈ TermMapping.apply_generalized_atom_set (UniqueConstantRemapping trg ∘ GroundTerm.cast_withFreshConstants) (List.toSet (origin.fst.output_for_headChoice (hc.cast_of_rules_eq rules_eq))) := f_mem
      -- TODO: this have could maybe be extracted into a separate result
      have f_mem' : f ∈ TermMapping.apply_generalized_atom_set (UniqueConstantRemapping trg) (List.toSet ((origin.fst.cast_withFreshConstants.extend_with_groundTermMapping (UniqueConstantRemapping trg)).output_for_headChoice (hc.cast_of_rules_eq rules_eq).cast_withFreshConstants_rule_only)) := by
        simp only [RTrigger.output_for_headChoice]; rw [← PreTrigger.apply_subs_for_mapped_head_eq _ _ (by grind), TermMapping.apply_generalized_atom_set_toSet, List.mem_toSet]; simp only [GroundSubstitution.apply_function_free_conj]; rw [← TermMapping.apply_generalized_atom_list_compose'];
        -- This is almost the same as in line above but at f_mem.
        simp only [RTrigger.output_for_headChoice] at f_mem; rw [← PreTrigger.apply_subs_for_mapped_head_eq _ _ (by grind), TermMapping.apply_generalized_atom_set_toSet, List.mem_toSet] at f_mem; simp only [GroundSubstitution.apply_function_free_conj] at f_mem; rw [← TermMapping.apply_generalized_atom_list_compose'] at f_mem
        conv => left; right; arg 1; simp only [PreTrigger.rule_extend_with_groundTermMapping, RTrigger.cast_withFreshConstants, PreTrigger.rule_cast_withFreshConstants, Rule.cast_withFreshConstants]
        simp only [List.getElem_map, FunctionFreeConjunction.cast_withFreshConstants]; rw [← TermMapping.apply_generalized_atom_list_compose']
        rw [TermMapping.mem_apply_generalized_atom_list] at f_mem; rcases f_mem with ⟨a, a_mem, f_mem⟩
        rw [TermMapping.mem_apply_generalized_atom_list]; exists a
        have hc_eq : ((hc.cast_of_rules_eq rules_eq).cast_withFreshConstants_rule_only (origin.fst.cast_withFreshConstants.extend_with_groundTermMapping (UniqueConstantRemapping trg))).val = ((hc.cast_of_rules_eq rules_eq) origin.fst).val := by
          simp only [← HeadChoice.forRule_eq_of_consistent_for_same_rule hc_consistent]
          exact (hc.cast_of_rules_eq rules_eq).cast_withFreshConstants_rule_only_eq (Fresh := SkolemFS sig) _ origin.fst.property
        constructor
        . simp only [hc_eq]; exact a_mem
        . rw [f_mem]; apply TermMapping.apply_generalized_atom_congr_left
          intro voc voc_mem
          cases voc with
          | const c => simp [VarOrConst.cast_withFreshConstants]
          | var v =>
            -- TODO: The following is very awkward and I do not even think I can resolve the remaining sorries using rewrites and simp (even though they should hold). We need auxiliary theorems I suppose...
            cases Decidable.em (v ∈ origin.fst.val.rule.existential_vars_for_head_disjunct _ ((hc.cast_of_rules_eq rules_eq) origin.fst).isLt) with
            | inl v_exis =>
              have v_exis' : v ∈ (origin.fst.cast_withFreshConstants.val.extend_with_groundTermMapping (UniqueConstantRemapping trg)).rule.existential_vars_for_head_disjunct _ ((hc.cast_of_rules_eq rules_eq).cast_withFreshConstants_rule_only (origin.fst.cast_withFreshConstants.extend_with_groundTermMapping (UniqueConstantRemapping trg))).isLt := by sorry
              have := (origin.fst.cast_withFreshConstants.val.extend_with_groundTermMapping (UniqueConstantRemapping trg)).apply_to_var_or_const_of_mem_existential_vars _ _ _ v_exis'
              simp [VarOrConst.cast_withFreshConstants, v_exis, this, PreTrigger.functional_term_for_var]
              sorry
            | inr v_exis =>
              have v_exis' : v ∉ (origin.fst.cast_withFreshConstants.val.extend_with_groundTermMapping (UniqueConstantRemapping trg)).rule.existential_vars_for_head_disjunct _ ((hc.cast_of_rules_eq rules_eq).cast_withFreshConstants_rule_only (origin.fst.cast_withFreshConstants.extend_with_groundTermMapping (UniqueConstantRemapping trg))).isLt := by sorry
              have := (origin.fst.cast_withFreshConstants.val.extend_with_groundTermMapping (UniqueConstantRemapping trg)).apply_to_var_or_const_of_not_mem_existential_vars _ _ _ v_exis'
              simp [VarOrConst.cast_withFreshConstants, v_exis, this]
              simp [PreTrigger.extend_with_groundTermMapping, RTrigger.cast_withFreshConstants, PreTrigger.cast_withFreshConstants, GroundSubstitution.cast_withFreshConstants]

      rw [TermMapping.mem_apply_generalized_atom_set] at f_mem'
      rcases f_mem' with ⟨f2, f2_mem, f_mem'⟩
      rw [f_mem']; apply TermMapping.apply_generalized_atom_mem_apply_generalized_atom_set
      exists (origin.fst.cast_of_rules_eq (Eq.symm rules_eq)).cast_withFreshConstants.extend_with_groundTermMapping (UniqueConstantRemapping trg)
      constructor
      . constructor
        . have loaded : origin.fst.val.loaded cd2.head.facts := (cd2.active_trigger_origin_next next_mem).left
          apply Set.subset_trans _ head_sub_fs
          rw [TermMapping.apply_generalized_atom_set_compose']
          apply PreTrigger.extend_with_groundTermMapping_loaded_of_loaded
          . intro d d_mem
            suffices ∃ c ∈ rs.constants, d = .inl c by
              rcases this with ⟨c, c_mem, d_eq⟩
              rw [d_eq, ← GroundTerm.cast_withFreshConstants_const]
              apply UniqueConstantRemapping_of_mem_rs_constants; exact c_mem
            simp only [RTrigger.cast_withFreshConstants, PreTrigger.rule_cast_withFreshConstants, Rule.cast_withFreshConstants, FunctionFreeConjunction.consts_cast_withFreshConstants, List.mem_map] at d_mem; rcases d_mem with ⟨c, c_mem, d_mem⟩
            exists c; constructor
            . exists origin.fst.val.rule; constructor; rw [rules_eq]; exact origin.fst.property; apply Rule.body_constants_subset_constants; exact c_mem
            . exact Eq.symm d_mem
          . sorry -- This should be easy.
        . intro contra; simp only [UniqueConstantObsolescence] at contra
          apply trg_result_not_sub
          suffices origin.fst.output_for_headChoice (hc.cast_of_rules_eq rules_eq) = trg.output_for_headChoice hc by
            rw [← this, ← ChaseNodeOrigin.result_eq_of_adheres_to_headChoice (cd2_adheres _ (cd2.next_mem_of_mem _ next_mem) origin (by simp [origin, RegularChaseNode.origin_eq]))]
            apply next.facts_contain_origin_result; simp [origin]
          specialize contra (by simp only [RTrigger.cast_withFreshConstants, PreTrigger.rule_extend_with_groundTermMapping, PreTrigger.rule_cast_withFreshConstants]; apply Set.mem_map_of_mem; rw [rules_eq]; exact origin.fst.property)
          rw [RTrigger.output_for_headChoice_cast_withFreshConstants_of_consistent_for_same_rule hc_consistent] at contra
          apply (List.map_inj_right (fun _ _ => TermMapping.apply_generalized_atom_inj_of_inj (GroundTerm.cast_withFreshConstants_inj (Fresh := SkolemFS sig)))).mp
          simp only [TermMapping.apply_generalized_atom_list] at contra
          rw [← contra]
          -- TODO: Having the extension outside the cast and not being able to flip is annoying. But it's also not clear to me that an auxiliary result could be for that...
          sorry
      . rw [List.mem_toSet] at f2_mem; exact f2_mem
    -- TODO: This might require suitable result on the parallelDeterminizedDerivation.
    sorry

/-- TODO -/
theorem UniqueConstantOverapproximationFunction.repeatable [Inhabited sig.C]
    {obs : ObsolescenceCondition sig} [ObsolescenceCondition.StableAcrossSignatureCast (SkolemFS sig) obs] :
    ∀ rs rs_fin hc trg, (UniqueConstantOverapproximationFunction obs).trigger_repeatable rs rs_fin hc trg := by
  intro rs rs_fin hc trg g g_rev trg_unblk
  sorry

/-- TODO -/
def UniqueConstantOverapproximation [Inhabited sig.C] (obs : ObsolescenceCondition sig) [ObsolescenceCondition.StableAcrossSignatureCast (SkolemFS sig) obs] :
    RepeatableUnblockability (SkolemFS sig) obs where
  overapprox := UniqueConstantOverapproximationFunction obs
  rpc_overapprox := UniqueConstantOverapproximationFunction.rpc_overapprox
  repeatable := UniqueConstantOverapproximationFunction.repeatable

/-- This is the function for *-unblockability from the [RPC] paper. -/
def DeterminizedStarOverapproximationFunction [Inhabited sig.C]
    (obs : ObsolescenceCondition sig) [ObsolescenceCondition.StableAcrossSignatureCast (SkolemFS sig) obs] :
    OverapproximationFunction (SkolemFS sig) obs := fun rs rs_fin hc trg =>
  -- NOTE: The generalizedCriticalInstance automatically takes all rule constants into account.
  let criticalConstants : List sig.C := default :: (trg.val.termSkeleton.flatMap GroundTerm.constants)
  let criticalInstance := (rs.cast_withFreshConstants).generalizedCriticalInstance (by simpa using rs_fin) (criticalConstants.map .inl)
  let birthFacts := trg.val.birthFacts.map GroundTerm.cast_withFreshConstants.apply_generalized_atom
  let start : FactSet (sig.withFreshConstants (SkolemFS sig)) := (criticalInstance.val.map FunctionFreeFact.toFact) ∪ birthFacts.toSet
  have start_finite : start.finite := by apply Set.union_finite_of_both_finite; apply Set.map_finite_of_finite; exact criticalInstance.property; exact List.finite_toSet _

  let localObs : LaxObsolescenceCondition (sig.withFreshConstants (SkolemFS sig)) := {
    cond := fun trg' _ => trg'.mapped_head = trg.cast_withFreshConstants.val.mapped_head
    monotone := by simp
  }

  let remapping : GroundTermMapping (sig.withFreshConstants (SkolemFS sig)) := fun t =>
    if t ∈ (trg.val.termSkeleton.map GroundTerm.cast_withFreshConstants)
    then t
    else match t with
      | .const (.inl c) =>
        -- TODO: This sould not need classical but for this probably really need to pass a list of rules instead of a set...
        have dec := Classical.propDecidable (c ∈ rs.constants)
        if c ∈ rs.constants then t else .const default
      | _ => .const default

  parallelDeterminizedDerivation_result rs.cast_withFreshConstants localObs none remapping start

/-- TODO -/
theorem DeterminizedStarOverapproximationFunction.superset_UniqueConstantOverapproximation [Inhabited sig.C]
    {obs : ObsolescenceCondition sig} [ObsolescenceCondition.StableAcrossSignatureCast (SkolemFS sig) obs] :
    ∀ rs rs_fin hc trg, (UniqueConstantOverapproximationFunction obs rs rs_fin hc trg) ⊆ (DeterminizedStarOverapproximationFunction obs rs rs_fin hc trg) := by
  sorry

/-- TODO -/
theorem DeterminizedStarOverapproximationFunction.rpc_overapprox [Inhabited sig.C]
    {obs : ObsolescenceCondition sig} [ObsolescenceCondition.StableAcrossSignatureCast (SkolemFS sig) obs] :
    ∀ rs rs_fin hc trg, (DeterminizedStarOverapproximationFunction obs rs rs_fin hc trg).is_rpc_overapproximation obs rs hc trg := by
  intro rs rs_fin hc trg
  apply FactSet.is_rpc_overapproximation_of_superset (UniqueConstantOverapproximationFunction.rpc_overapprox rs rs_fin hc trg)
  exact superset_UniqueConstantOverapproximation rs rs_fin hc trg

/-- TODO -/
theorem DeterminizedStarOverapproximationFunction.repeatable [Inhabited sig.C]
    {obs : ObsolescenceCondition sig} [ObsolescenceCondition.StableAcrossSignatureCast (SkolemFS sig) obs] :
    ∀ rs rs_fin hc trg, (DeterminizedStarOverapproximationFunction obs).trigger_repeatable rs rs_fin hc trg := by
  intro rs rs_fin hc trg g g_rev trg_unblk
  sorry

/-- TODO -/
def DeterminizedStarOverapproximation [Inhabited sig.C] (obs : ObsolescenceCondition sig) [ObsolescenceCondition.StableAcrossSignatureCast (SkolemFS sig) obs] :
    RepeatableUnblockability (SkolemFS sig) obs where
  overapprox := DeterminizedStarOverapproximationFunction obs
  rpc_overapprox := DeterminizedStarOverapproximationFunction.rpc_overapprox
  repeatable := DeterminizedStarOverapproximationFunction.repeatable

end SpecificConditions

