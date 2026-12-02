/-
Copyright 2026 Lukas Gerlach
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ExistentialRules.ChaseSequence.Nontermination.Unblockability
public import ExistentialRules.ChaseSequence.Nontermination.ReversibleConstantMappings
public import ExistentialRules.ChaseSequence.Nontermination.TermSkeleton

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
  (rs : RuleSet sig) -> HeadChoice rs -> RTrigger rs -> FactSet (sig.withFreshConstants Fresh)

namespace OverapproximationFunction

variable {Fresh : Type u} [DecidableEq Fresh] {obs : ObsolescenceCondition sig} [ObsolescenceCondition.StableAcrossSignatureCast Fresh obs]

/-- A trigger is unblockable with respect to a specific overapproximation function
if it is deterministic Datalog or if it is not obsolete for the overapproxmiation. -/
def trigger_unblockable (overapprox : OverapproximationFunction Fresh obs)
    (rs : RuleSet sig) (hc : HeadChoice rs) (trg : RTrigger rs) : Prop :=
  (trg.val.rule.isDatalog ∧ trg.val.rule.isDeterministic) ∨ ¬ obs.cast_withFreshConstants.cond trg.val.cast_withFreshConstants (overapprox rs hc trg)

/-- This rather involved condition makes sure that a trigger can be repeated in the sense that applying a reversible constant mapping after
the substitution yields a trigger that is unblockable, given that the original trigger was also unblockable.
This is the condition proven in Lemma 4 in the [RPC] paper. -/
@[expose]
def trigger_repeatable [Inhabited sig.C] (overapprox : OverapproximationFunction Fresh obs)
    (rs : RuleSet sig) (hc : HeadChoice rs) (trg : RTrigger rs) : Prop :=
  ∀ (g : ConstantMapping sig), g.isReversible trg.val.termSkeleton.toSet ->
    (overapprox.trigger_unblockable rs hc trg) ->
    (overapprox.trigger_unblockable rs hc (trg.extend_with_groundTermMapping g.apply_ground_term))

end OverapproximationFunction

/-- A `RepeatableUnblockability` condition is an overapproximation function for that we know that the function result adheres to `is_rpc_overapproximation` and for that the `trigger_unblockable` property holds for each trigger. -/
structure RepeatableUnblockability [Inhabited sig.C]
    (Fresh : Type u) [DecidableEq Fresh]
    (obs : ObsolescenceCondition sig) [ObsolescenceCondition.StableAcrossSignatureCast Fresh obs] where
  overapprox : OverapproximationFunction Fresh obs
  rpc_overapprox : ∀ rs hc (trg : RTrigger rs), (overapprox rs hc trg).is_rpc_overapproximation obs rs hc trg
  repeatable : ∀ rs hc (trg : RTrigger rs), overapprox.trigger_repeatable rs hc trg

namespace RepeatableUnblockability

variable [Inhabited sig.C] {Fresh : Type u} [DecidableEq Fresh] {obs : ObsolescenceCondition sig} [ObsolescenceCondition.StableAcrossSignatureCast Fresh obs]

/-- We lift the `OverapproximationFunction.trigger_unblockable` property to `RepeatableUnblockability` in the obvious way. -/
@[expose]
def trigger_unblockable (unblk : RepeatableUnblockability Fresh obs)
    (rs : RuleSet sig) (hc : HeadChoice rs) (trg : RTrigger rs) : Prop :=
  unblk.overapprox.trigger_unblockable rs hc trg

/--
If `RepeatableUnblockability.trigger_unblockable` holds for a trigger, then `Trigger.rsUnblockable` follows for each equivalent trigger.
This is due to the `RepeatableUnblockability.rpc_overapprox` condition and
follows mainly from `RTrigger.rsUnblockable_of_equiv_trigger_not_obsolete_for_overapproximation`.
-/
theorem rsUnblockable_of_equiv_of_trigger_unblockable
    (obs_propagates : (obs.cast_withFreshConstants (Fresh := Fresh)).propagates_under_term_mapping_of_no_fresh_term_occurs)
    {unblk : RepeatableUnblockability Fresh obs}
    {rs : RuleSet sig} {hc : HeadChoice rs}
    (hc_consistent : hc.consistent_for_equivalent_triggers)
    (trg : RTrigger rs) :
    unblk.trigger_unblockable rs hc trg -> ∀ trg', trg.equiv trg' -> trg'.rsUnblockable obs rs hc := by
  intro unblockable_for_condition trg' equiv
  cases unblockable_for_condition with
  | inl isDetDatalog => rw [equiv.left] at isDetDatalog; exact RTrigger.rsUnblockable_of_isDatalog_of_isDeterministic isDetDatalog.left isDetDatalog.right
  | inr not_obs =>
    apply trg.rsUnblockable_of_equiv_trigger_not_obsolete_for_overapproximation obs_propagates hc_consistent (unblk.rpc_overapprox rs hc trg)
    . exact not_obs
    . exact equiv

/--
As a special case of the above theorem, we obtain that `RepeatableUnblockability.trigger_unblockable` implies `Trigger.rsUnblockable` for the same trigger.
-/
theorem rsUnblockable_of_trigger_unblockable
    (obs_propagates : (obs.cast_withFreshConstants (Fresh := Fresh)).propagates_under_term_mapping_of_no_fresh_term_occurs)
    {unblk : RepeatableUnblockability Fresh obs}
    {rs : RuleSet sig} {hc : HeadChoice rs}
    (hc_consistent : hc.consistent_for_equivalent_triggers)
    (trg : RTrigger rs) :
    unblk.trigger_unblockable rs hc trg -> trg.rsUnblockable obs rs hc := by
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
    (rs_finite : rs.finite)
    (hc_consistent : hc.consistent_for_equivalent_triggers)
    (trg : RTrigger rs)
    (hc_exis : trg.val.rule.existential_vars_for_head_disjunct (hc trg).val (hc trg).isLt ≠ [])
    (frontier_only_constants : ∀ t ∈ trg.val.mapped_frontier, ∃ c, t = .const c) :
    ¬ unblk.trigger_unblockable rs hc trg := by
  intro contra
  rcases Trigger.not_rsUnblockable_of_hc_exis_of_frontier_only_constants rs_finite hc_consistent hc_exis frontier_only_constants with ⟨trg', equiv, not_unblk⟩
  apply not_unblk
  exact rsUnblockable_of_equiv_of_trigger_unblockable RestrictedObsolescence.propagates_under_term_mapping_of_no_fresh_term_occurs hc_consistent trg contra _ equiv

end RestrictedObsolescenceOnly

end RepeatableUnblockability

