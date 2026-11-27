/-
Copyright 2026 Lukas Gerlach
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ExistentialRules.ChaseSequence.HeadChoice

open CustomBasicDatastructures

/-!
# Signature with Fresh Constants

For some constructions, we want to consider fresh constants.
If we know up front which constants we might need,
we can simply extend the signature using a Sum type to know which constants occurred before and which ones are fresh.
In particular, this gives us a trivial way to have a fresh constant for each variable or each Skolem function symbol.

Note that this is a bit different for what we do in the MFA backtracking.
There we introduce fresh constants on the fly during the construction of the backtracking.
Maybe this can be refactored at a later point but it is also not too obvious to see up front,
which constants would be required for the construction.
-/

public section

/-- We can extend a signature with a type for fresh constants by setting the constants to be a Sum type of the original constants and the fresh type. -/
abbrev Signature.withFreshConstants (sig : Signature) (Fresh : Type u) : Signature := {
  Preds := sig.Preds
  V := sig.V
  C := Sum sig.C Fresh
}

instance {sig : Signature} {Fresh : Type u} [Inhabited sig.C] : Inhabited (sig.withFreshConstants Fresh).C where
  default := .inl default

variable {sig : Signature} [DecidableEq sig.C] [DecidableEq sig.V]
variable {Fresh : Type u} [DecidableEq Fresh]

/-- Change the constant of a `VarOrConst` into the Sum type of `Signature.withFreshConstants`. -/
@[expose]
def VarOrConst.cast_withFreshConstants : TermMapping (VarOrConst sig) (VarOrConst (sig.withFreshConstants Fresh))
| .const c => .const (.inl c)
| .var v => .var v

/-- Change the Sum type of `Signature.withFreshConstants` back into sig.C, given that the VarOrConst resulted from casting. -/
@[expose]
def VarOrConst.cast_back_withFreshConstants : TermMapping {voc : VarOrConst (sig.withFreshConstants Fresh) // ∃ (voc2 : VarOrConst sig), voc = voc2.cast_withFreshConstants} (VarOrConst sig)
| ⟨.const (.inl c), _⟩ => .const c
| ⟨.var v, _⟩ => var v

/-- When casting and casting back, we obtain the original VarOrConst. -/
@[simp, grind =]
theorem VarOrConst.cast_withFreshConstants_and_back_roundtrip {voc : VarOrConst sig} :
    cast_back_withFreshConstants ⟨(voc.cast_withFreshConstants (Fresh := Fresh)), by exists voc⟩ = voc := by
  simp only [cast_back_withFreshConstants, cast_withFreshConstants]
  cases voc <;> simp

/-- Calling `VarOrConst.filterConsts` after `cast_withFreshConstants` can be simplified to simply mapping over the original filtered constants. -/
@[simp, grind =]
theorem VarOrConst.filterConsts_after_cast_withFreshConstants {l : List (VarOrConst sig)} :
    VarOrConst.filterConsts (l.map (VarOrConst.cast_withFreshConstants (Fresh := Fresh))) = (VarOrConst.filterConsts l).map .inl := by
  induction l with
  | nil => simp [VarOrConst.filterConsts]
  | cons hd tl ih =>
    simp only [List.map_cons, VarOrConst.filterConsts]
    cases hd <;> (simp [VarOrConst.cast_withFreshConstants]; exact ih)

/-- Calling `VarOrConst.filterVars` after `cast_withFreshConstants` is the same as only calling `VarOrConst.filterVars`. -/
@[simp, grind =]
theorem VarOrConst.filterVars_after_cast_withFreshConstants {l : List (VarOrConst sig)} :
    VarOrConst.filterVars (l.map (VarOrConst.cast_withFreshConstants (Fresh := Fresh))) = VarOrConst.filterVars l := by
  induction l with
  | nil => simp [VarOrConst.filterVars]
  | cons hd tl ih =>
    simp only [List.map_cons, VarOrConst.filterVars]
    cases hd <;> (simp [VarOrConst.cast_withFreshConstants]; exact ih)

variable [DecidableEq sig.P]

/-- This applies `VarOrConst.cast_withFreshConstants` to a `FunctionFreeConjunction`. -/
@[expose]
def FunctionFreeConjunction.cast_withFreshConstants (conj : FunctionFreeConjunction sig) : FunctionFreeConjunction (sig.withFreshConstants Fresh) :=
  VarOrConst.cast_withFreshConstants.apply_generalized_atom_list conj

/-- Change the Sum type of `Signature.withFreshConstants` back into sig, given that the FunctionFreeConjunction resulted from casting. -/
@[expose]
def FunctionFreeConjunction.cast_back_withFreshConstants {conj : FunctionFreeConjunction (sig.withFreshConstants Fresh)}
    (resulted_from_cast : ∃ (conj2 : FunctionFreeConjunction sig), conj = conj2.cast_withFreshConstants) : FunctionFreeConjunction sig :=
  let mapper : TermMapping {voc : VarOrConst (sig.withFreshConstants Fresh) // voc ∈ conj.terms} {voc : VarOrConst (sig.withFreshConstants Fresh) // ∃ (voc2 : VarOrConst sig), voc = voc2.cast_withFreshConstants} := fun voc => ⟨voc.val, by
    rcases resulted_from_cast with ⟨conj2, conj_eq⟩
    simp only [FunctionFreeConjunction.cast_withFreshConstants] at conj_eq
    have prop := voc.property; simp only [conj_eq, FunctionFreeConjunction.terms, List.mem_flatMap, TermMapping.mem_apply_generalized_atom_list] at prop
    rcases prop with ⟨a, ⟨b, b_mem, a_eq⟩, voc_mem⟩; rw [a_eq] at voc_mem; simp only [TermMapping.apply_generalized_atom, List.mem_map] at voc_mem
    rcases voc_mem with ⟨voc2, voc2_mem, voc_eq⟩
    exists voc2; exact Eq.symm voc_eq⟩
  let conj' : List (GeneralizedAtom sig.Preds {voc : VarOrConst (sig.withFreshConstants Fresh) // voc ∈ conj.terms}) :=
    conj.attach.map (fun a => {
      predicate := a.val.predicate,
      terms := a.val.terms.attach.map (fun t => ⟨t.val, List.mem_flatMap_of_mem a.property t.property⟩)
      arity_ok := by simpa using a.val.arity_ok
    })
  VarOrConst.cast_back_withFreshConstants.apply_generalized_atom_list (mapper.apply_generalized_atom_list conj')

/-- Casting a `FunctionFreeConjunction` does not change its length. -/
@[simp, grind =]
theorem FunctionFreeConjunction.length_cast_withFreshConstants {conj : FunctionFreeConjunction sig} :
    (conj.cast_withFreshConstants (Fresh := Fresh)).length = conj.length := by
  simp [cast_withFreshConstants, TermMapping.apply_generalized_atom_list]

/-- When casting and casting back, we obtain the original FunctionFreeConjunction. -/
@[simp, grind =]
theorem FunctionFreeConjunction.cast_withFreshConstants_and_back_roundtrip {conj : FunctionFreeConjunction sig} :
    (conj.cast_withFreshConstants (Fresh := Fresh)).cast_back_withFreshConstants (by exists conj) = conj := by
  simp only [cast_back_withFreshConstants]
  apply List.ext_getElem;
  . simp [TermMapping.apply_generalized_atom_list]
  . intro i lt lt2
    simp only [TermMapping.apply_generalized_atom_list, cast_withFreshConstants]
    rw [GeneralizedAtom.mk.injEq]; constructor
    . simp [TermMapping.apply_generalized_atom]
    apply List.ext_getElem
    . simp
    intro j lt3 lt4
    simp [TermMapping.apply_generalized_atom]

/-- Then applying `cast_withFreshConstants` to a conjunction, the variables remain unchanged. -/
theorem FunctionFreeConjunction.vars_cast_withFreshConstants {conj : FunctionFreeConjunction sig} :
    FunctionFreeConjunction.vars (conj.cast_withFreshConstants (Fresh := Fresh)) = conj.vars := by
  simp only [cast_withFreshConstants, FunctionFreeConjunction.vars, TermMapping.apply_generalized_atom_list]
  rw [List.flatMap_map]
  congr
  apply funext
  intro a
  simp [FunctionFreeAtom.variables, TermMapping.apply_generalized_atom]

/-- Change the constant of a `Rule` into the Sum type of `Signature.withFreshConstants`. -/
@[expose]
def Rule.cast_withFreshConstants (r : Rule sig) : Rule (sig.withFreshConstants Fresh) where
  body := r.body.cast_withFreshConstants
  head := r.head.map FunctionFreeConjunction.cast_withFreshConstants

/-- Change the Sum type of `Signature.withFreshConstants` back into sig, given that the Rule resulted from casting. -/
@[expose]
def Rule.cast_back_withFreshConstants {r : Rule (sig.withFreshConstants Fresh)}
    (resulted_from_cast : ∃ (r2 : Rule sig), r = r2.cast_withFreshConstants) : Rule sig where
  body := r.body.cast_back_withFreshConstants (by rcases resulted_from_cast with ⟨r2, r_eq⟩; exists r2.body; rw [r_eq]; simp [cast_withFreshConstants])
  head := r.head.attach.map (fun head => head.val.cast_back_withFreshConstants (by
    rcases resulted_from_cast with ⟨r2, r_eq⟩
    have prop := head.property
    simp only [r_eq, cast_withFreshConstants, List.mem_map] at prop; rcases prop with ⟨conj2, _, head_eq⟩
    exists conj2; exact Eq.symm head_eq))

/-- The length of the `Rule.head` is not changed by `cast_withFreshConstants`.  -/
@[simp, grind =]
theorem Rule.length_head_cast_withFreshConstants {r : Rule sig} :
    (r.cast_withFreshConstants (Fresh := Fresh)).head.length = r.head.length := by
  simp [cast_withFreshConstants]

/-- When casting and casting back, we obtain the original Rule. -/
@[simp, grind =]
theorem Rule.cast_withFreshConstants_and_back_roundtrip {r : Rule sig} :
    (r.cast_withFreshConstants (Fresh := Fresh)).cast_back_withFreshConstants (by exists r) = r := by
  simp only [cast_back_withFreshConstants]
  rw [Rule.mk.injEq]; constructor
  . simp [cast_withFreshConstants]
  . apply List.ext_getElem
    . simp
    intro i lt lt2
    simp [cast_withFreshConstants]

/-- The constants of the cast rule are exactly the constants of the original rule (mapped to the left part of the sum type). -/
theorem Rule.constants_cast_withFreshConstants {r : Rule sig} :
    (r.cast_withFreshConstants (Fresh := Fresh)).constants = r.constants.map .inl := by
  simp only [Rule.constants, cast_withFreshConstants]
  rw [List.map_append, List.map_flatMap, List.flatMap_map]
  suffices ∀ conj : FunctionFreeConjunction sig, FunctionFreeConjunction.consts conj.cast_withFreshConstants = conj.consts.map .inl by rw [this]; simp [this]
  intro conj
  simp only [FunctionFreeConjunction.consts, FunctionFreeConjunction.cast_withFreshConstants, TermMapping.apply_generalized_atom_list]
  rw [List.map_flatMap, List.flatMap_map]
  congr
  apply funext
  intro a
  simp [FunctionFreeAtom.constants, TermMapping.apply_generalized_atom]

/-- When calling `Rule.cast_withFreshConstants`, the variables in each head disjunct remain untouched. -/
theorem Rule.vars_head_disjunct_cast_withFreshConstants {r : Rule sig} :
    ∀ {i : Nat} (lt : i < r.head.length),
    ((r.cast_withFreshConstants (Fresh := Fresh)).head[i]'(by grind)).vars = r.head[i].vars := by
  intro i lt; simp [cast_withFreshConstants, FunctionFreeConjunction.vars_cast_withFreshConstants]

/-- When calling `Rule.cast_withFreshConstants`, the variables in the body remain untouched. -/
@[simp, grind =]
theorem Rule.vars_body_cast_withFreshConstants {r : Rule sig} :
    (r.cast_withFreshConstants (Fresh := Fresh)).body.vars = r.body.vars := by
  simp [cast_withFreshConstants, FunctionFreeConjunction.vars_cast_withFreshConstants]

/-- The frontier of the cast rule remains unchanged. -/
@[simp, grind =]
theorem Rule.frontier_cast_withFreshConstants {r : Rule sig} : (r.cast_withFreshConstants (Fresh := Fresh)).frontier = r.frontier := by
  simp only [Rule.frontier]
  rw [vars_body_cast_withFreshConstants]
  congr
  apply funext; intro v
  simp only [List.any_eq, decide_eq_decide]
  simp only [List.exists_mem_iff_exists_getElem]
  constructor
  . intro ⟨i, lt, h⟩; rw [vars_head_disjunct_cast_withFreshConstants (by grind)] at h; exact ⟨_, _, h⟩
  . intro ⟨i, lt, h⟩; exists i, (by grind); rw [vars_head_disjunct_cast_withFreshConstants (by grind)]; exact h

/-- When calling `Rule.cast_withFreshConstants`, the existential variables in each head disjunct remain untouched. -/
theorem Rule.existential_vars_head_disjunct_cast_withFreshConstants {r : Rule sig} :
    ∀ {i : Nat} (lt : i < r.head.length),
    (r.cast_withFreshConstants (Fresh := Fresh)).existential_vars_for_head_disjunct i (by simpa using lt) = r.existential_vars_for_head_disjunct i lt := by
  simp only [existential_vars_for_head_disjunct]; intro i lt; rw [vars_head_disjunct_cast_withFreshConstants, frontier_cast_withFreshConstants]

/-- The cast rule isDatalog if and only if the original rule isDatalog. -/
@[simp, grind =]
theorem Rule.isDatalog_cast_withFreshConstants {r : Rule sig} : (r.cast_withFreshConstants (Fresh := Fresh)).isDatalog ↔ r.isDatalog := by
  simp only [Rule.isDatalog]
  rw [vars_body_cast_withFreshConstants]
  simp only [List.all_eq, decide_eq_true_eq]
  simp only [List.forall_mem_iff_forall_getElem]
  constructor
  . intro h i lt; specialize h i (by grind); rw [vars_head_disjunct_cast_withFreshConstants (by grind)] at h; exact h
  . intro h i lt; specialize h i (by grind); rw [vars_head_disjunct_cast_withFreshConstants (by grind)]; exact h

/-- Change the constant of a `RuleSet` into the Sum type of `Signature.withFreshConstants`. -/
@[expose]
def RuleSet.cast_withFreshConstants (rs : RuleSet sig) : RuleSet (sig.withFreshConstants Fresh) :=
  rs.map Rule.cast_withFreshConstants

/-- The constants of the cast rule set are exactly the constants of the original rule set (mapped to the left part of the sum type). -/
theorem RuleSet.constants_cast_withFreshConstants {rs : RuleSet sig} :
    (rs.cast_withFreshConstants (Fresh := Fresh)).constants = rs.constants.map .inl := by
  apply Set.ext
  intro c; rw [Set.mem_map]
  simp only [cast_withFreshConstants]
  constructor
  . intro ⟨r, r_mem, c_mem⟩
    rw [Set.mem_map] at r_mem; rcases r_mem with ⟨r', r'_mem, r_mem⟩
    rw [← r_mem, Rule.constants_cast_withFreshConstants, List.mem_map] at c_mem
    rcases c_mem with ⟨d, d_mem, c_mem⟩
    exists d; constructor; exists r'; exact c_mem
  . intro ⟨d, ⟨r, r_mem, d_mem⟩, c_eq⟩
    exists r.cast_withFreshConstants; constructor; exact Set.mem_map_of_mem r_mem
    rw [Rule.constants_cast_withFreshConstants, ← c_eq]
    exact List.mem_map_of_mem d_mem

/-- Cast a `SkolemFS` into `Signature.withFreshConstants` by casting its rule. -/
@[expose]
def SkolemFS.cast_withFreshConstants (func : SkolemFS sig) : SkolemFS (sig.withFreshConstants Fresh) where
  rule := func.rule.cast_withFreshConstants
  headIdx := func.headIdx
  headIdx_lt := by simpa using func.headIdx_lt
  v := func.v
  v_mem := by rw [Rule.existential_vars_head_disjunct_cast_withFreshConstants]; exact func.v_mem

/-- When casting, the function symbol arity remains unchanged. -/
@[simp, grind =]
theorem SkolemFS.arity_cast_withFreshConstants {func : SkolemFS sig} : (func.cast_withFreshConstants (Fresh := Fresh)).arity = func.arity := by
  simp [cast_withFreshConstants, arity]

/-- Change the constant of a `PreGroundTerm` into the Sum type of `Signature.withFreshConstants`. -/
@[expose]
def PreGroundTerm.cast_withFreshConstants : TermMapping (PreGroundTerm sig) (PreGroundTerm (sig.withFreshConstants Fresh))
| .leaf c => .leaf (.inl c)
| .inner func ts => .inner func.cast_withFreshConstants (ts.map cast_withFreshConstants)

theorem PreGroundTerm.arity_ok_cast_withFreshConstants {t : PreGroundTerm sig} :
    PreGroundTerm.arity_ok t -> PreGroundTerm.arity_ok (t.cast_withFreshConstants (Fresh := Fresh)) := by
  intro h; fun_induction cast_withFreshConstants
  . unfold PreGroundTerm.arity_ok; rfl
  . unfold PreGroundTerm.arity_ok at h; unfold PreGroundTerm.arity_ok; simp at *; grind

/-- Change the constant of a `GroundTerm` into the Sum type of `Signature.withFreshConstants`. -/
@[expose]
def GroundTerm.cast_withFreshConstants : TermMapping (GroundTerm sig) (GroundTerm (sig.withFreshConstants Fresh)) :=
  fun t => ⟨t.val.cast_withFreshConstants, t.val.arity_ok_cast_withFreshConstants t.property⟩

/-- Change the constant of a `GroundSubstitution` into the Sum type of `Signature.withFreshConstants`. -/
@[expose]
def GroundSubstitution.cast_withFreshConstants (subs : GroundSubstitution sig) : GroundSubstitution (sig.withFreshConstants Fresh) :=
  fun v => (subs v).cast_withFreshConstants

/-- Change the constant of a `PreTrigger` into the Sum type of `Signature.withFreshConstants`. -/
@[expose]
def PreTrigger.cast_withFreshConstants (trg : PreTrigger sig) : PreTrigger (sig.withFreshConstants Fresh) :=
  ⟨trg.rule.cast_withFreshConstants, trg.subs.cast_withFreshConstants⟩

/-- Change the constant of a `RTrigger` into the Sum type of `Signature.withFreshConstants`. -/
@[expose]
def RTrigger.cast_withFreshConstants {rules : RuleSet sig} (trg : RTrigger rules) : RTrigger (rules.cast_withFreshConstants (Fresh := Fresh)) :=
  ⟨trg.val.cast_withFreshConstants, Set.mem_map_of_mem trg.property⟩

/-- Change the constant of a `HeadChoice` into the Sum type of `Signature.withFreshConstants`. -/
@[expose]
def HeadChoice.cast_withFreshConstants_rule_only [Inhabited sig.C] {rules : RuleSet sig} (hc : HeadChoice rules) : HeadChoice (rules.cast_withFreshConstants (Fresh := Fresh)) :=
  fun trg =>
    let rule : Rule sig := trg.val.rule.cast_back_withFreshConstants (by
      have prop := trg.property; simp only [RuleSet.cast_withFreshConstants, Set.mem_map] at prop
      rcases prop with ⟨r2, _, r_eq⟩
      exists r2; exact Eq.symm r_eq)
    let trg' : RTrigger rules := ⟨⟨rule, default⟩, by
      have prop := trg.property; simp only [RuleSet.cast_withFreshConstants, Set.mem_map] at prop
      rcases prop with ⟨r2, r2_mem, r_eq⟩
      simp only [rule, ← r_eq]; rw [Rule.cast_withFreshConstants_and_back_roundtrip]
      exact r2_mem⟩
    ⟨(hc trg').val, by
      have lt := (hc trg').isLt
      simp only [trg', rule, Rule.cast_back_withFreshConstants, List.length_map, List.length_attach] at lt
      exact lt⟩

/-- The casted `HeadChoice` on a casted `Rule` behaves the same as the original `HeadChoice` on the original `Rule`. -/
theorem HeadChoice.cast_withFreshConstants_rule_only_eq [Inhabited sig.C] {rules : RuleSet sig} {hc : HeadChoice rules} :
    ∀ rule, (mem : rule ∈ rules) -> ((hc.cast_withFreshConstants_rule_only (Fresh := Fresh)).forRule (Set.mem_map_of_mem mem)).val = (hc.forRule mem).val := by
  intro rule mem
  simp only [forRule, cast_withFreshConstants_rule_only]
  congr <;> simp

/-- The casted `HeadChoice` is `HeadChoice.consistent_for_same_rule` by definition. -/
theorem HeadChoice.consistent_for_same_rule_of_cast_withFreshConstants_rule_only [Inhabited sig.C] {rules : RuleSet sig} {hc : HeadChoice rules} :
    (hc.cast_withFreshConstants_rule_only (Fresh := Fresh)).consistent_for_same_rule := by
  intro trg trg2 rule_eq
  simp only [cast_withFreshConstants_rule_only]
  congr

