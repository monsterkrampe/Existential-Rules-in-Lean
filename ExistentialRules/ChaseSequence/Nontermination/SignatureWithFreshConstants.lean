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

/-- `VarOrConst.cast_withFreshConstants` is injective. -/
theorem VarOrConst.cast_withFreshConstants_inj {voc voc2 : VarOrConst sig} :
    (voc.cast_withFreshConstants (Fresh := Fresh)) = voc2.cast_withFreshConstants -> voc = voc2 := by
  simp only [cast_withFreshConstants]; grind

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

/-- `FunctionFreeConjunction.cast_withFreshConstants` is injective. -/
theorem FunctionFreeConjunction.cast_withFreshConstants_inj {conj conj2 : FunctionFreeConjunction sig} :
    (conj.cast_withFreshConstants (Fresh := Fresh)) = conj2.cast_withFreshConstants -> conj = conj2 := by
  simp only [cast_withFreshConstants, TermMapping.apply_generalized_atom_list]
  rw [List.map_inj_right]
  . simp
  intro a b
  rw [GeneralizedAtom.mk.injEq, GeneralizedAtom.mk.injEq]
  simp only [TermMapping.apply_generalized_atom]
  intro ⟨pred_eq, ts_eq⟩; constructor; exact pred_eq
  apply (List.map_inj_right _).mp ts_eq
  intro _ _; exact VarOrConst.cast_withFreshConstants_inj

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

/-- When applying `cast_withFreshConstants` to a conjunction, the constants remain unchanged apart from wrapping them into the left Sum constructor. -/
@[simp, grind =]
theorem FunctionFreeConjunction.consts_cast_withFreshConstants {conj : FunctionFreeConjunction sig} :
    FunctionFreeConjunction.consts (conj.cast_withFreshConstants (Fresh := Fresh)) = conj.consts.map .inl := by
  simp only [consts, cast_withFreshConstants, TermMapping.apply_generalized_atom_list]
  rw [List.map_flatMap, List.flatMap_map]
  congr
  apply funext
  intro a
  simp [FunctionFreeAtom.constants, TermMapping.apply_generalized_atom]

/-- When applying `cast_withFreshConstants` to a conjunction, the variables remain unchanged. -/
@[simp, grind =]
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

/-- `Rule.cast_withFreshConstants` is injective. -/
theorem Rule.cast_withFreshConstants_inj {r r2 : Rule sig} :
    (r.cast_withFreshConstants (Fresh := Fresh)) = r2.cast_withFreshConstants -> r = r2 := by
  simp only [cast_withFreshConstants]
  rw [Rule.mk.injEq]
  rw [Rule.mk.injEq]
  rw [List.map_inj_right]
  . intro h; constructor; exact FunctionFreeConjunction.cast_withFreshConstants_inj h.left; exact h.right
  . intro _ _; exact FunctionFreeConjunction.cast_withFreshConstants_inj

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
@[simp, grind =]
theorem Rule.constants_cast_withFreshConstants {r : Rule sig} :
    (r.cast_withFreshConstants (Fresh := Fresh)).constants = r.constants.map .inl := by
  simp only [Rule.constants, cast_withFreshConstants]
  rw [List.map_append, List.map_flatMap, List.flatMap_map]
  simp [FunctionFreeConjunction.consts_cast_withFreshConstants]

/-- The head_constants of the cast rule are exactly the head_constants of the original rule (mapped to the left part of the sum type). -/
@[simp, grind =]
theorem Rule.head_constants_cast_withFreshConstants {r : Rule sig} :
    (r.cast_withFreshConstants (Fresh := Fresh)).head_constants = r.head_constants.map .inl := by
  simp only [Rule.head_constants, cast_withFreshConstants]
  rw [List.map_flatMap, List.flatMap_map]
  simp [FunctionFreeConjunction.consts_cast_withFreshConstants]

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

set_option pp.proofs true

/-- The cast rule set is finite if and only if it was finite before the cast. -/
@[simp, grind =]
theorem RuleSet.finite_cast_withFreshConstants {rs : RuleSet sig} :
    (rs.cast_withFreshConstants (Fresh := Fresh)).finite ↔ rs.finite := by
  constructor
  . intro ⟨l, _, eq⟩
    exists (l.attach.map (fun r => r.val.cast_back_withFreshConstants (by have prop := r.property; simp only [eq, cast_withFreshConstants, Set.mem_map] at prop; rcases prop with ⟨r2, _, r2_eq⟩; exists r2; rw [r2_eq]))).eraseDupsKeepRight
    constructor; exact List.nodup_eraseDupsKeepRight _
    intro r; simp only [List.mem_eraseDupsKeepRight, List.map_attach_eq_pmap, List.mem_pmap]
    constructor
    . intro ⟨r2, r2_mem, r_eq⟩
      rw [eq, cast_withFreshConstants, Set.mem_map] at r2_mem; rcases r2_mem with ⟨r3, r3_mem, r2_eq⟩
      simp only [← r2_eq, Rule.cast_withFreshConstants_and_back_roundtrip] at r_eq
      rw [← r_eq]; exact r3_mem
    . intro r_mem; exists r.cast_withFreshConstants, (by rw [eq]; apply Set.mem_map_of_mem; exact r_mem)
      exact Rule.cast_withFreshConstants_and_back_roundtrip
  . intro ⟨l, _, eq⟩; exists (l.map Rule.cast_withFreshConstants).eraseDupsKeepRight
    constructor; exact List.nodup_eraseDupsKeepRight _
    intro r; simp only [List.mem_eraseDupsKeepRight, List.mem_map]
    constructor
    . intro ⟨r2, r2_mem, r_eq⟩; rw [← r_eq]; apply Set.mem_map_of_mem; rw [← eq]; exact r2_mem
    . intro r_mem; simp only [cast_withFreshConstants, Set.mem_map] at r_mem; rcases r_mem with ⟨r2, r2_mem, r_eq⟩
      exists r2; rw [eq]; exact ⟨r2_mem, r_eq⟩

/-- The constants of the cast rule set are exactly the constants of the original rule set (mapped to the left part of the sum type). -/
@[simp, grind =]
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

/-- Change the Sum type of `Signature.withFreshConstants` back into sig.C, given that the SkolemFS resulted from casting. -/
@[expose]
def SkolemFS.cast_back_withFreshConstants (func : SkolemFS (sig.withFreshConstants Fresh))
    (resulted_from_cast : ∃ (r : Rule sig), func.rule = r.cast_withFreshConstants) : SkolemFS sig where
  rule := func.rule.cast_back_withFreshConstants resulted_from_cast
  headIdx := func.headIdx
  headIdx_lt := by simpa [Rule.cast_back_withFreshConstants] using func.headIdx_lt
  v := func.v
  v_mem := by
    rcases resulted_from_cast with ⟨r, resulted_from_cast⟩
    simp only [resulted_from_cast, Rule.cast_withFreshConstants_and_back_roundtrip];
    rw [← Rule.existential_vars_head_disjunct_cast_withFreshConstants (Fresh := Fresh)]; simp only [← resulted_from_cast]; exact func.v_mem

/-- When casting and casting back, we obtain the original SkolemFS. -/
@[simp, grind =]
theorem SkolemFS.cast_withFreshConstants_and_back_roundtrip {func : SkolemFS sig} :
    (func.cast_withFreshConstants (Fresh := Fresh)).cast_back_withFreshConstants (by exists func.rule) = func := by
  simp [cast_back_withFreshConstants, cast_withFreshConstants]

/-- When casting, the function symbol arity remains unchanged. -/
@[simp, grind =]
theorem SkolemFS.arity_cast_withFreshConstants {func : SkolemFS sig} : (func.cast_withFreshConstants (Fresh := Fresh)).arity = func.arity := by
  simp [cast_withFreshConstants, arity]

/-- `SkolemFS.cast_withFreshConstants` is injective. -/
theorem SkolemFS.cast_withFreshConstants_inj {func func2 : SkolemFS sig} :
    (func.cast_withFreshConstants (Fresh := Fresh)) = func2.cast_withFreshConstants -> func = func2 := by
  simp only [cast_withFreshConstants]
  rw [SkolemFS.mk.injEq]
  rw [SkolemFS.mk.injEq]
  intro ⟨rule_eq, idx_eq, v_eq⟩
  constructor
  . exact Rule.cast_withFreshConstants_inj rule_eq
  . exact ⟨idx_eq, v_eq⟩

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

/-- Simp theorem for casting a `GroundTerm.const`. -/
@[simp, grind =]
theorem GroundTerm.cast_withFreshConstants_const {c : sig.C} : (GroundTerm.const c).cast_withFreshConstants (Fresh := Fresh) = .const (.inl c) := by
  simp [cast_withFreshConstants, const, PreGroundTerm.cast_withFreshConstants]

/-- Simp theorem for casting a `GroundTerm.func`. -/
@[simp, grind =]
theorem GroundTerm.cast_withFreshConstants_func {func : SkolemFS sig} {ts : List (GroundTerm sig)} {arity_ok : ts.length = func.arity} :
    (GroundTerm.func func ts arity_ok).cast_withFreshConstants (Fresh := Fresh) =
    .func func.cast_withFreshConstants (ts.map cast_withFreshConstants) (by simpa) := by
  simp only [cast_withFreshConstants, GroundTerm.func, PreGroundTerm.cast_withFreshConstants]
  rw [Subtype.mk.injEq, FiniteTree.inner.injEq]; constructor; rfl
  apply List.ext_getElem
  . simp
  simp [cast_withFreshConstants]

/-- `GroundTerm.cast_withFreshConstants` is injective. -/
theorem GroundTerm.cast_withFreshConstants_inj {s t : GroundTerm sig} :
    s.cast_withFreshConstants (Fresh := Fresh) = t.cast_withFreshConstants -> s = t := by
  induction s generalizing t with
  | const c =>
    cases t with
    | const d => simp
    | func _ _ _ => intro contra; exfalso; simp only [GroundTerm.cast_withFreshConstants_const, GroundTerm.cast_withFreshConstants_func] at contra; exact GroundTerm.func_neq_const (Eq.symm contra)
  | func func ts arity_ok ih =>
    cases t with
    | const d => intro contra; exfalso; simp only [GroundTerm.cast_withFreshConstants_const, GroundTerm.cast_withFreshConstants_func] at contra; exact GroundTerm.func_neq_const contra
    | func func2 ts2 arity_ok2 =>
      simp only [GroundTerm.cast_withFreshConstants_func]
      rw [GroundTerm.func.injEq]; intro h
      rw [GroundTerm.func.injEq]
      have func_eq : func = func2 := SkolemFS.cast_withFreshConstants_inj h.left
      constructor; exact func_eq
      apply List.ext_getElem
      . rw [arity_ok, arity_ok2, func_eq]
      intro i lt lt2
      apply ih
      . simp
      have h := h.right; rw [List.ext_getElem_iff] at h
      simp only [List.getElem_map] at h
      apply h.right i <;> grind

/-- Change the constant of a `GroundSubstitution` into the Sum type of `Signature.withFreshConstants`. -/
@[expose]
def GroundSubstitution.cast_withFreshConstants (subs : GroundSubstitution sig) : GroundSubstitution (sig.withFreshConstants Fresh) :=
  fun v => (subs v).cast_withFreshConstants

/-- Casting a substitution is the same as casting the resulting term. -/
theorem GroundSubstitution.cast_withFreshConstants_swap_apply_var_or_const {subs : GroundSubstitution sig} :
    subs.cast_withFreshConstants.apply_var_or_const ∘ VarOrConst.cast_withFreshConstants (Fresh := Fresh) =
    GroundTerm.cast_withFreshConstants ∘ subs.apply_var_or_const := by
  apply funext; intro voc; simp only [Function.comp_apply]
  cases voc <;> simp [GroundSubstitution.cast_withFreshConstants, GroundSubstitution.apply_var_or_const, VarOrConst.cast_withFreshConstants]

/-- Change the constant of a `PreTrigger` into the Sum type of `Signature.withFreshConstants`. -/
@[expose]
def PreTrigger.cast_withFreshConstants (trg : PreTrigger sig) : PreTrigger (sig.withFreshConstants Fresh) :=
  ⟨trg.rule.cast_withFreshConstants, trg.subs.cast_withFreshConstants⟩

/-- The rule of a casted trigger is the casted rule of the original trigger. -/
@[simp, grind =]
theorem PreTrigger.rule_cast_withFreshConstants {trg : PreTrigger sig} :
    (trg.cast_withFreshConstants (Fresh := Fresh)).rule = trg.rule.cast_withFreshConstants := by
  simp [cast_withFreshConstants]

/-- The mapped_frontier of a casted trigger results from casting all terms in the original mapped_frontier. -/
@[simp, grind =]
theorem PreTrigger.mapped_frontier_cast_withFreshConstants {trg : PreTrigger sig} :
    (trg.cast_withFreshConstants (Fresh := Fresh)).mapped_frontier = trg.mapped_frontier.map GroundTerm.cast_withFreshConstants := by
  simp [cast_withFreshConstants, mapped_frontier, GroundSubstitution.cast_withFreshConstants]

/-- The functional terms of a casted trigger results from casting all functional terms in the original trigger. -/
theorem PreTrigger.functional_term_for_var_cast_withFreshConstants {trg : PreTrigger sig} :
    ∀ i (lt : i < trg.rule.head.length) v (v_mem : v ∈ trg.rule.existential_vars_for_head_disjunct i lt),
    (trg.cast_withFreshConstants (Fresh := Fresh)).functional_term_for_var i (by simp [lt]) v (by simpa [Rule.existential_vars_head_disjunct_cast_withFreshConstants lt] using v_mem) =
    (trg.functional_term_for_var i lt v v_mem).cast_withFreshConstants := by
  intro i lt v v_mem
  simp [PreTrigger.functional_term_for_var, SkolemFS.cast_withFreshConstants]

/-- The `PreTrigger.subs_for_mapped_head` is compatible with `cast_withFreshConstants`. -/
theorem PreTrigger.subs_for_mapped_head_cast_withFreshConstants {trg : PreTrigger sig} :
    ∀ i (lt : i < trg.rule.head.length),
    (trg.cast_withFreshConstants (Fresh := Fresh)).subs_for_mapped_head i (by simpa) =
    (trg.subs_for_mapped_head i lt).cast_withFreshConstants := by
  intro i lt
  apply funext; intro v
  simp only [GroundSubstitution.cast_withFreshConstants, subs_for_mapped_head]
  cases Decidable.em (v ∈ trg.rule.existential_vars_for_head_disjunct i lt) with
  | inl v_mem =>
    rw [PreTrigger.apply_to_var_or_const_of_mem_existential_vars _ _ _ _ v_mem]
    rw [PreTrigger.apply_to_var_or_const_of_mem_existential_vars _ _ _ _ (by simp only [rule_cast_withFreshConstants, Rule.existential_vars_head_disjunct_cast_withFreshConstants lt]; exact v_mem)]
    rw [functional_term_for_var_cast_withFreshConstants]
  | inr v_mem =>
    rw [PreTrigger.apply_to_var_or_const_of_not_mem_existential_vars _ _ _ _ v_mem]
    rw [PreTrigger.apply_to_var_or_const_of_not_mem_existential_vars _ _ _ _ (by simp only [rule_cast_withFreshConstants, Rule.existential_vars_head_disjunct_cast_withFreshConstants lt]; exact v_mem)]
    simp [cast_withFreshConstants, GroundSubstitution.cast_withFreshConstants]

/-- The mapped_head of a casted trigger results from casting all facts. -/
theorem PreTrigger.mapped_head_cast_withFreshConstants {trg : PreTrigger sig} :
    (trg.cast_withFreshConstants (Fresh := Fresh)).mapped_head = trg.mapped_head.map GroundTerm.cast_withFreshConstants.apply_generalized_atom_list := by
  apply List.ext_getElem
  . simp
  intro i lt lt2
  simp only [List.getElem_map]
  rw [← PreTrigger.apply_subs_for_mapped_head_eq _ _ (by grind)]
  rw [subs_for_mapped_head_cast_withFreshConstants _ (by grind)]
  suffices ((trg.cast_withFreshConstants (Fresh := Fresh)).rule.head[i]'(by grind)) = VarOrConst.cast_withFreshConstants.apply_generalized_atom_list (trg.rule.head[i]'(by grind)) by
    rw [this, ← PreTrigger.apply_subs_for_mapped_head_eq _ _ (by grind)]
    simp only [GroundSubstitution.apply_function_free_conj]
    rw [← TermMapping.apply_generalized_atom_list_compose', ← TermMapping.apply_generalized_atom_list_compose']
    rw [GroundSubstitution.cast_withFreshConstants_swap_apply_var_or_const]
  simp only [rule_cast_withFreshConstants, Rule.cast_withFreshConstants, List.getElem_map]; rfl

/-- The fresh terms of a casted trigger results from casting all fresh terms in the original trigger. -/
theorem PreTrigger.fresh_terms_for_head_disjunct_cast_withFreshConstants {trg : PreTrigger sig} :
    ∀ i (lt : i < trg.rule.head.length),
    (trg.cast_withFreshConstants (Fresh := Fresh)).fresh_terms_for_head_disjunct i (by simp [lt]) =
    (trg.fresh_terms_for_head_disjunct i lt).map GroundTerm.cast_withFreshConstants := by
  intro i lt
  simp only [fresh_terms_for_head_disjunct, List.map_attach_eq_pmap, List.map_pmap]
  simp only [rule_cast_withFreshConstants, Rule.existential_vars_head_disjunct_cast_withFreshConstants lt]
  apply List.pmap_congr_left
  intro _ _ _ _
  rw [functional_term_for_var_cast_withFreshConstants]

/-- Two cast triggers are equiv iff they are equiv before the cast. -/
@[simp, grind =]
theorem PreTrigger.equiv_cast_withFreshConstants {trg trg2 : PreTrigger sig} :
    (trg.cast_withFreshConstants (Fresh := Fresh)).equiv trg2.cast_withFreshConstants ↔ trg.equiv trg2 := by
  simp only [PreTrigger.equiv_iff_rule_eq_and_mapped_frontier_eq, PreTrigger.mapped_frontier_cast_withFreshConstants, PreTrigger.rule_cast_withFreshConstants]
  suffices trg.rule.cast_withFreshConstants (Fresh := Fresh) = trg2.rule.cast_withFreshConstants ↔ trg.rule = trg2.rule by
    rw [List.map_inj_right, this]
    apply GroundTerm.cast_withFreshConstants_inj
  constructor; exact Rule.cast_withFreshConstants_inj; intro h; rw [h]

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

/-- Taking the output_for_headChoice of a cast trigger is the same as taking the output first and then casting. -/
@[simp, grind =]
theorem RTrigger.output_for_headChoice_cast_withFreshConstants_of_consistent_for_same_rule
    [Inhabited sig.C] {rules : RuleSet sig} {trg : RTrigger rules} {hc : HeadChoice rules}
    (hc_consistent : hc.consistent_for_same_rule) :
    (trg.cast_withFreshConstants (Fresh := Fresh)).output_for_headChoice hc.cast_withFreshConstants_rule_only =
    GroundTerm.cast_withFreshConstants.apply_generalized_atom_list (trg.output_for_headChoice hc) := by
  simp only [output_for_headChoice, cast_withFreshConstants, PreTrigger.mapped_head_cast_withFreshConstants, List.getElem_map]
  apply congrArg
  apply List.getElem_eq_getElem_of_idx_eq
  simp only [← HeadChoice.forRule_eq_of_consistent_for_same_rule hc_consistent]
  exact hc.cast_withFreshConstants_rule_only_eq (Fresh := Fresh) _ trg.property

section ObsolescenceCondition

class ObsolescenceCondition.StableAcrossSignatureCast (Fresh : Type u) [DecidableEq Fresh] (obs : ObsolescenceCondition sig) where
  cast_withFreshConstants : ObsolescenceCondition (sig.withFreshConstants Fresh)
  stable : ∀ trg fs, obs.cond trg fs ↔
    cast_withFreshConstants.cond trg.cast_withFreshConstants (GroundTerm.cast_withFreshConstants.apply_generalized_atom_set fs)

@[expose]
def ObsolescenceCondition.cast_withFreshConstants (obs : ObsolescenceCondition sig) {Fresh : Type u} [DecidableEq Fresh] [StableAcrossSignatureCast Fresh obs] :
    ObsolescenceCondition (sig.withFreshConstants Fresh) :=
  StableAcrossSignatureCast.cast_withFreshConstants obs

instance : ObsolescenceCondition.StableAcrossSignatureCast Fresh (SkolemObsolescence sig) where
  cast_withFreshConstants := SkolemObsolescence (sig.withFreshConstants Fresh)
  stable := by
    intro trg fs; simp only [SkolemObsolescence]
    simp only [PreTrigger.mapped_head_cast_withFreshConstants, List.getElem_map, ← TermMapping.apply_generalized_atom_set_toSet]
    constructor
    . intro ⟨i, lt, sub⟩; exists i, (by simp [lt]); apply TermMapping.apply_generalized_atom_set_subset_of_subset; exact sub
    . intro ⟨i, lt, sub⟩; exists i
      simp only [PreTrigger.rule_cast_withFreshConstants, Rule.length_head_cast_withFreshConstants] at lt; exists lt
      rw [GroundTerm.cast_withFreshConstants.apply_generalized_atom_set_subset_iff_subset_of_inj] at sub; exact sub
      exact GroundTerm.cast_withFreshConstants_inj

instance [Inhabited sig.C] : ObsolescenceCondition.StableAcrossSignatureCast Fresh (RestrictedObsolescence sig) where
  cast_withFreshConstants := RestrictedObsolescence (sig.withFreshConstants Fresh)
  stable := by
    intro trg fs; simp only [RestrictedObsolescence, PreTrigger.satisfied, PreTrigger.satisfied_for_disj]
    simp only [PreTrigger.cast_withFreshConstants, Rule.frontier_cast_withFreshConstants, GroundSubstitution.cast_withFreshConstants]
    simp only [GroundSubstitution.apply_function_free_conj, Rule.cast_withFreshConstants, List.getElem_map, FunctionFreeConjunction.cast_withFreshConstants, ← TermMapping.apply_generalized_atom_set_toSet, ← TermMapping.apply_generalized_atom_set_compose']
    constructor
    . intro ⟨i, lt, s, frontier_eq, sub⟩
      exists i, (by simp [lt]), s.cast_withFreshConstants; constructor
      . intro v v_mem; simp [frontier_eq v v_mem, GroundSubstitution.cast_withFreshConstants]
      . rw [GroundSubstitution.cast_withFreshConstants_swap_apply_var_or_const]
        rw [TermMapping.apply_generalized_atom_set_compose']
        apply TermMapping.apply_generalized_atom_set_subset_of_subset; exact sub
    . intro ⟨i, lt, s, frontier_eq, sub⟩
      exists i
      simp only [List.length_map] at lt; exists lt
      suffices ∃ (s' : GroundSubstitution sig), ∀ v ∈ (trg.rule.frontier ++ trg.rule.head[i].vars), s v = s'.cast_withFreshConstants v by
        rcases this with ⟨s', s_eq⟩; exists s'; constructor
        . intro v v_mem; exact GroundTerm.cast_withFreshConstants_inj ((s_eq v (List.mem_append_left _ v_mem)) ▸ frontier_eq v v_mem)
        . suffices TermMapping.apply_generalized_atom_set (s.apply_var_or_const ∘ VarOrConst.cast_withFreshConstants) (List.toSet trg.rule.head[i]) =
            TermMapping.apply_generalized_atom_set (s'.cast_withFreshConstants.apply_var_or_const ∘ VarOrConst.cast_withFreshConstants) (List.toSet trg.rule.head[i]) by
            rw [this, GroundSubstitution.cast_withFreshConstants_swap_apply_var_or_const, TermMapping.apply_generalized_atom_set_compose'] at sub
            rw [GroundTerm.cast_withFreshConstants.apply_generalized_atom_set_subset_iff_subset_of_inj] at sub; exact sub
            exact GroundTerm.cast_withFreshConstants_inj
          apply Set.ext; intro f
          simp only [TermMapping.mem_apply_generalized_atom_set]
          suffices ∀ a ∈ trg.rule.head[i].toSet, TermMapping.apply_generalized_atom (s.apply_var_or_const ∘ VarOrConst.cast_withFreshConstants) a = TermMapping.apply_generalized_atom (s'.cast_withFreshConstants.apply_var_or_const ∘ VarOrConst.cast_withFreshConstants) a by
            constructor
            . intro ⟨a, a_mem, f_eq⟩; exists a; constructor; exact a_mem; rw [f_eq, this a a_mem]
            . intro ⟨a, a_mem, f_eq⟩; exists a; constructor; exact a_mem; rw [f_eq, this a a_mem]
          intro a a_mem; apply TermMapping.apply_generalized_atom_congr_left
          intro voc voc_mem; simp only [Function.comp_apply]
          cases voc with
          | const _ => simp [GroundSubstitution.apply_var_or_const, VarOrConst.cast_withFreshConstants]
          | var v =>
            have v_mem : v ∈ trg.rule.head[i].vars := by
              rw [FunctionFreeConjunction.mem_vars]; exists a; rw [List.mem_toSet] at a_mem; constructor; exact a_mem; exact voc_mem
            specialize s_eq v (List.mem_append_right _ v_mem)
            simp [GroundSubstitution.cast_withFreshConstants, GroundSubstitution.apply_var_or_const, VarOrConst.cast_withFreshConstants, s_eq]
      have choose_helper : ∀ v ∈ trg.rule.head[i].vars, ∃ t ∈ fs.terms, s v = t.cast_withFreshConstants := by
        intro v v_mem
        rw [FunctionFreeConjunction.mem_vars] at v_mem; rcases v_mem with ⟨a, a_mem, v_mem⟩
        specialize sub (TermMapping.apply_generalized_atom (s.apply_var_or_const ∘ VarOrConst.cast_withFreshConstants) a) (TermMapping.apply_generalized_atom_mem_apply_generalized_atom_set _ _ _ (List.mem_toSet.mpr a_mem))
        rw [TermMapping.mem_apply_generalized_atom_set] at sub
        rcases sub with ⟨f, f_mem, sub⟩
        rw [GeneralizedAtom.mk.injEq] at sub; simp only [TermMapping.apply_generalized_atom] at sub
        have ts_eq := sub.right; rw [List.ext_getElem_iff] at ts_eq
        have ts_eq_r := ts_eq.right
        rcases List.getElem_of_mem v_mem with ⟨i, lt, v_mem⟩
        specialize ts_eq_r i (by simp [lt]) (by rw [← ts_eq.left]; simp [lt])
        simp only [List.getElem_map] at ts_eq_r
        rw [v_mem] at ts_eq_r
        simp only [Function.comp_apply, VarOrConst.cast_withFreshConstants, GroundSubstitution.apply_var_or_const] at ts_eq_r
        exists f.terms[i]'(by simp only [List.length_map] at ts_eq; rw [← ts_eq.left]; exact lt)
        constructor
        . exists f; constructor; exact f_mem; simp
        . exact ts_eq_r
      let subs : GroundSubstitution sig := fun v =>
        if v ∈ trg.rule.frontier
        then trg.subs v
        else if v_mem : v ∈ trg.rule.head[i].vars
        then
          Classical.choose (choose_helper _ v_mem)
        else default
      exists subs
      intro v; rw [List.mem_append]; intro v_mem; simp only [GroundSubstitution.cast_withFreshConstants]
      cases Decidable.em (v ∈ trg.rule.frontier) with
      | inl v_front => simp only [subs, v_front]; exact frontier_eq _ v_front
      | inr v_front =>
        have v_mem : v ∈ trg.rule.head[i].vars := by cases v_mem; contradiction; assumption
        simp only [subs, v_front, v_mem]
        simpa using (Classical.choose_spec (choose_helper _ v_mem)).right

end ObsolescenceCondition

