import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.Tactic.Module
import Uniruledness.AbelianCover.CliffordSquarefreeSpan

/-!
# The scalar kernel of the Clifford Spin action
-/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Module

noncomputable section

variable {I M : Type*} [DecidableEq I] [AddCommGroup M] [Module ℝ M]
  (Q : QuadraticForm ℝ M) (e : Basis I ℝ M)

private def cliffordAxisReflection (i : I) : CliffordAlgebra Q →ₗ[ℝ] CliffordAlgebra Q :=
  (LinearMap.mulRight ℝ (star (ι Q (e i)))).comp
    ((LinearMap.mulLeft ℝ (ι Q (e i))).comp involute.toLinearMap)

private theorem cliffordAxisReflection_mul (i : I) (hi : Q (e i) = -1)
    (x y : CliffordAlgebra Q) :
    cliffordAxisReflection Q e i (x * y) =
      cliffordAxisReflection Q e i x * cliffordAxisReflection Q e i y := by
  let a := ι Q (e i)
  have hInv : star a * a = 1 := by
    simp [a, star_ι, neg_mul, ι_sq_scalar, hi]
  change a * involute (x * y) * star a =
    (a * involute x * star a) * (a * involute y * star a)
  rw [map_mul]
  symm
  calc
    _ = a * involute x * (star a * a) * involute y * star a := by simp only [mul_assoc]
    _ = a * (involute x * involute y) * star a := by simp only [hInv, mul_one, mul_assoc]

private theorem cliffordAxisReflection_ι
    (hu : ∀ i, Q (e i) = -1) (ho : Pairwise fun i j => Q.IsOrtho (e i) (e j))
    (i j : I) :
    cliffordAxisReflection Q e i (ι Q (e j)) = if i = j then -ι Q (e j) else ι Q (e j) := by
  change ι Q (e i) * involute (ι Q (e j)) * star (ι Q (e i)) = _
  simp only [involute_ι, star_ι, mul_neg, neg_mul, neg_neg]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, ι_sq_scalar, hu, map_neg, map_one, neg_one_mul]
  · rw [if_neg hij, ι_mul_ι_comm_of_isOrtho (ho hij), neg_mul, mul_assoc, ι_sq_scalar, hu,
      map_neg, map_one, mul_neg, mul_one, neg_neg]

private theorem cliffordAxisReflection_word
    (hu : ∀ i, Q (e i) = -1) (ho : Pairwise fun i j => Q.IsOrtho (e i) (e j))
    (i : I) (l : List I) (hl : l.Nodup) :
    cliffordAxisReflection Q e i (cliffordBasisWord Q e l) =
      if i ∈ l then -cliffordBasisWord Q e l else cliffordBasisWord Q e l := by
  induction l with
  | nil =>
    change ι Q (e i) * involute (1 : CliffordAlgebra Q) * star (ι Q (e i)) =
      if i ∈ ([] : List I) then -1 else 1
    simp [star_ι, mul_neg, ι_sq_scalar, hu]
  | cons j l ih =>
    obtain ⟨hNot, hNodup⟩ := List.nodup_cons.mp hl
    rw [cliffordBasisWord_cons, cliffordAxisReflection_mul Q e i (hu i),
      cliffordAxisReflection_ι Q e hu ho, ih hNodup]
    by_cases hij : i = j
    · subst j
      simp [hNot]
    · by_cases hi : i ∈ l <;> simp [hij, hi]

private def cliffordAxisProjector (i : I) : CliffordAlgebra Q →ₗ[ℝ] CliffordAlgebra Q :=
  (1 / 2 : ℝ) • (LinearMap.id + cliffordAxisReflection Q e i)

private theorem cliffordAxisProjector_word
    (hu : ∀ i, Q (e i) = -1) (ho : Pairwise fun i j => Q.IsOrtho (e i) (e j))
    (i : I) (l : List I) (hl : l.Nodup) :
    cliffordAxisProjector Q e i (cliffordBasisWord Q e l) =
      if i ∈ l then 0 else cliffordBasisWord Q e l := by
  change (1 / 2 : ℝ) • (cliffordBasisWord Q e l +
    cliffordAxisReflection Q e i (cliffordBasisWord Q e l)) = _
  rw [cliffordAxisReflection_word Q e hu ho i l hl]
  by_cases hi : i ∈ l
  · simp [hi]
  · simp only [if_neg hi]
    module

private def cliffordAxisProjectors (is : List I) : CliffordAlgebra Q →ₗ[ℝ] CliffordAlgebra Q :=
  is.foldr (fun i f => (cliffordAxisProjector Q e i).comp f) LinearMap.id

private theorem cliffordAxisProjectors_word
    (hu : ∀ i, Q (e i) = -1) (ho : Pairwise fun i j => Q.IsOrtho (e i) (e j))
    (is l : List I) (hl : l.Nodup) :
    cliffordAxisProjectors Q e is (cliffordBasisWord Q e l) =
      if ∃ i ∈ is, i ∈ l then 0 else cliffordBasisWord Q e l := by
  induction is with
  | nil => simp [cliffordAxisProjectors]
  | cons i is ih =>
    change cliffordAxisProjector Q e i (cliffordAxisProjectors Q e is (cliffordBasisWord Q e l)) = _
    rw [ih]
    have hHit : (∃ j ∈ i :: is, j ∈ l) ↔ i ∈ l ∨ ∃ j ∈ is, j ∈ l := by
      simp only [List.mem_cons]
      aesop
    by_cases hs : ∃ j ∈ is, j ∈ l
    · rw [if_pos hs, if_pos (hHit.mpr (Or.inr hs)), map_zero]
    · rw [if_neg hs, cliffordAxisProjector_word Q e hu ho i l hl]
      by_cases hi : i ∈ l
      · rw [if_pos hi, if_pos (hHit.mpr (Or.inl hi))]
      · have hMiss : ¬ ∃ j ∈ i :: is, j ∈ l := fun h => (hHit.mp h).elim hi hs
        rw [if_neg hi, if_neg hMiss]

/-- An even Clifford element commuting with all basis vectors is a scalar.
Averaging the coordinate reflections kills every nonempty squarefree word. -/
theorem cliffordScalar_of_even_commutes_basis [Fintype I]
    (hu : ∀ i, Q (e i) = -1) (ho : Pairwise fun i j => Q.IsOrtho (e i) (e j))
    (x : CliffordAlgebra Q) (hxEven : x ∈ even Q)
    (hxComm : ∀ i, Commute x (ι Q (e i))) :
    ∃ c : ℝ, x = algebraMap ℝ (CliffordAlgebra Q) c := by
  classical
  let is := (Finset.univ : Finset I).toList
  let E := cliffordAxisProjectors Q e is
  let A := ℝ ∙ (1 : CliffordAlgebra Q)
  have hFixOne (i : I) : cliffordAxisProjector Q e i x = x := by
    have hInv : ι Q (e i) * star (ι Q (e i)) = 1 := by
      simp [star_ι, mul_neg, ι_sq_scalar, hu]
    have hEven : x ∈ evenOdd Q 0 := hxEven
    have hT : cliffordAxisReflection Q e i x = x := by
      change ι Q (e i) * involute x * star (ι Q (e i)) = x
      rw [involute_eq_of_mem_even hEven, ← (hxComm i).eq, mul_assoc, hInv, mul_one]
    change (1 / 2 : ℝ) • (x + cliffordAxisReflection Q e i x) = x
    rw [hT]
    module
  have hFix (js : List I) : cliffordAxisProjectors Q e js x = x := by
    induction js with
    | nil => rfl
    | cons i js ih =>
      change cliffordAxisProjector Q e i (cliffordAxisProjectors Q e js x) = x
      rw [ih, hFixOne]
  have hImage : (⊤ : Submodule ℝ (CliffordAlgebra Q)) ≤ A.comap E := by
    rw [← cliffordSquarefreeWords_span_eq_top Q e hu ho]
    apply Submodule.span_le.mpr
    rintro _ ⟨l, hl, rfl⟩
    change cliffordAxisProjectors Q e is (cliffordBasisWord Q e l) ∈ A
    rw [cliffordAxisProjectors_word Q e hu ho is l hl]
    cases l with
    | nil =>
      have hMiss : ¬ ∃ i ∈ is, i ∈ ([] : List I) := by simp
      rw [if_neg hMiss, cliffordBasisWord_nil]
      exact Submodule.subset_span (by simp)
    | cons i l =>
      have hHit : ∃ j ∈ is, j ∈ i :: l := ⟨i, by simp [is], by simp⟩
      rw [if_pos hHit]
      exact A.zero_mem
  have hMem : E x ∈ A := hImage (Submodule.mem_top : x ∈ ⊤)
  have hx : x ∈ ℝ ∙ (1 : CliffordAlgebra Q) := by simpa only [E, hFix is] using hMem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
  exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c).symm⟩

/-- A Spin element acting trivially on the orthonormal basis is one of
the two scalar elements above the identity. -/
theorem cliffordSpin_eq_one_or_neg_one_of_commutes_basis [Fintype I]
    (hu : ∀ i, Q (e i) = -1) (ho : Pairwise fun i j => Q.IsOrtho (e i) (e j))
    (x : CliffordAlgebra Q) (hx : x ∈ spinGroup Q)
    (hxComm : ∀ i, Commute x (ι Q (e i))) : x = 1 ∨ x = -1 := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  obtain ⟨c, rfl⟩ := cliffordScalar_of_even_commutes_basis Q e hu ho x (spinGroup.mem_even hx) hxComm
  have hUnit := spinGroup.star_mul_self_of_mem hx
  have hSq : c * c = 1 := by
    apply FaithfulSMul.algebraMap_injective ℝ (CliffordAlgebra Q)
    rw [map_mul, map_one]
    simpa using hUnit
  have hSign : c = 1 ∨ c = -1 := by
    have hZero : (c - 1) * (c + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hZero with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  simpa using hSign.imp (congrArg (algebraMap ℝ (CliffordAlgebra Q)))
    (congrArg (algebraMap ℝ (CliffordAlgebra Q)))

end

end Uniruledness.AbelianCover
