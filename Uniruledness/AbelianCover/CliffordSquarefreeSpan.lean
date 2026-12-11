import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Squarefree words in a real Clifford algebra
-/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Module

noncomputable section

variable {I M : Type*} [AddCommGroup M] [Module ℝ M]
  (Q : QuadraticForm ℝ M) (e : Basis I ℝ M)

/-- A product of Clifford generators indexed by a word in the basis. -/
def cliffordBasisWord (l : List I) : CliffordAlgebra Q :=
  (l.map (fun i => ι Q (e i))).prod

@[simp] theorem cliffordBasisWord_nil : cliffordBasisWord Q e [] = 1 := rfl

@[simp] theorem cliffordBasisWord_cons (i : I) (l : List I) :
    cliffordBasisWord Q e (i :: l) = ι Q (e i) * cliffordBasisWord Q e l := rfl

variable [DecidableEq I]

private theorem cliffordBasisWord_prepend
    (hu : ∀ i, Q (e i) = -1) (ho : Pairwise fun i j => Q.IsOrtho (e i) (e j))
    (i : I) (l : List I) (hl : l.Nodup) :
    ∃ c : ℝ, ∃ k : List I, k.Nodup ∧ (∀ j ∈ k, j ∈ i :: l) ∧
      ι Q (e i) * cliffordBasisWord Q e l = c • cliffordBasisWord Q e k := by
  induction l with
  | nil =>
    exact ⟨1, [i], by simp, fun _ h => h, by simp⟩
  | cons j l ih =>
    obtain ⟨hNot, hNodup⟩ := List.nodup_cons.mp hl
    by_cases hij : i = j
    · subst j
      refine ⟨-1, l, hNodup, fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h), ?_⟩
      rw [cliffordBasisWord_cons, ← mul_assoc, ι_sq_scalar, hu, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul]
    · obtain ⟨c, k, hk, hSub, hEq⟩ := ih hNodup
      refine ⟨-c, j :: k, List.nodup_cons.mpr ⟨?_, hk⟩, ?_, ?_⟩
      · intro h
        exact (List.mem_cons.mp (hSub j h)).elim (Ne.symm hij) hNot
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp (hSub a ha) with rfl | ha
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)
      · rw [cliffordBasisWord_cons, ← mul_assoc, ι_mul_ι_comm_of_isOrtho (ho hij), neg_mul,
          mul_assoc, hEq, mul_smul_comm, neg_smul, cliffordBasisWord_cons]

/-- Squarefree words span the Clifford algebra of an orthogonal negative
unit basis. This spanning assertion does not require basis independence. -/
theorem cliffordSquarefreeWords_span_eq_top [Fintype I]
    (hu : ∀ i, Q (e i) = -1) (ho : Pairwise fun i j => Q.IsOrtho (e i) (e j)) :
    Submodule.span ℝ {x | ∃ l : List I, l.Nodup ∧ cliffordBasisWord Q e l = x} = ⊤ := by
  let S : Submodule ℝ (CliffordAlgebra Q) :=
    Submodule.span ℝ {x | ∃ l : List I, l.Nodup ∧ cliffordBasisWord Q e l = x}
  have hWord (l : List I) (hl : l.Nodup) : cliffordBasisWord Q e l ∈ S :=
    Submodule.subset_span ⟨l, hl, rfl⟩
  have hOne : (1 : CliffordAlgebra Q) ∈ S := hWord [] List.nodup_nil
  have hStep (i : I) {x : CliffordAlgebra Q} (hx : x ∈ S) : ι Q (e i) * x ∈ S := by
    have hLe : S ≤ S.comap (LinearMap.mulLeft ℝ (ι Q (e i))) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l, hl, rfl⟩
      obtain ⟨a, k, hk, _, he⟩ := cliffordBasisWord_prepend Q e hu ho i l hl
      change ι Q (e i) * cliffordBasisWord Q e l ∈ S
      rw [he]
      exact S.smul_mem a (hWord k hk)
    exact hLe hx
  have hWordMul (l : List I) {x : CliffordAlgebra Q} (hx : x ∈ S) :
      cliffordBasisWord Q e l * x ∈ S := by
    induction l with
    | nil => simpa using hx
    | cons i l ih => rw [cliffordBasisWord_cons, mul_assoc]; exact hStep i ih
  have hMul {x y : CliffordAlgebra Q} (hx : x ∈ S) (hy : y ∈ S) : x * y ∈ S := by
    have hLe : S ≤ S.comap (LinearMap.mulRight ℝ y) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l, _, rfl⟩
      exact hWordMul l hy
    exact hLe hx
  apply top_unique
  intro x hx
  change x ∈ S
  clear hx
  induction x using CliffordAlgebra.induction with
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact S.smul_mem c hOne
  | ι m =>
    rw [← e.sum_repr m, map_sum]
    exact S.sum_mem fun i _ => by
      rw [map_smul]
      exact S.smul_mem _ (by simpa using hWord [i] (by simp))
  | mul x y hx hy => exact hMul hx hy
  | add x y hx hy => exact S.add_mem hx hy

end

end Uniruledness.AbelianCover
