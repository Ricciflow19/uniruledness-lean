import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# The kernel after imposing the cubic meridian relations
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable {A : Type*} [AddCommGroup A]

/-- For generators with independent cubic labels, every element of
the kernel lies in any subgroup containing their triple multiples. -/
theorem cubicMeridianKernel_le_of_generate (m : Fin 3 → A) (φ : A →+ (Fin 3 → ZMod 3))
    (hGen : AddSubgroup.closure (Set.range m) = ⊤)
    (hLabel : ∀ j, φ (m j) = Pi.single j 1) (H : AddSubgroup A)
    (hTriple : ∀ j, (3 : ℤ) • m j ∈ H) : φ.ker ≤ H := by
  let F : (Fin 3 → ℤ) →+ A :=
    { toFun := fun z => ∑ j, z j • m j
      map_zero' := by simp
      map_add' := by
        intro z w
        simp [add_zsmul, Finset.sum_add_distrib] }
  have hLift (j : Fin 3) : F (Pi.single j 1) = m j := by
    change (∑ i, (Pi.single j 1 : Fin 3 → ℤ) i • m i) = m j
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_apply, hi]
    · simp
  have hLe : AddSubgroup.closure (Set.range m) ≤ F.range :=
    (AddSubgroup.closure_le _).mpr (by rintro _ ⟨j, rfl⟩; exact ⟨Pi.single j 1, hLift j⟩)
  rw [hGen] at hLe
  intro g hg
  obtain ⟨z, rfl⟩ := hLe (show g ∈ (⊤ : AddSubgroup A) from trivial)
  have hEval (j : Fin 3) : φ (F z) j = (z j : ZMod 3) := by
    change φ (∑ i, z i • m i) j = _
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · simp [hLabel, zsmul_eq_mul]
    · intro i _ hi
      simp [hLabel, Pi.single_apply, hi]
    · simp
  change φ (F z) = 0 at hg
  change (∑ j, z j • m j) ∈ H
  apply H.sum_mem
  intro j _
  have hZero : (z j : ZMod 3) = 0 := (hEval j).symm.trans (congrFun hg j)
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z j) 3).mp hZero
  change z j = (3 : ℤ) * k at hk
  have h : (z j) • m j = k • ((3 : ℤ) • m j) := by
    rw [hk, mul_comm, mul_zsmul]
  rw [h]
  exact H.zsmul_mem (hTriple j) k

/-- The diagonal relation on four meridians leaves three generators.
Together with the cubic relations it kills the kernel of the monodromy labels. -/
theorem cubicMeridianKernel_le_of_diagonal_relation
    (m : Fin 4 → A) (φ : A →+ (Fin 3 → ZMod 3))
    (hGen : AddSubgroup.closure (Set.range m) = ⊤) (hDiagonal : ∑ j, m j = 0)
    (hLabel : ∀ j : Fin 3, φ (m j.castSucc) = Pi.single j 1) (H : AddSubgroup A)
    (hTriple : ∀ j, (3 : ℤ) • m j ∈ H) : φ.ker ≤ H := by
  let m' (j : Fin 3) := m j.castSucc
  let S := AddSubgroup.closure (Set.range m')
  have hThree (j : Fin 3) : m' j ∈ S := AddSubgroup.subset_closure ⟨j, rfl⟩
  have hFourth : m 3 = -(m' 0 + m' 1 + m' 2) := by
    have hs : m' 0 + m' 1 + m' 2 + m 3 = 0 := by
      simpa [m', Fin.sum_univ_succ, add_assoc] using hDiagonal
    calc
      m 3 = (m' 0 + m' 1 + m' 2 + m 3) - (m' 0 + m' 1 + m' 2) := by abel
      _ = -(m' 0 + m' 1 + m' 2) := by rw [hs, zero_sub]
  have hS : AddSubgroup.closure (Set.range m) ≤ S := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact hThree 0
    · exact hThree 1
    · exact hThree 2
    · change m 3 ∈ S
      rw [hFourth]
      exact S.neg_mem (S.add_mem (S.add_mem (hThree 0) (hThree 1)) (hThree 2))
  rw [hGen] at hS
  exact cubicMeridianKernel_le_of_generate m' φ (top_le_iff.mp hS) hLabel H
    (fun j => hTriple j.castSucc)

/-- Any quotient of the monodromy kernel that kills the triple
meridians is trivial under the generation and diagonal relations. -/
theorem cubicMeridianKernel_quotient_subsingleton
    {Q : Type*} [AddGroup Q] (m : Fin 4 → A) (φ : A →+ (Fin 3 → ZMod 3))
    (hGen : AddSubgroup.closure (Set.range m) = ⊤) (hDiagonal : ∑ j, m j = 0)
    (hLabel : ∀ j : Fin 3, φ (m j.castSucc) = Pi.single j 1)
    (g : φ.ker →+ Q) (hg : Function.Surjective g)
    (hTriple : ∀ j, ∃ u : φ.ker, u.val = (3 : ℤ) • m j ∧ g u = 0) : Subsingleton Q := by
  let H := g.ker.map φ.ker.subtype
  have hIn (j : Fin 4) : (3 : ℤ) • m j ∈ H := by
    obtain ⟨u, hu, hG⟩ := hTriple j
    exact ⟨u, hG, hu⟩
  have hKer : φ.ker ≤ H := cubicMeridianKernel_le_of_diagonal_relation m φ hGen hDiagonal hLabel H hIn
  have hZero (u : φ.ker) : g u = 0 := by
    obtain ⟨v, hv, hEq⟩ := hKer u.property
    have h : v = u := Subtype.ext hEq
    change g v = 0 at hv
    rwa [h] at hv
  refine ⟨fun a b => ?_⟩
  obtain ⟨u, rfl⟩ := hg a
  obtain ⟨v, rfl⟩ := hg b
  rw [hZero u, hZero v]

end

end Uniruledness.AbelianCover
