import Uniruledness.AbelianCover.RealProjectiveLinearAction
import Uniruledness.AbelianCover.RealProjectiveNormalizedJacobian
import Mathlib.GroupTheory.Perm.Sign

/-!
# Uniform three-dimensional real projective affine charts

A pivot is moved to the first homogeneous coordinate by an even
permutation, so all affine charts use compatible oriented coordinates.
-/

namespace Uniruledness.AbelianCover

open Set Function Topology Uniruledness.AppendixA
open scoped ContDiff Topology LinearAlgebra.Projectivization

noncomputable section

private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 4 → ℝ
private abbrev P := ↥(realProjectivePoints (Fin 4))
private abbrev C (i : Fin 4) := {j : Fin 4 // j ≠ i} → ℝ

/-- An even permutation sending the first coordinate to the selected pivot. -/
def realProjectivePivotPermutation (i : Fin 4) : Equiv.Perm (Fin 4) :=
  if i = 0 then 1 else Equiv.swap 0 i * Equiv.swap 1 2

@[simp] theorem realProjectivePivotPermutation_zero (i : Fin 4) :
    realProjectivePivotPermutation i 0 = i := by
  by_cases hi : i = 0
  · subst i
    simp [realProjectivePivotPermutation]
  · simp [realProjectivePivotPermutation, hi, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1)
      (by decide : (0 : Fin 4) ≠ 2)]

@[simp] theorem realProjectivePivotPermutation_sign (i : Fin 4) :
    Equiv.Perm.sign (realProjectivePivotPermutation i) = 1 := by
  by_cases hi : i = 0
  · simp [realProjectivePivotPermutation, hi]
  · rw [realProjectivePivotPermutation, if_neg hi, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap (Ne.symm hi), Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)]
    simp

/-- The remaining coordinates, in the order specified by the even
permutation, are a fixed copy of the three ordinary coordinates. -/
def realProjectivePivotOtherEquiv (i : Fin 4) : Fin 3 ≃ {j : Fin 4 // j ≠ i} := by
  let σ := realProjectivePivotPermutation i
  let f (j : Fin 3) : {k : Fin 4 // k ≠ i} :=
    ⟨σ j.succ, fun h => Fin.succ_ne_zero j (σ.injective (h.trans (realProjectivePivotPermutation_zero i).symm))⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro j k h
    exact Fin.succ_injective _ (σ.injective (congrArg Subtype.val h))
  · intro k
    have hNZ : σ.symm k.val ≠ 0 := by
      intro h
      apply k.property
      exact (σ.apply_symm_apply k.val).symm.trans ((congrArg σ h).trans (realProjectivePivotPermutation_zero i))
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hNZ
    have hJ : j.succ = σ.symm k.val := by simpa using hj
    refine ⟨j, Subtype.ext ?_⟩
    change σ j.succ = k.val
    rw [hJ, σ.apply_symm_apply]

/-- Linear identification of the affine ratio model with the fixed
three-dimensional real coordinate space. -/
def realProjectivePivotCoordinates (i : Fin 4) : C i ≃L[ℝ] U :=
  (LinearEquiv.funCongrLeft ℝ ℝ (realProjectivePivotOtherEquiv i)).toContinuousLinearEquiv

/-- The normalized projective chart in the fixed ordinary model. -/
def realProjectiveThreeChart (i : Fin 4) : OpenPartialHomeomorph P U :=
  (realProjectiveCoordinateChart i).trans (realProjectivePivotCoordinates i).toHomeomorph.toOpenPartialHomeomorph

@[simp] theorem realProjectiveThreeChart_source (i : Fin 4) :
    (realProjectiveThreeChart i).source = (realProjectiveCoordinateChart i).source := by
  simp [realProjectiveThreeChart]

@[simp] theorem realProjectiveThreeChart_target (i : Fin 4) :
    (realProjectiveThreeChart i).target = univ := by
  simp [realProjectiveThreeChart]

theorem realProjectiveThreeChart_cover (p : P) : ∃ i, p ∈ (realProjectiveThreeChart i).source := by
  obtain ⟨i, hi⟩ := realProjectiveCoordinateChart_cover p
  exact ⟨i, by simpa using hi⟩

/-- The normalized homogeneous vector associated with the fixed projective
affine coordinates. -/
def realProjectiveThreeLift (i : Fin 4) (z : U) : V :=
  realProjectiveChartVector i ((realProjectivePivotCoordinates i).symm z)

theorem realProjectiveThreeLift_ne_zero (i : Fin 4) (z : U) : realProjectiveThreeLift i z ≠ 0 :=
  realProjectiveChartVector_ne_zero i _

theorem realProjectiveThreeLift_contDiff (i : Fin 4) : ContDiff ℝ ∞ (realProjectiveThreeLift i) :=
  (realProjectiveChartVector_contDiff_joint i).comp (realProjectivePivotCoordinates i).symm.contDiff

@[simp] theorem realProjectiveThreeChart_symm (i : Fin 4) (z : U) :
    (realProjectiveThreeChart i).symm z =
      realProjectivePoint (realProjectiveThreeLift i z) (realProjectiveThreeLift_ne_zero i z) := rfl

/-- The real projective action in the fixed affine chart models. -/
def realProjectiveThreeActionCoordinates (i j : Fin 4) (L : V →L[ℝ] V) (z : U) : U :=
  realProjectivePivotCoordinates j
    (realProjectiveLinearActionCoordinates i j L ((realProjectivePivotCoordinates i).symm z))

theorem realProjectiveThreeActionCoordinates_contDiffAt (i j : Fin 4) (L : V →L[ℝ] V) (z : U)
    (hj : L (realProjectiveThreeLift i z) j ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : (V →L[ℝ] V) × U => realProjectiveThreeActionCoordinates i j p.1 p.2) (L, z) := by
  let G (p : (V →L[ℝ] V) × U) := (p.1, (realProjectivePivotCoordinates i).symm p.2)
  have hG : ContDiff ℝ ∞ G := contDiff_fst.prodMk ((realProjectivePivotCoordinates i).symm.contDiff.comp contDiff_snd)
  let F (p : (V →L[ℝ] V) × C i) := realProjectiveLinearActionCoordinates i j p.1 p.2
  have hF : ContDiffAt ℝ ∞ F (G (L, z)) := realProjectiveLinearActionCoordinates_contDiffAt i j L _ hj
  have hFG : ContDiffAt ℝ ∞ (F ∘ G) (L, z) := hF.comp (L, z) hG.contDiffAt
  exact (realProjectivePivotCoordinates j).contDiff.comp_contDiffAt (L, z) hFG

theorem realProjectiveThreeAction_mem_chart_iff (i j : Fin 4) (L : V →L[ℝ] V)
    (hL : Injective L) (z : U) :
    realProjectiveLinearAction L hL ((realProjectiveThreeChart i).symm z) ∈
      (realProjectiveThreeChart j).source ↔ L (realProjectiveThreeLift i z) j ≠ 0 := by
  rw [realProjectiveThreeChart_source, realProjectiveThreeChart_symm, realProjectiveLinearAction_rep,
    realProjectivePoint_mem_coordinateChart_iff]

theorem realProjectiveThreeAction_chart_apply (i j : Fin 4) (L : V →L[ℝ] V)
    (hL : Injective L) (z : U) (hj : L (realProjectiveThreeLift i z) j ≠ 0) :
    realProjectiveThreeChart j (realProjectiveLinearAction L hL ((realProjectiveThreeChart i).symm z)) =
      realProjectiveThreeActionCoordinates i j L z := by
  change realProjectivePivotCoordinates j (realProjectiveCoordinateChart j
    (realProjectiveLinearAction L hL (realProjectiveCoordinateMap i ((realProjectivePivotCoordinates i).symm z)))) = _
  rw [realProjectiveLinearAction_chart_apply i j L hL _ hj]
  rfl

end

end Uniruledness.AbelianCover
