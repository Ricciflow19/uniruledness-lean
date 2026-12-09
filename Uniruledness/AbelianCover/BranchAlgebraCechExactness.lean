import Uniruledness.AbelianCover.BranchCharacterCech

/-!
# Degree-one Čech exactness of the whole local branch algebra
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

variable (K : Type*) [Field K]

private theorem cechRays_subset {J : Finset MaximalChart} {i : MaximalChart} (hi : i ∈ J) :
    cechCommonRays J ⊆ chartFacets i := fun a ha => mem_cechCommonRays.mp ha i hi

/-- The branch coefficients on a Čech intersection, in one of its chart frames. -/
def branchCechSections (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) :
    Fin 4 → ChartRing K (cechCommonRays J) := restrictChartRing K (cechRays_subset hi) ∘ hBranchChartSections K i

abbrev BranchCechZero := ∀ i : MaximalChart, BranchAlgebra (branchCechSections K {i} i (by simp))

abbrev BranchCechOne := ∀ i j : MaximalChart, BranchAlgebra (branchCechSections K {i, j} i (by simp))

abbrev BranchCechTwo := ∀ i j k : MaximalChart, BranchAlgebra (branchCechSections K {i, j, k} i (by simp))

/-- Restrict the coefficient ring while retaining the indicated chart frame. -/
def branchCechRestrict {J T : Finset MaximalChart} (h : J ⊆ T) (i : MaximalChart) (hi : i ∈ J)
    (x : BranchAlgebra (branchCechSections K J i hi)) :
    BranchAlgebra (branchCechSections K T i (h hi)) :=
  branchAlgebraMap (restrictCechFace K h).toRingHom (branchCechSections K J i hi) x

private theorem branchCechRestrict_coordinate {J T : Finset MaximalChart} (h : J ⊆ T)
    (i : MaximalChart) (hi : i ∈ J) (x : BranchAlgebra (branchCechSections K J i hi)) (a : CoverCharacter) :
    branchAlgebraCoordinates (branchCechSections K T i (h hi)) (branchCechRestrict K h i hi x) a =
      restrictCechFace K h (branchAlgebraCoordinates (branchCechSections K J i hi) x a) :=
  branchAlgebraMap_coordinate (restrictCechFace K h).toRingHom _ x a

/-- Change the chart frame on an intersection from `j` to `i`. -/
def branchCechChangeFrame (J : Finset MaximalChart) (i j : MaximalChart) (hi : i ∈ J) (hj : j ∈ J)
    (x : BranchAlgebra (branchCechSections K J j hj)) : BranchAlgebra (branchCechSections K J i hi) :=
  branchFrameEquiv (branchCechSections K J j hj) (cechChangeFrame K (boundaryDivisor 5) J i j hi hj) x

set_option backward.isDefEq.respectTransparency false in
private theorem branchCechChangeFrame_coordinate (J : Finset MaximalChart) (i j : MaximalChart)
    (hi : i ∈ J) (hj : j ∈ J) (x : BranchAlgebra (branchCechSections K J j hj)) (a : CoverCharacter) :
    branchAlgebraCoordinates (branchCechSections K J i hi) (branchCechChangeFrame K J i j hi hj x) a =
      (cechChangeFrame K (branchCharacterDivisor a) J i j hi hj : ChartRing K (cechCommonRays J)) *
        branchAlgebraCoordinates (branchCechSections K J j hj) x a := by
  let s := branchCechSections K J j hj
  let u := cechChangeFrame K (boundaryDivisor 5) J i j hi hj
  change branchAlgebraCoordinates (scaleBranchSections s u) (branchFrameEquiv s u x) a = _
  rw [branchFrameEquiv_coordinate]
  unfold cechChangeFrame
  rw [branchCharacterDivisor_transition]
  change ((u⁻¹ : (ChartRing K (cechCommonRays J))ˣ) : ChartRing K (cechCommonRays J)) ^
    characterDegree a * branchAlgebraCoordinates s x a = ↑(u⁻¹ ^ characterDegree a) * _
  simp only [Units.val_pow_eq_pow_val]

def branchCechDifferentialZero (a : BranchCechZero K) : BranchCechOne K := fun i j =>
  branchCechChangeFrame K {i, j} i j (by simp) (by simp)
    (branchCechRestrict K (show ({j} : Finset MaximalChart) ⊆ {i, j} by simp) j (by simp) (a j)) -
  branchCechRestrict K (show ({i} : Finset MaximalChart) ⊆ {i, j} by simp) i (by simp) (a i)

def branchCechDifferentialOne (b : BranchCechOne K) : BranchCechTwo K := fun i j k =>
  branchCechChangeFrame K {i, j, k} i j (by simp) (by simp)
    (branchCechRestrict K (show ({j, k} : Finset MaximalChart) ⊆ {i, j, k} by simp) j (by simp) (b j k)) -
  branchCechRestrict K (show ({i, k} : Finset MaximalChart) ⊆ {i, j, k} by simp) i (by simp) (b i k) +
  branchCechRestrict K (show ({i, j} : Finset MaximalChart) ⊆ {i, j, k} by simp) i (by simp) (b i j)

def branchCechZeroCoordinate (a : BranchCechZero K) (q : CoverCharacter) : ToricCechCochainZero K := fun i =>
  branchAlgebraCoordinates (branchCechSections K {i} i (by simp)) (a i) q

def branchCechOneCoordinate (b : BranchCechOne K) (q : CoverCharacter) : ToricCechCochainOne K := fun i j =>
  branchAlgebraCoordinates (branchCechSections K {i, j} i (by simp)) (b i j) q

def branchCechTwoCoordinate (b : BranchCechTwo K) (q : CoverCharacter) : ToricCechCochainTwo K := fun i j k =>
  branchAlgebraCoordinates (branchCechSections K {i, j, k} i (by simp)) (b i j k) q

set_option maxHeartbeats 2000000 in
theorem branchCechDifferentialZero_coordinate (a : BranchCechZero K) (q : CoverCharacter) (i j : MaximalChart) :
    branchCechOneCoordinate K (branchCechDifferentialZero K a) q i j =
      toricCechDifferentialZero K (branchCharacterDivisor q) (branchCechZeroCoordinate K a q) i j := by
  simp only [branchCechOneCoordinate, branchCechDifferentialZero, map_sub, Finsupp.sub_apply,
    branchCechChangeFrame_coordinate, branchCechRestrict_coordinate, toricCechDifferentialZero,
    branchCechZeroCoordinate]

set_option maxHeartbeats 2000000 in
theorem branchCechDifferentialOne_coordinate (b : BranchCechOne K) (q : CoverCharacter) (i j k : MaximalChart) :
    branchCechTwoCoordinate K (branchCechDifferentialOne K b) q i j k =
      toricCechDifferentialOne K (branchCharacterDivisor q) (branchCechOneCoordinate K b q) i j k := by
  simp only [branchCechTwoCoordinate, branchCechDifferentialOne, map_add, map_sub, Finsupp.add_apply,
    Finsupp.sub_apply, branchCechChangeFrame_coordinate, branchCechRestrict_coordinate,
    toricCechDifferentialOne, branchCechOneCoordinate]

set_option maxHeartbeats 2600000 in
/-- A cocycle in the full rank-27 character algebra has a single
algebra-valued primitive, obtained by assembling its character primitives. -/
theorem branchAlgebraCech_exact_one (b : BranchCechOne K)
    (hb : ∀ i j k, branchCechDifferentialOne K b i j k = 0) :
    ∃ a : BranchCechZero K, ∀ i j, branchCechDifferentialZero K a i j = b i j := by
  let b₀ (q : CoverCharacter) := branchCechOneCoordinate K b q
  have hc (q : CoverCharacter) (i j k : MaximalChart) :
      toricCechDifferentialOne K (branchCharacterDivisor q) (b₀ q) i j k = 0 := by
    rw [show b₀ q = branchCechOneCoordinate K b q from rfl,
      ← branchCechDifferentialOne_coordinate]
    simp [branchCechTwoCoordinate, hb]
  obtain ⟨a₀, ha₀⟩ := branchCharacterCechFrames_exact_one_family K b₀ hc
  let a : BranchCechZero K := fun i =>
    (branchAlgebraCoordinates (branchCechSections K {i} i (by simp))).symm
      (Finsupp.equivFunOnFinite.symm (fun q => a₀ q i))
  have ha (q : CoverCharacter) : branchCechZeroCoordinate K a q = a₀ q := by
    funext i
    change (Finsupp.equivFunOnFinite (branchAlgebraCoordinates (branchCechSections K {i} i (by simp))
      ((branchAlgebraCoordinates (branchCechSections K {i} i (by simp))).symm
        (Finsupp.equivFunOnFinite.symm (fun r => a₀ r i))))) q = _
    rw [LinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine ⟨a, fun i j => ?_⟩
  apply (branchAlgebraCoordinates (branchCechSections K {i, j} i (by simp))).injective
  apply Finsupp.ext
  intro q
  change branchCechOneCoordinate K (branchCechDifferentialZero K a) q i j = b₀ q i j
  rw [branchCechDifferentialZero_coordinate, ha]
  exact ha₀ q i j

end

end Uniruledness.AbelianCover
