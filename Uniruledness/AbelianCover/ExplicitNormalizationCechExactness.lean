import Uniruledness.AbelianCover.ExplicitNormalizationCechCoordinates

/-!
# Degree-one Čech exactness for the structure sheaf of the actual normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance normalizationCechExactBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

/-- Sections of the normalization over the intersection of the selected
pullback chart opens. -/
abbrev NormalizationCechRing (J : Finset MaximalChart) :=
  Γ(toricKummerCover K (hBranchRatio K),
    (toricKummerCoverMap K (hBranchRatio K)) ⁻¹ᵁ J.inf (toricCechChartOpen K))

abbrev NormalizationCechZero := ∀ i : MaximalChart, NormalizationCechRing K {i}
abbrev NormalizationCechOne := ∀ i j : MaximalChart, NormalizationCechRing K {i, j}
abbrev NormalizationCechTwo := ∀ i j k : MaximalChart, NormalizationCechRing K {i, j, k}

def normalizationCechRes {J T : Finset MaximalChart} (h : J ⊆ T) :
    NormalizationCechRing K J ⟶ NormalizationCechRing K T :=
  (toricKummerCover K (hBranchRatio K)).presheaf.map
    (homOfLE ((toricKummerCoverMap K (hBranchRatio K)).preimage_mono (cechOpen_le K h))).op

def normalizationCechDifferentialZero (a : NormalizationCechZero K) : NormalizationCechOne K := fun i j =>
  normalizationCechRes K (show ({j} : Finset MaximalChart) ⊆ {i, j} by simp) (a j) -
    normalizationCechRes K (show ({i} : Finset MaximalChart) ⊆ {i, j} by simp) (a i)

def normalizationCechDifferentialOne (b : NormalizationCechOne K) : NormalizationCechTwo K := fun i j k =>
  normalizationCechRes K (show ({j, k} : Finset MaximalChart) ⊆ {i, j, k} by simp) (b j k) -
    normalizationCechRes K (show ({i, k} : Finset MaximalChart) ⊆ {i, j, k} by simp) (b i k) +
    normalizationCechRes K (show ({i, j} : Finset MaximalChart) ⊆ {i, j, k} by simp) (b i j)

def normalizationCechZeroCoordinates {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3)
    (a : NormalizationCechZero K) : BranchCechZero K := fun i =>
  normalizationCechSectionEquiv K {i} (by simp) i (by simp) hζ (a i)

def normalizationCechOneCoordinates {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3)
    (b : NormalizationCechOne K) : BranchCechOne K := fun i j =>
  normalizationCechSectionEquiv K {i, j} (by simp) i (by simp) hζ (b i j)

def normalizationCechTwoCoordinates {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3)
    (b : NormalizationCechTwo K) : BranchCechTwo K := fun i j k =>
  normalizationCechSectionEquiv K {i, j, k} (by simp) i (by simp) hζ (b i j k)

set_option maxHeartbeats 3400000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationCechDifferentialZero_coordinates {ζ : (toricScheme K).functionField}
    (hζ : IsPrimitiveRoot ζ 3) (a : NormalizationCechZero K) (i j : MaximalChart) :
    normalizationCechOneCoordinates K hζ (normalizationCechDifferentialZero K a) i j =
      branchCechDifferentialZero K (normalizationCechZeroCoordinates K hζ a) i j := by
  simp only [normalizationCechOneCoordinates, normalizationCechDifferentialZero, map_sub]
  rw [normalizationCechSectionEquiv_changeFrame K {i, j} (by simp) i j (by simp) (by simp) hζ]
  change branchCechChangeFrame K {i, j} i j _ _
      (normalizationCechSectionEquiv K {i, j} _ j _ hζ
        (normalizationCechRes K (show ({j} : Finset MaximalChart) ⊆ {i, j} by simp) (a j))) - _ = _
  simp only [normalizationCechRes]
  rw [normalizationCechSectionEquiv_restrict K {j} {i, j} (by simp) (by simp)
      (by simp : ({j} : Finset MaximalChart) ⊆ {i, j}) j (by simp) hζ,
    normalizationCechSectionEquiv_restrict K {i} {i, j} (by simp) (by simp)
      (by simp : ({i} : Finset MaximalChart) ⊆ {i, j}) i (by simp) hζ] <;> rfl

set_option maxHeartbeats 3400000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationCechDifferentialOne_coordinates {ζ : (toricScheme K).functionField}
    (hζ : IsPrimitiveRoot ζ 3) (b : NormalizationCechOne K) (i j k : MaximalChart) :
    normalizationCechTwoCoordinates K hζ (normalizationCechDifferentialOne K b) i j k =
      branchCechDifferentialOne K (normalizationCechOneCoordinates K hζ b) i j k := by
  simp only [normalizationCechTwoCoordinates, normalizationCechDifferentialOne, map_add, map_sub]
  rw [normalizationCechSectionEquiv_changeFrame K {i, j, k} (by simp) i j (by simp) (by simp) hζ]
  simp only [normalizationCechRes]
  rw [normalizationCechSectionEquiv_restrict K {j, k} {i, j, k} (by simp) (by simp)
      (by simp : ({j, k} : Finset MaximalChart) ⊆ {i, j, k}) j (by simp) hζ,
    normalizationCechSectionEquiv_restrict K {i, k} {i, j, k} (by simp) (by simp)
      (by simp : ({i, k} : Finset MaximalChart) ⊆ {i, j, k}) i (by simp) hζ,
    normalizationCechSectionEquiv_restrict K {i, j} {i, j, k} (by simp) (by simp)
      (by simp : ({i, j} : Finset MaximalChart) ⊆ {i, j, k}) i (by simp) hζ] <;> rfl

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every regular one-cocycle for the structure sheaf of the normalization
on the pullback affine cover has a regular zero-cochain primitive. -/
theorem normalizationCech_exact_one {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3)
    (b : NormalizationCechOne K) (hb : ∀ i j k, normalizationCechDifferentialOne K b i j k = 0) :
    ∃ a : NormalizationCechZero K, ∀ i j, normalizationCechDifferentialZero K a i j = b i j := by
  let b₀ := normalizationCechOneCoordinates K hζ b
  have hb₀ (i j k : MaximalChart) : branchCechDifferentialOne K b₀ i j k = 0 := by
    rw [show b₀ = normalizationCechOneCoordinates K hζ b from rfl,
      ← normalizationCechDifferentialOne_coordinates, normalizationCechTwoCoordinates, hb, map_zero]
  obtain ⟨a₀, ha₀⟩ := branchAlgebraCech_exact_one K b₀ hb₀
  let a : NormalizationCechZero K := fun i =>
    (normalizationCechSectionEquiv K {i} (by simp) i (by simp) hζ).symm (a₀ i)
  have ha : normalizationCechZeroCoordinates K hζ a = a₀ := by
    funext i
    exact (normalizationCechSectionEquiv K {i} (by simp) i (by simp) hζ).apply_symm_apply (a₀ i)
  refine ⟨a, fun i j => ?_⟩
  apply (normalizationCechSectionEquiv K {i, j} (by simp) i (by simp) hζ).injective
  change normalizationCechOneCoordinates K hζ (normalizationCechDifferentialZero K a) i j = b₀ i j
  rw [normalizationCechDifferentialZero_coordinates, ha]
  exact ha₀ i j

end

end Uniruledness.AbelianCover
