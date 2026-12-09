import Uniruledness.AbelianCover.ExplicitNormalizationFaceDeckAction

/-!
# The character eigenspaces on actual normalization face section rings
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA
open scoped BigOperators

universe u

noncomputable section

private abbrev coverCharacterPair (a g : CoverCharacter) : ZMod 3 := ∑ j : Fin 3, a j * g j

private theorem coverCharacterPair_single (a : CoverCharacter) (i : Fin 3) :
    coverCharacterPair a (Pi.single i 1) = a i := by
  change ∑ j : Fin 3, a j * (Pi.single i (1 : ZMod 3) : CoverCharacter) j = a i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_apply, Ne.symm hji, hji]
  · simp

private theorem coverCharacterPair_separates {a b : CoverCharacter} (h : a ≠ b) :
    ∃ g : CoverCharacter, coverCharacterPair a g ≠ coverCharacterPair b g := by
  classical
  by_contra hn
  apply h
  funext i
  have he : coverCharacterPair a (Pi.single i 1) = coverCharacterPair b (Pi.single i 1) := by
    by_contra hne
    exact hn ⟨Pi.single i 1, hne⟩
  simpa only [coverCharacterPair_single] using he

variable (K : Type u) [Field K] [CharZero K]

local instance faceEigenBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]
variable (i : MaximalChart) (s : FanFace) (hi : s.val ⊆ chartFacets i)
variable {ξ : K} (hξ : IsPrimitiveRoot ξ 3)

private abbrev faceBranchEquations := restrictChartRing K hi ∘ hBranchChartSections K i

/-- Conjugate the actual section pullback to the branch coordinates of
the chosen common-face frame. -/
def normalizationFaceChartDeck (g : CoverCharacter) :
    BranchAlgebra (faceBranchEquations K i s hi) →+* BranchAlgebra (faceBranchEquations K i s hi) :=
  let hζ := hξ.map_of_injective (hBranchGroundFieldMap K).injective
  let σ := ((hBranchKummerGaloisEquiv K hζ).symm g).toMul
  let E := normalizationFaceSectionEquiv K i s hi hζ
  E.toRingHom.comp ((normalizationSectionDeck (toricScheme K) (KummerField (hBranchRatio K)) σ
    (toricFaceOpen K s)).hom.comp E.symm.toRingHom)

theorem normalizationFaceChartDeck_basis (g a : CoverCharacter) (r : ChartRing K s.val) :
    normalizationFaceChartDeck K i s hi hξ g (branchBasis _ a r) =
      branchBasis _ a (algebraMap K (ChartRing K s.val) (ξ ^ (coverCharacterPair a g).val) * r) :=
  normalizationFaceSectionDeck_basis K i s hi hξ g a r

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each character coordinate scales by its actual deck character for
arbitrary sections, established from the basis calculation. -/
theorem normalizationFaceChartDeck_coordinates (g a : CoverCharacter)
    (x : BranchAlgebra (faceBranchEquations K i s hi)) :
    branchAlgebraCoordinates _ (normalizationFaceChartDeck K i s hi hξ g x) a =
      algebraMap K (ChartRing K s.val) (ξ ^ (coverCharacterPair a g).val) * branchAlgebraCoordinates _ x a := by
  let b := faceBranchEquations K i s hi
  let D := normalizationFaceChartDeck K i s hi hξ g
  let c (a : CoverCharacter) := algebraMap K (ChartRing K s.val) (ξ ^ (coverCharacterPair a g).val)
  let E := branchAlgebraCoordinates b
  have h (v : CoverCharacter →₀ ChartRing K s.val) : E (D (E.symm v)) a = c a * v a := by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv, mul_add]
    | single p r =>
      change E (D (branchBasis b p r)) a = c a * Finsupp.single p r a
      rw [normalizationFaceChartDeck_basis]
      change Finsupp.single p (c p * r) a = c a * Finsupp.single p r a
      by_cases hpa : p = a <;> simp [Finsupp.single_apply, hpa]
  simpa only [E.symm_apply_apply] using h (E x)

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Simultaneous deck eigenvectors of a character are exactly its free
rank-one basis component in the actual normalization face section ring. -/
theorem normalizationFaceChartDeck_eigenspace (a : CoverCharacter)
    (x : BranchAlgebra (faceBranchEquations K i s hi)) :
    (∀ g : CoverCharacter, normalizationFaceChartDeck K i s hi hξ g x =
      algebraMap K (ChartRing K s.val) (ξ ^ (coverCharacterPair a g).val) • x) ↔
      ∃ r : ChartRing K s.val, x = branchBasis _ a r := by
  let E := branchAlgebraCoordinates (faceBranchEquations K i s hi)
  constructor
  · intro hx
    refine ⟨E x a, E.injective ?_⟩
    apply Finsupp.ext
    intro b
    change E x b = Finsupp.single a (E x a) b
    by_cases hba : b = a
    · subst b
      simp
    · obtain ⟨g, hg⟩ := coverCharacterPair_separates hba
      have hPower : ξ ^ (coverCharacterPair b g).val ≠ ξ ^ (coverCharacterPair a g).val := by
        intro hpow
        apply hg
        apply ZMod.val_injective
        exact hξ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hpow
      have hCoeff := congrArg (fun y => E y b) (hx g)
      rw [normalizationFaceChartDeck_coordinates, map_smul, Finsupp.smul_apply, smul_eq_mul] at hCoeff
      have hz : E x b = 0 := by
        by_contra hn
        exact hPower ((algebraMap K (ChartRing K s.val)).injective (mul_right_cancel₀ hn hCoeff))
      simp [Finsupp.single_apply, Ne.symm hba, hz]
  · rintro ⟨r, rfl⟩ g
    rw [normalizationFaceChartDeck_basis]
    apply E.injective
    rw [map_smul]
    change Finsupp.single a (_ * r) = _ • (Finsupp.single a r : CoverCharacter →₀ ChartRing K s.val)
    rw [Finsupp.smul_single, smul_eq_mul]

end

end Uniruledness.AbelianCover
