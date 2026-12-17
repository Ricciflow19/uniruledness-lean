import Uniruledness.AbelianCover.ExceptionalSheetLocallyPrincipal
import Uniruledness.AbelianCover.SimultaneousAffineLineTrivializations
import Uniruledness.AbelianCover.ToricCechSectionCoordinates
import Uniruledness.AppendixA.ToricSmooth

/-!
# One finite affine cover frames all 27 exceptional ideal modules
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory TopologicalSpace Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance exceptionalFrameBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 3600000 in
set_option backward.isDefEq.respectTransparency false in
/-- A finite family of line modules on the normalization can be
trivialized on a common refinement of the toric preimage cover. -/
theorem hBranchNormalization_finiteAffineRefinement_trivializes {G : Type*} [Fintype G]
    (M : G → (toricKummerCover K (hBranchRatio K)).Modules) (hM : ∀ g, HasLocalFrames (M g)) :
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    ∃ (n : ℕ) (V : Fin n → Z.Opens) (ρ : Fin n → MaximalChart),
      (iSup V = ⊤) ∧ (∀ i, IsAffineOpen (V i)) ∧ (∀ i, V i ≤ p ⁻¹ᵁ toricCechChartOpen K (ρ i)) ∧
      ∀ g i, Nonempty ((M g).restrict (V i).ι ≅ structureModule (V i).toScheme) := by
  let Z := toricKummerCover K (hBranchRatio K)
  let p := toricKummerCoverMap K (hBranchRatio K)
  let U (i : MaximalChart) := p ⁻¹ᵁ toricCechChartOpen K i
  letI : IsFinite p := toricKummerCoverMap_isFinite K (hBranchRatio K)
  letI : CompactSpace (toricScheme K) := toricScheme_compactSpace K
  letI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace p
  have hU : iSup U = ⊤ := by
    apply top_unique
    intro z _
    have hz : p z ∈ iSup (toricCechChartOpen K) := by rw [toricCechChartOpen_iSup K]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hz
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  exact finiteAffineRefinement_trivializes U hU M hM

set_option maxHeartbeats 3600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The defining ideal modules of the global exceptional sheets have
simultaneous frames on a finite affine refinement of the preimage cover. -/
theorem hBranchNormalization_exceptionalSheetAffineFrames {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    ∃ (s : ULift.{u} CoverCharacter → (rayBoundary K 0 ⟶ Z)) (n : ℕ)
      (V : Fin n → Z.Opens) (ρ : Fin n → MaximalChart),
      (∀ g, IsClosedImmersion (s g)) ∧ (∀ g, s g ≫ p = rayBoundaryInclusion K 0) ∧
      (iSup V = ⊤) ∧ (∀ i, IsAffineOpen (V i)) ∧ (∀ i, V i ≤ p ⁻¹ᵁ toricCechChartOpen K (ρ i)) ∧
      ∀ g i, Nonempty ((closedSubschemeIdealModule (s g).ker).restrict (V i).ι ≅
        structureModule (V i).toScheme) := by
  obtain ⟨s, hs, hp, hFrames⟩ := hBranchNormalization_exceptionalSheetIdeal_hasLocalFrames K hξ hω
  obtain ⟨n, V, ρ, hV, hAff, hRef, hE⟩ :=
    hBranchNormalization_finiteAffineRefinement_trivializes K
      (fun g => closedSubschemeIdealModule (s g).ker) hFrames
  exact ⟨s, n, V, ρ, hs, hp, hV, hAff, hRef, hE⟩

end

end Uniruledness.AbelianCover
