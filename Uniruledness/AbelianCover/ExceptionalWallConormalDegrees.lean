import Uniruledness.AbelianCover.ClosedSubschemeIdealOffSupport
import Uniruledness.AbelianCover.ExceptionalSheetLocallyPrincipal
import Uniruledness.AbelianCover.ExceptionalWallCrossIdeals
import Uniruledness.AbelianCover.ExceptionalWallIdealSelfComparison
import Uniruledness.AbelianCover.LiftedWallDegrees
import Uniruledness.AbelianCover.NormalizationBoundaryIdealPullback
import Uniruledness.AbelianCover.ToricRayIdealLineModule
import Uniruledness.AbelianCover.WallTrivialModuleDegree

/-!
# The full exceptional wall intersection matrix
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance exceptionalWallConormalIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 7900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The negative degrees of the exceptional defining ideal lines on
the lifted wall curves form the diagonal intersection matrix with
diagonal entries minus two. -/
theorem hBranchNormalization_exceptionalWallConormalDegreesWithSheetFrames
    {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    ∃ (s : ULift.{u} CoverCharacter → (rayBoundary K 0 ⟶ Z))
      (c : ULift.{u} CoverCharacter → (wallCurve K 0 ⟶ Z)),
      (∀ g, IsClosedImmersion (s g)) ∧
      (∀ g, s g ≫ p = rayBoundaryInclusion K 0) ∧
      (∀ g, IsClosedImmersion (c g)) ∧
      (∀ g, c g ≫ p = wallCurveInclusion K 0) ∧
      (∀ g, HasLocalFrames (closedSubschemeIdealModule (s g).ker)) ∧
      ∀ g h, let M := (Scheme.Modules.pullback (c g)).obj (closedSubschemeIdealModule (s h).ker)
        ∃ E : WallAffineFrames K M, -wallLineBundleDegree K E = if g = h then -2 else 0 := by
  let p := toricKummerCoverMap K (hBranchRatio K)
  let I := (rayBoundaryIdeal K 0).comap p
  obtain ⟨s, hs, hBase, hDisjoint, hLocal⟩ :=
    hBranchNormalization_exceptionalSheetRestrictionWithDisjointness K hζ hω
  obtain ⟨e⟩ := hBranchNormalization_boundaryIdealPullback K 0 hω
  let eTotal := e ≪≫ (Scheme.Modules.pullback p).mapIso (toricRayIdeal_lineModuleIso K 0)
  have hRay : (0 : Fin 6) ∈ wallRays (0 : WallIndex) := by decide
  let j := wallCurveRayBoundaryMap K 0 0 hRay
  letI : IsClosedImmersion j := wallCurveRayBoundaryMap_isClosedImmersion K 0 0 hRay
  let c (g : ULift.{u} CoverCharacter) := j ≫ s g
  have hc (g : ULift.{u} CoverCharacter) : IsClosedImmersion (c g) := by
    letI : IsClosedImmersion (s g) := hs g
    exact inferInstanceAs (IsClosedImmersion (j ≫ s g))
  have hp (g : ULift.{u} CoverCharacter) : c g ≫ p = wallCurveInclusion K 0 := by
    change (j ≫ s g) ≫ _ = _
    rw [Category.assoc, hBase g]
    exact wallCurveRayBoundaryMap_comp K 0 0 hRay
  have hFrames (g : ULift.{u} CoverCharacter) : HasLocalFrames (closedSubschemeIdealModule (s g).ker) := by
    letI : IsClosedImmersion (s g) := hs g
    obtain ⟨U, hU, hEq⟩ := hLocal g
    exact closedImmersionIdeal_hasLocalFrames_of_near_range (s g) I
      (hBranchNormalization_boundaryIdeal_hasLocalFrames K 0 hω) U hU hEq
  refine ⟨s, c, hs, hBase, hc, hp, hFrames, ?_⟩
  intro g h
  by_cases hgh : g = h
  · subst h
    obtain ⟨U, hU, hEq⟩ := hLocal g
    have hContains : Set.range (c g) ⊆ U := by
      rintro _ ⟨x, rfl⟩
      exact hU ⟨j x, rfl⟩
    let d := pullbackClosedSubschemeIdealIsoOfOpenEquality (c g) (s g).ker I U hContains hEq
    let φ := d ≪≫ (Scheme.Modules.pullback (c g)).mapIso eTotal
    let F := pulledBackDivisor_liftedWallFrames K p (-boundaryDivisor 0) 0 (c g) (hp g)
    let E := fun i : Fin 2 => (Scheme.Modules.pullback (wallAffineChart K 0 i)).mapIso φ ≪≫ F i
    have hDegree : wallLineBundleDegree K E = 2 := (wallLineBundleDegree_of_iso K φ E F).trans
      (pulledBackNegativeExceptionalBoundary_liftedWallDegree K p (c g) (hp g) F)
    exact ⟨E, by simp [hDegree]⟩
  · letI : IsClosedImmersion (s h) := hs h
    have hOff : (s h).ker.comap (c g) = ⊤ := by
      apply closedImmersion_ker_comap_eq_top_of_disjoint (c g) (s h)
      apply (hDisjoint hgh).mono_left
      rintro _ ⟨x, rfl⟩
      exact ⟨j x, rfl⟩
    let φ := pullbackClosedSubschemeIdealIsoUnit (c g) (s h).ker hOff
    let E := fun i : Fin 2 => pullbackFrame (wallAffineChart K 0 i) φ
    have hDegree : wallLineBundleDegree K E = 0 := wallLineBundleDegree_eq_zero_of_isoUnit K φ E
    exact ⟨E, by simp only [hDegree, neg_zero, if_neg hgh]⟩

/-- The negative degrees of the exceptional ideals on the lifted
walls form the diagonal intersection matrix. -/
theorem hBranchNormalization_exceptionalWallConormalDegrees {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    ∃ (s : ULift.{u} CoverCharacter → (rayBoundary K 0 ⟶ Z))
      (c : ULift.{u} CoverCharacter → (wallCurve K 0 ⟶ Z)),
      (∀ g, IsClosedImmersion (s g)) ∧
      (∀ g, IsClosedImmersion (c g)) ∧
      (∀ g, c g ≫ p = wallCurveInclusion K 0) ∧
      ∀ g h, let M := (Scheme.Modules.pullback (c g)).obj (closedSubschemeIdealModule (s h).ker)
        ∃ E : WallAffineFrames K M, -wallLineBundleDegree K E = if g = h then -2 else 0 := by
  obtain ⟨s, c, hs, _, hc, hp, _, hd⟩ := hBranchNormalization_exceptionalWallConormalDegreesWithSheetFrames K hζ hω
  exact ⟨s, c, hs, hc, hp, hd⟩

end

end Uniruledness.AbelianCover
