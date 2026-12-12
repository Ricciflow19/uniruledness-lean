import Uniruledness.AbelianCover.ClosedSubschemeUnitIdeal
import Uniruledness.AbelianCover.ExceptionalSheetRestriction
import Uniruledness.AbelianCover.NormalizationBoundaryLocallyPrincipal

/-!
# Local frames of the individual exceptional defining ideals
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Uniruledness.AppendixA
open scoped BigOperators

universe u

noncomputable section

set_option maxHeartbeats 5700000 in
set_option backward.isDefEq.respectTransparency false in
/-- A defining ideal module locally agrees with a locally trivial
module if the defining ideals agree on an open containing its support. -/
theorem closedSubschemeIdeal_hasLocalFrames_of_near_support {X : Scheme.{u}}
    (I J : X.IdealSheafData) (hJ : HasLocalFrames (closedSubschemeIdealModule J))
    (U : X.Opens) (hU : (I.support : Set X) ⊆ U) (hEq : I.comap U.ι = J.comap U.ι) :
    HasLocalFrames (closedSubschemeIdealModule I) := by
  let M := closedSubschemeIdealModule I
  let N := closedSubschemeIdealModule J
  apply hasLocalFrames_of_chartImmersions M
  intro x
  by_cases hx : x ∈ U
  · let e : M.restrict U.ι ≅ N.restrict U.ι :=
      closedSubschemeIdealModuleRestrictIso U.ι I ≪≫
        eqToIso (congrArg closedSubschemeIdealModule hEq) ≪≫
          (closedSubschemeIdealModuleRestrictIso U.ι J).symm
    obtain ⟨V, hxV, ⟨E⟩⟩ := (HasLocalFrames.restrict U.ι hJ) ⟨x, hx⟩
    let f := V.ι ≫ U.ι
    letI : IsOpenImmersion f := inferInstanceAs (IsOpenImmersion (V.ι ≫ U.ι))
    refine ⟨V.toScheme, f, inferInstance, ?_, ⟨?_⟩⟩
    · exact ⟨⟨⟨x, hx⟩, hxV⟩, rfl⟩
    · exact restrictionFactorization V.ι U.ι f rfl M ≪≫
        (Scheme.Modules.restrictFunctor V.ι).mapIso e ≪≫ E
  · let V : X.Opens := ⟨(I.support : Set X)ᶜ, I.support.isClosed.isOpen_compl⟩
    have hV : I.comap V.ι = ⊤ := by
      apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
      apply Closeds.ext
      rw [Scheme.IdealSheafData.support_comap]
      ext y
      simp only [Closeds.coe_preimage, Set.mem_preimage, Closeds.coe_bot, Set.mem_empty_iff_false,
        iff_false]
      exact y.property
    have hxV : x ∈ V := fun h => hx (hU h)
    letI := closedSubschemeUnitIdeal_isIso V.toScheme
    refine ⟨V.toScheme, V.ι, inferInstance, ⟨⟨x, hxV⟩, rfl⟩, ⟨?_⟩⟩
    exact closedSubschemeIdealModuleRestrictIso V.ι I ≪≫
      eqToIso (congrArg closedSubschemeIdealModule hV) ≪≫
      asIso (kernel.ι (pushforwardUnitMap (⊤ : V.toScheme.IdealSheafData).subschemeι))

/-- An ideal line near the image of a closed immersion gives local
frames of its defining ideal. -/
theorem closedImmersionIdeal_hasLocalFrames_of_near_range {X Y : Scheme.{u}}
    (s : Y ⟶ X) [IsClosedImmersion s] (J : X.IdealSheafData)
    (hJ : HasLocalFrames (closedSubschemeIdealModule J)) (U : X.Opens)
    (hU : Set.range s ⊆ U) (hEq : s.ker.comap U.ι = J.comap U.ι) :
    HasLocalFrames (closedSubschemeIdealModule s.ker) := by
  apply closedSubschemeIdeal_hasLocalFrames_of_near_support s.ker J hJ U _ hEq
  rw [Scheme.Hom.support_ker, s.isClosedEmbedding.isClosed_range.closure_eq]
  exact hU

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance exceptionalSheetLocallyPrincipalIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 5300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each of the twenty-seven exceptional sheets has a locally free
defining ideal of rank one on the normalization. The supports of these
ideals are pairwise disjoint, and their product is the boundary pullback. -/
theorem hBranchNormalization_exceptionalSheetIdeal_hasLocalFrames_withProduct {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    ∃ s : ULift.{u} CoverCharacter → (rayBoundary K 0 ⟶ Z),
      (∀ g, IsClosedImmersion (s g)) ∧ (∀ g, s g ≫ p = rayBoundaryInclusion K 0) ∧
      Pairwise (fun g h => Disjoint ((s g).ker.support : Set Z) ((s h).ker.support : Set Z)) ∧
      (∏ g, (s g).ker) = (rayBoundaryIdeal K 0).comap p ∧
      ∀ g, HasLocalFrames (closedSubschemeIdealModule (s g).ker) := by
  obtain ⟨s, hs, hp, hd, hProduct, hI⟩ := hBranchNormalization_exceptionalSheetRestrictionWithProduct K hζ hω
  refine ⟨s, hs, hp, ?_, hProduct, ?_⟩
  · intro g h he
    letI : IsClosedImmersion (s g) := hs g
    letI : IsClosedImmersion (s h) := hs h
    rw [Scheme.Hom.support_ker, Scheme.Hom.support_ker,
      (s g).isClosedEmbedding.isClosed_range.closure_eq, (s h).isClosedEmbedding.isClosed_range.closure_eq]
    exact hd he
  · intro g
    letI : IsClosedImmersion (s g) := hs g
    obtain ⟨U, hU, hEq⟩ := hI g
    exact closedImmersionIdeal_hasLocalFrames_of_near_range (s g) _
      (hBranchNormalization_boundaryIdeal_hasLocalFrames K 0 hω) U hU hEq

/-- Each of the twenty-seven exceptional sheets has a locally free
defining ideal of rank one on the normalization. The supports of these
ideals are pairwise disjoint. -/
theorem hBranchNormalization_exceptionalSheetIdeal_hasLocalFrames_withDisjointness {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    ∃ s : ULift.{u} CoverCharacter → (rayBoundary K 0 ⟶ Z),
      (∀ g, IsClosedImmersion (s g)) ∧ (∀ g, s g ≫ p = rayBoundaryInclusion K 0) ∧
      Pairwise (fun g h => Disjoint ((s g).ker.support : Set Z) ((s h).ker.support : Set Z)) ∧
      ∀ g, HasLocalFrames (closedSubschemeIdealModule (s g).ker) := by
  obtain ⟨s, hs, hp, hd, _, hM⟩ := hBranchNormalization_exceptionalSheetIdeal_hasLocalFrames_withProduct K hζ hω
  exact ⟨s, hs, hp, hd, hM⟩

set_option maxHeartbeats 5300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each of the twenty-seven exceptional sheets has a locally free
defining ideal of rank one on the normalization. -/
theorem hBranchNormalization_exceptionalSheetIdeal_hasLocalFrames {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    ∃ s : ULift.{u} CoverCharacter → (rayBoundary K 0 ⟶ Z),
      (∀ g, IsClosedImmersion (s g)) ∧ (∀ g, s g ≫ p = rayBoundaryInclusion K 0) ∧
      ∀ g, HasLocalFrames (closedSubschemeIdealModule (s g).ker) := by
  obtain ⟨s, hs, hp, _, hM⟩ := hBranchNormalization_exceptionalSheetIdeal_hasLocalFrames_withDisjointness K hζ hω
  exact ⟨s, hs, hp, hM⟩

end

end Uniruledness.AbelianCover
