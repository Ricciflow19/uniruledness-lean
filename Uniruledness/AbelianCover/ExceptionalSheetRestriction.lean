import Uniruledness.AbelianCover.DisjointIdealSheafRestriction
import Uniruledness.AbelianCover.ExceptionalSheetIdeals

/-!
# Restricting the exceptional boundary ideal to an individual sheet
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA
open scoped BigOperators

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance exceptionalSheetRestrictionIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Near each exceptional sheet, its defining ideal is the pullback
of the base boundary ideal. The product of the sheet ideals is the
full pullback ideal. -/
theorem hBranchNormalization_exceptionalSheetRestrictionWithProduct
    {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    ∃ s : ULift.{u} CoverCharacter → (rayBoundary K 0 ⟶ Z),
      (∀ c, IsClosedImmersion (s c)) ∧
      (∀ c, s c ≫ p = rayBoundaryInclusion K 0) ∧
      Pairwise (fun c d => Disjoint (Set.range (s c)) (Set.range (s d))) ∧
      (∏ c, (s c).ker) = (rayBoundaryIdeal K 0).comap p ∧
      ∀ c, ∃ U : Z.Opens, Set.range (s c) ⊆ U ∧
        (s c).ker.comap U.ι = ((rayBoundaryIdeal K 0).comap p).comap U.ι := by
  let A := rayBoundary K 0
  let a := rayBoundaryInclusion K 0
  let p := toricKummerCoverMap K (hBranchRatio K)
  let q := pullback.snd a p
  let F : ULift.{u} CoverCharacter → Scheme.{u} := fun _ => A
  letI : IsClosedImmersion a := rayBoundaryInclusion_isClosedImmersion K 0
  letI : IsClosedImmersion q := inferInstanceAs (IsClosedImmersion (pullback.snd a p))
  obtain ⟨e, he⟩ := hBranchNormalization_boundaryGlobalSplit K hζ hω
  let q' := e.inv ≫ q
  let s (c : ULift.{u} CoverCharacter) := Sigma.ι F c ≫ q'
  obtain ⟨hClosed, hDisjoint⟩ := closedSplitUnion_sheetData F q'
  have hSupport (c : ULift.{u} CoverCharacter) :
      ((s c).ker.support : Set (toricKummerCover K (hBranchRatio K))) = Set.range (s c) := by
    letI : IsClosedImmersion (s c) := hClosed c
    rw [Scheme.Hom.support_ker, (s c).isClosedEmbedding.isClosed_range.closure_eq]
  have hTotal : (⨅ c, (s c).ker) = (rayBoundaryIdeal K 0).comap p := by
    have hSwap : (pullbackSymmetry a p).hom ≫ pullback.fst p a = q := by simp [q]
    calc
      _ = q'.ker := q'.iInf_ker_openCover_map_comp (sigmaOpenCover F)
      _ = q.ker := Scheme.Hom.ker_comp_of_isIso e.inv q
      _ = (rayBoundaryIdeal K 0).comap p := by
        rw [← hSwap, Scheme.Hom.ker_comp_of_isIso,
          Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
        change (rayBoundaryIdeal K 0).subschemeι.ker.comap p = _
        rw [Scheme.IdealSheafData.ker_subschemeι]
  have hComax : Pairwise (fun c d => (s c).ker ⊔ (s d).ker = ⊤) := by
    intro c d hcd
    letI : IsClosedImmersion (s c) := hClosed c
    letI : IsClosedImmersion (s d) := hClosed d
    exact closedImmersion_ker_sup_eq_top_of_disjoint (s c) (s d) (hDisjoint hcd)
  have hProduct : (∏ c, (s c).ker) = (rayBoundaryIdeal K 0).comap p :=
    (comaximalIdealSheaves_prod_eq_iInf (fun c => (s c).ker) hComax).trans hTotal
  refine ⟨s, hClosed, ?_, hDisjoint, hProduct, ?_⟩
  · intro c
    have hCondition : q ≫ p = pullback.fst a p ≫ a := pullback.condition.symm
    calc
      s c ≫ p = (Sigma.ι F c ≫ e.inv ≫ pullback.fst a p) ≫ a := by
        simp only [s, q', Category.assoc, hCondition]
      _ = a := by rw [he c, Category.id_comp]
  · intro c
    have h : Pairwise (fun c d => Disjoint
        ((s c).ker.support : Set (toricKummerCover K (hBranchRatio K)))
        ((s d).ker.support : Set (toricKummerCover K (hBranchRatio K)))) := by
      intro c d hcd
      rw [hSupport c, hSupport d]
      exact hDisjoint hcd
    obtain ⟨U, hU, hEq⟩ := disjointIdealSheaf_exists_openRestriction
      (fun d => (s d).ker) h c
    rw [hSupport] at hU
    rw [hTotal] at hEq
    exact ⟨U, hU, hEq⟩

/-- Near each exceptional sheet, its defining ideal is the pullback
of the base boundary ideal. -/
theorem hBranchNormalization_exceptionalSheetRestrictionWithDisjointness
    {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    ∃ s : ULift.{u} CoverCharacter → (rayBoundary K 0 ⟶ Z),
      (∀ c, IsClosedImmersion (s c)) ∧
      (∀ c, s c ≫ p = rayBoundaryInclusion K 0) ∧
      Pairwise (fun c d => Disjoint (Set.range (s c)) (Set.range (s d))) ∧
      ∀ c, ∃ U : Z.Opens, Set.range (s c) ⊆ U ∧
        (s c).ker.comap U.ι = ((rayBoundaryIdeal K 0).comap p).comap U.ι := by
  obtain ⟨s, hc, hp, hd, _, hLocal⟩ := hBranchNormalization_exceptionalSheetRestrictionWithProduct K hζ hω
  exact ⟨s, hc, hp, hd, hLocal⟩

/-- Near each exceptional sheet, its ideal equals the ideal of the
full boundary preimage. -/
theorem hBranchNormalization_exceptionalSheetRestriction {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    ∃ s : ULift.{u} CoverCharacter → (rayBoundary K 0 ⟶ Z),
      (∀ c, IsClosedImmersion (s c)) ∧
      (∀ c, s c ≫ p = rayBoundaryInclusion K 0) ∧
      ∀ c, ∃ U : Z.Opens, Set.range (s c) ⊆ U ∧
        (s c).ker.comap U.ι = ((rayBoundaryIdeal K 0).comap p).comap U.ι := by
  obtain ⟨s, hs, hp, _, h⟩ := hBranchNormalization_exceptionalSheetRestrictionWithDisjointness K hζ hω
  exact ⟨s, hs, hp, h⟩

end Uniruledness.AbelianCover
