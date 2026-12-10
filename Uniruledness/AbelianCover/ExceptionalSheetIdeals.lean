import Uniruledness.AbelianCover.ExplicitBoundaryClosedSheets

/-!
# Comaximal ideals of the exceptional sheets
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Uniruledness.AppendixA
open scoped BigOperators

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Closed subschemes with disjoint images have comaximal ideal sheaves. -/
theorem closedImmersion_ker_sup_eq_top_of_disjoint {X Y Z : Scheme.{u}}
    (f : X ⟶ Z) (g : Y ⟶ Z) [IsClosedImmersion f] [IsClosedImmersion g]
    (h : Disjoint (Set.range f) (Set.range g)) :
    f.ker ⊔ g.ker = ⊤ := by
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
  apply TopologicalSpace.Closeds.ext
  rw [Scheme.IdealSheafData.support_sup]
  change ((f.ker.support : Set Z) ∩ (g.ker.support : Set Z)) = ∅
  rw [Scheme.Hom.support_ker f, Scheme.Hom.support_ker g,
    f.isClosedEmbedding.isClosed_range.closure_eq, g.isClosedEmbedding.isClosed_range.closure_eq]
  exact Set.disjoint_iff_inter_eq_empty.mp h

set_option backward.isDefEq.respectTransparency false in
/-- A finite union of pairwise comaximal closed subschemes is cut out
by the product of their ideals. -/
theorem comaximalIdealSheaves_prod_eq_iInf {Z : Scheme.{u}} {ι : Type*} [Fintype ι]
    (I : ι → Z.IdealSheafData) (h : Pairwise (fun i j => I i ⊔ I j = ⊤)) :
    (∏ i, I i) = ⨅ i, I i := by
  classical
  apply Scheme.IdealSheafData.ext
  funext U
  have hProd (s : Finset ι) :
      (∏ i ∈ s, I i).ideal U = ∏ i ∈ s, (I i).ideal U := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, ih]
  rw [hProd, Scheme.IdealSheafData.ideal_iInf, iInf_apply]
  have hLocal : ((Finset.univ : Finset ι) : Set ι).Pairwise
      (fun i j => IsCoprime ((I i).ideal U) ((I j).ideal U)) := by
    intro i _ j _ hij
    apply Ideal.isCoprime_iff_sup_eq.mpr
    have e := congrArg (fun J : Z.IdealSheafData => J.ideal U) (h hij)
    simpa only [Scheme.IdealSheafData.ideal_sup, Scheme.IdealSheafData.ideal_top,
      Pi.sup_apply, Pi.top_apply] using e
  simpa only [Finset.mem_univ, iInf_pos] using Ideal.prod_eq_iInf_of_pairwise_isCoprime hLocal

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
theorem closedSplitUnion_sheetData {Z : Scheme.{u}} {ι : Type u}
    (X : ι → Scheme.{u}) (q : (∐ X) ⟶ Z) [IsClosedImmersion q] :
    (∀ i, IsClosedImmersion (Sigma.ι X i ≫ q)) ∧
    Pairwise (fun i j => Disjoint (Set.range (Sigma.ι X i ≫ q))
      (Set.range (Sigma.ι X j ≫ q))) := by
  have hClosed (i : ι) : IsClosedImmersion (Sigma.ι X i) := by
    letI : IsOpenImmersion (Sigma.ι X i) :=
      inferInstanceAs (IsOpenImmersion ((sigmaOpenCover X).f i))
    apply IsClosedImmersion.of_isPreimmersion
    have h : (Sigma.ι X i : X i → (∐ X : Scheme)) = (sigmaMk X) ∘ Sigma.mk i :=
      funext fun x => (sigmaMk_mk X i x).symm
    rw [h, Set.range_comp]
    exact (sigmaMk X).isClosedMap _ isClosed_range_sigmaMk
  have hSummand (i : ι) : IsClosedImmersion (Sigma.ι X i ≫ q) := by
    letI := hClosed i
    infer_instance
  refine ⟨hSummand, ?_⟩
  intro i j hij
  apply Set.disjoint_iff_forall_ne.mpr
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ he
  have he' : Sigma.ι X i x = Sigma.ι X j y := q.isClosedEmbedding.injective he
  have hSigma : (⟨i, x⟩ : Σ n, X n) = ⟨j, y⟩ :=
    (sigmaMk X).injective (by simpa only [sigmaMk_mk] using he')
  exact hij (congrArg Sigma.fst hSigma)

set_option backward.isDefEq.respectTransparency false in
private theorem closedSplitUnion_kernel_prod {Z : Scheme.{u}} {ι : Type u} [Fintype ι]
    (X : ι → Scheme.{u}) (q : (∐ X) ⟶ Z) [IsClosedImmersion q] :
    (∏ i, (Sigma.ι X i ≫ q).ker) = q.ker := by
  obtain ⟨hClosed, hDisjoint⟩ := closedSplitUnion_sheetData X q
  let I (i : ι) := (Sigma.ι X i ≫ q).ker
  have hComax : Pairwise (fun i j => I i ⊔ I j = ⊤) := by
    intro i j hij
    letI := hClosed i
    letI := hClosed j
    exact closedImmersion_ker_sup_eq_top_of_disjoint (Sigma.ι X i ≫ q) (Sigma.ι X j ≫ q)
      (hDisjoint hij)
  exact (comaximalIdealSheaves_prod_eq_iInf I hComax).trans
    (q.iInf_ker_openCover_map_comp (sigmaOpenCover X))

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance exceptionalSheetIdealBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

/-- Each exceptional copy of the ray-zero boundary has ideal
comaximal with the ideals of the other copies in the actual cover. -/
theorem hBranchNormalization_exceptionalSheetIdeals {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    ∃ s : ULift.{u} CoverCharacter → (rayBoundary K 0 ⟶ Z),
      (∀ c, IsClosedImmersion (s c)) ∧
      (∀ c, s c ≫ p = rayBoundaryInclusion K 0) ∧
      Pairwise (fun c d => (s c).ker ⊔ (s d).ker = ⊤) := by
  obtain ⟨s, hClosed, hBase, hDisjoint⟩ := hBranchNormalization_boundaryClosedSheets K hζ hω
  refine ⟨s, hClosed, hBase, ?_⟩
  intro c d hcd
  letI := hClosed c
  letI := hClosed d
  exact closedImmersion_ker_sup_eq_top_of_disjoint (s c) (s d) (hDisjoint hcd)

set_option maxHeartbeats 6800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The scheme-theoretic inverse image of the exceptional boundary is
cut out by the product of its 27 sheet ideals. -/
theorem hBranchNormalization_exceptionalPreimageIdeal_product {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    let A := rayBoundary K 0
    let a := rayBoundaryInclusion K 0
    let p := toricKummerCoverMap K (hBranchRatio K)
    let F : ULift.{u} CoverCharacter → Scheme.{u} := fun _ => A
    ∃ e : pullback a p ≅ ∐ F,
      (∏ c, (Sigma.ι F c ≫ e.inv ≫ pullback.snd a p).ker) = (pullback.snd a p).ker := by
  let a := rayBoundaryInclusion K 0
  let p := toricKummerCoverMap K (hBranchRatio K)
  let q := pullback.snd a p
  letI : IsClosedImmersion a := rayBoundaryInclusion_isClosedImmersion K 0
  letI : IsClosedImmersion q := inferInstanceAs (IsClosedImmersion (pullback.snd a p))
  obtain ⟨e, _⟩ := hBranchNormalization_boundaryGlobalSplit K hζ hω
  refine ⟨e, (closedSplitUnion_kernel_prod _ (e.inv ≫ q)).trans ?_⟩
  exact Scheme.Hom.ker_comp_of_isIso e.inv q

end Uniruledness.AbelianCover
