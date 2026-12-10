import Uniruledness.AbelianCover.BranchDeckScalarRestriction
import Uniruledness.AbelianCover.ExceptionalSheetDeckPermutation
import Uniruledness.AbelianCover.NormalizationFaceCotangentCoordinates
import Uniruledness.AbelianCover.NormalizationFaceSectionsBasePullback
import Uniruledness.AbelianCover.SchemeAffineSectionEvaluationFunctoriality

/-!
# Branch algebra evaluations from actual exceptional boundary lifts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance boundaryEvaluationBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

private abbrev X := toricScheme K
private abbrev A := rayBoundary K 0
private abbrev Z := toricKummerCover K (hBranchRatio K)
private abbrev f := toricStructureMap K
private abbrev p := toricKummerCoverMap K (hBranchRatio K)
private abbrev R (i : MaximalChart) := ChartRing K (chartFacets i)
private abbrev Q (j : Fin 3) := hBranchBoundaryQuotient K j

variable [CharZero (toricScheme K).functionField]

private def boundaryGroundRestriction (i : MaximalChart) (j : Fin 3) : R K i →ₐ[K] Q K j where
  toRingHom := hBranchBoundaryRestriction K i j
  commutes' k := by
    change Ideal.Quotient.mk _ ((maximalChartRingEquiv K i) (algebraMap K (R K i) k)) = _
    rw [(maximalChartRingEquiv K i).commutes]
    rfl

variable (i : MaximalChart) (j : Fin 3) (hj : chartFacet i j = 0)
variable (s : ExceptionalBoundaryLift K)

private abbrev j₀ := maximalChartInclusion K i
local instance boundaryEvaluationChartImmersion : IsOpenImmersion (j₀ K i) :=
  maximalChartInclusion_isOpenImmersion K i
private abbrev U := toricFaceOpen K (maximalFace i)
private abbrev V := p K ⁻¹ᵁ U K i
private abbrev b :=
  restrictChartRing K (Finset.Subset.rfl : chartFacets i ⊆ chartFacets i) ∘ hBranchChartSections K i

/-- The restriction of a geometric boundary lift to one of the
polynomial quotient charts of the boundary. -/
def exceptionalBoundaryLiftChart : Spec (CommRingCat.of (Q K j)) ⟶ Z K :=
  (hBranchBoundaryChart_quotient K i j hj).choose.hom ≫
    pullback.snd (j₀ K i) (rayBoundaryInclusion K 0) ≫ s.val

set_option backward.isDefEq.respectTransparency false in
theorem exceptionalBoundaryLiftChart_comp :
    exceptionalBoundaryLiftChart K i j hj s ≫ p K =
      Spec.map (CommRingCat.ofHom (boundaryGroundRestriction K i j).toRingHom) ≫ j₀ K i := by
  let h := hBranchBoundaryChart_quotient K i j hj
  let r := h.choose.hom
  have hr := h.choose_spec
  change (r ≫ pullback.snd (j₀ K i) (rayBoundaryInclusion K 0) ≫ s.val) ≫ p K = _
  rw [Category.assoc, Category.assoc, s.property, ← pullback.condition, ← Category.assoc, hr] <;> rfl

private theorem chart_target : (⊤ : (Spec (CommRingCat.of (R K i))).Opens) ≤ (j₀ K i) ⁻¹ᵁ U K i := by
  letI : IsOpenImmersion (j₀ K i) := maximalChartInclusion_isOpenImmersion K i
  exact ((j₀ K i).preimage_image_eq ⊤).ge

set_option backward.isDefEq.respectTransparency false in
private theorem liftChart_target : ⊤ ≤ (exceptionalBoundaryLiftChart K i j hj s) ⁻¹ᵁ V K i := by
  rw [show V K i = p K ⁻¹ᵁ U K i from rfl, ← Scheme.Hom.comp_preimage,
    exceptionalBoundaryLiftChart_comp K i j hj s, Scheme.Hom.comp_preimage]
  simpa using (Spec.map (CommRingCat.ofHom (boundaryGroundRestriction K i j).toRingHom)).preimage_mono
    (chart_target K i)

set_option backward.isDefEq.respectTransparency false in
private theorem liftChart_ground :
    exceptionalBoundaryLiftChart K i j hj s ≫ (p K ≫ f K) =
      Spec.map (CommRingCat.ofHom (algebraMap K (Q K j))) := by
  rw [← Category.assoc, exceptionalBoundaryLiftChart_comp K i j hj s, Category.assoc,
    maximalChartInclusion_comp_structureMap]
  exact specMap_comp_affineGround K (boundaryGroundRestriction K i j)

/-- Evaluate an actual affine section of the normalization on the
chosen lifted boundary chart. -/
def exceptionalBoundarySectionEvaluation :
    (schemeSectionsOver K (p K ≫ f K)).obj (op (V K i)) →ₐ[K] Q K j :=
  schemeAffineSectionEvaluation K (p K ≫ f K) (exceptionalBoundaryLiftChart K i j hj s) _
    (liftChart_target K i j hj s) (liftChart_ground K i j hj s)

set_option maxHeartbeats 5100000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exceptionalBoundarySectionEvaluation_base (r : R K i) :
    exceptionalBoundarySectionEvaluation K i j hj s
      ((p K).app (U K i) ((affineChartCoordinates (j₀ K i)).hom r)) =
    boundaryGroundRestriction K i j r := by
  let q := exceptionalBoundaryLiftChart K i j hj s
  let W := U K i
  let x := (affineChartCoordinates (j₀ K i)).hom r
  letI : IsOpenImmersion (j₀ K i) := maximalChartInclusion_isOpenImmersion K i
  have hq := liftChart_target K i j hj s
  have hq' : ⊤ ≤ (q ≫ p K) ⁻¹ᵁ W := by simpa only [Scheme.Hom.comp_preimage] using hq
  have hG := liftChart_ground K i j hj s
  have hG' : (q ≫ p K) ≫ f K = Spec.map (CommRingCat.ofHom (algebraMap K (Q K j))) :=
    (Category.assoc q (p K) (f K)).trans hG
  have hChart : j₀ K i ≫ f K = Spec.map (CommRingCat.ofHom (algebraMap K (R K i))) :=
    maximalChartInclusion_comp_structureMap K i
  let evalQ := schemeAffineSectionEvaluation K (f K) (q ≫ p K) W hq' hG'
  let evalR := schemeAffineSectionEvaluation K (f K) (j₀ K i) W (chart_target K i) hChart
  have hEq : evalQ.comp ((schemeSectionsOver K (f K)).map (homOfLE (le_rfl : W ≤ W)).op).hom =
      (boundaryGroundRestriction K i j).comp evalR :=
    schemeAffineSectionEvaluation_comp_restrict K (f K) (j₀ K i) (q ≫ p K)
      (boundaryGroundRestriction K i j) (exceptionalBoundaryLiftChart_comp K i j hj s).symm
      le_rfl (chart_target K i) hq' hChart hG'
  have hId : (homOfLE (le_rfl : W ≤ W)).op = 𝟙 (op W) := Subsingleton.elim _ _
  rw [hId, (schemeSectionsOver K (f K)).map_id] at hEq
  have hE : evalQ x = boundaryGroundRestriction K i j (evalR x) := DFunLike.congr_fun hEq x
  calc
    _ = evalQ x := schemeAffineSectionEvaluation_app K (f K) (p K) q W hq hq' hG hG' x
    _ = _ := hE.trans (congrArg (boundaryGroundRestriction K i j)
      (schemeAffineSectionEvaluation_chart K (f K) (j₀ K i) (chart_target K i) hChart r))

/-- The algebra evaluation in branch coordinates for an actual
geometric lift of the boundary. -/
def exceptionalBoundaryBranchEvaluation {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    BranchAlgebra (b K i) →ₐ[K] Q K j :=
  (exceptionalBoundarySectionEvaluation K i j hj s).comp
    (normalizationFaceSectionAlgEquiv K i (maximalFace i) Finset.Subset.rfl hζ).symm.toAlgHom

set_option maxHeartbeats 4800000 in
set_option backward.isDefEq.respectTransparency false in
theorem exceptionalBoundaryBranchEvaluation_constants {ζ : (toricScheme K).functionField}
    (hζ : IsPrimitiveRoot ζ 3) (l : Fin 4) :
    exceptionalBoundaryBranchEvaluation K i j hj s hζ (algebraMap (R K i) (BranchAlgebra (b K i)) (b K i l)) =
      1 := by
  let E := normalizationFaceSectionEquiv K i (maximalFace i) Finset.Subset.rfl hζ
  let r := b K i l
  let x := (affineChartCoordinates (j₀ K i)).hom r
  have hPull : E ((p K).app (U K i) x) = algebraMap (R K i) (BranchAlgebra (b K i)) r :=
    normalizationFaceSectionEquiv_pullback K i (maximalFace i) Finset.Subset.rfl hζ r
  change exceptionalBoundarySectionEvaluation K i j hj s
    (E.symm (algebraMap (R K i) (BranchAlgebra (b K i)) r)) = 1
  rw [← hPull, E.symm_apply_apply, exceptionalBoundarySectionEvaluation_base K i j hj s r]
  change hBranchBoundaryRestriction K i j (restrictChartRing K Finset.Subset.rfl (hBranchChartSections K i l)) = 1
  rw [restrictChartRing_id, AlgHom.id_apply]
  exact hBranchBoundaryRestriction_eq_one K i j hj l

set_option maxHeartbeats 6900000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the global boundary lift is fixed, its branch-algebra
evaluation is fixed under the actual deck action on the affine chart. -/
theorem exceptionalBoundaryBranchEvaluation_fixed {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (g : CoverCharacter)
    (hFix : exceptionalBoundaryDeckAction K (hξ.map_of_injective (hBranchGroundFieldMap K).injective) g s = s)
    (x : BranchAlgebra (b K i)) :
    let hζ := hξ.map_of_injective (hBranchGroundFieldMap K).injective
    exceptionalBoundaryBranchEvaluation K i j hj s hζ (branchAlgebraCharacterAction (b K i) hξ g x) =
      exceptionalBoundaryBranchEvaluation K i j hj s hζ x := by
  let hζ := hξ.map_of_injective (hBranchGroundFieldMap K).injective
  let σ := ((hBranchKummerGaloisEquiv K hζ).symm g).toMul
  let D := hBranchCoverDeckIso K hζ g
  let q := exceptionalBoundaryLiftChart K i j hj s
  let U₀ := U K i
  let V₀ := V K i
  let E := normalizationFaceSectionAlgEquiv K i (maximalFace i) Finset.Subset.rfl hζ
  let χ := branchAlgebraCharacterAction (b K i) hξ g
  let ev := exceptionalBoundaryBranchEvaluation K i j hj s hζ
  have hS : s.val ≫ D.hom = s.val := congrArg Subtype.val hFix
  have hq : q ≫ D.hom = q := by
    change ((hBranchBoundaryChart_quotient K i j hj).choose.hom ≫
      pullback.snd (j₀ K i) (rayBoundaryInclusion K 0) ≫ s.val) ≫ D.hom = _
    rw [Category.assoc, Category.assoc, hS] <;> rfl
  have hV : V₀ ≤ D.hom ⁻¹ᵁ V₀ := by
    change p K ⁻¹ᵁ U₀ ≤ D.hom ⁻¹ᵁ (p K ⁻¹ᵁ U₀)
    rw [← Scheme.Hom.comp_preimage, hBranchCoverDeckIso_over_base K hζ g]
  have hEval (z : Γ(Z K, V₀)) :
      exceptionalBoundarySectionEvaluation K i j hj s
        (normalizationSectionDeck (X K) (KummerField (hBranchRatio K)) σ U₀ z) =
      exceptionalBoundarySectionEvaluation K i j hj s z := by
    change schemeAffineSectionEvaluation K (p K ≫ f K) q V₀ (liftChart_target K i j hj s)
        (liftChart_ground K i j hj s) (D.hom.appLE V₀ V₀ hV z) =
      schemeAffineSectionEvaluation K (p K ≫ f K) q V₀ (liftChart_target K i j hj s)
        (liftChart_ground K i j hj s) z
    exact schemeAffineSectionEvaluation_fixed K (p K ≫ f K) D.hom q hq V₀ hV
      (liftChart_target K i j hj s) (liftChart_ground K i j hj s) z
  have hEv : ev.comp (χ.restrictScalars K) = ev := by
    apply branchAlgebraAlgHom_ext_basis (b K i)
    intro a r
    let y := branchBasis (b K i) a r
    have hAct : E (normalizationSectionDeck (X K) (KummerField (hBranchRatio K)) σ U₀ (E.symm y)) = χ y :=
      (normalizationFaceSectionDeck_basis K i (maximalFace i) Finset.Subset.rfl hξ g a r).trans
        (branchAlgebraCharacterAction_basis (b K i) hξ g a r).symm
    change ev (χ y) = ev y
    rw [← hAct]
    change exceptionalBoundarySectionEvaluation K i j hj s
      (E.symm (E (normalizationSectionDeck (X K) (KummerField (hBranchRatio K)) σ U₀ (E.symm y)))) =
      exceptionalBoundarySectionEvaluation K i j hj s (E.symm y)
    rw [E.symm_apply_apply]
    exact hEval (E.symm y)
  exact DFunLike.congr_fun hEv x

end

end Uniruledness.AbelianCover
