import Uniruledness.AbelianCover.BranchAlgebraTensor
import Uniruledness.AbelianCover.ExplicitToricNormalizationCharacterCharts
import Uniruledness.AbelianCover.NormalizationBoundaryBaseChange

/-!
# The fiber algebras of the degree-27 normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct Uniruledness.AppendixA

universe u

noncomputable section

variable {R F : Type u} [CommRing R] [Field F]

set_option maxHeartbeats 6100000 in
set_option backward.isDefEq.respectTransparency false in
/-- A field-valued fiber of the branch algebra is the algebra of the
four specialized branch equations, with its structural map to that field. -/
theorem branchAlgebra_specFiber (q : R →+* F) (s : Fin 4 → R) :
    ∃ e : pullback (Spec.map (CommRingCat.ofHom q))
        (Spec.map (CommRingCat.ofHom (algebraMap R (BranchAlgebra s)))) ≅
          Spec (CommRingCat.of (BranchAlgebra (q ∘ s))),
      e.inv ≫ pullback.fst _ _ =
        Spec.map (CommRingCat.ofHom (algebraMap F (BranchAlgebra (q ∘ s)))) := by
  letI : Algebra R F := q.toAlgebra
  let T := BranchAlgebra s
  let A := BranchAlgebra (q ∘ s)
  let E := branchAlgebraTensorEquiv q s
  let e := pullbackSpecIso R F T ≪≫ Scheme.Spec.mapIso E.toRingEquiv.toCommRingCatIso.symm.op
  refine ⟨e, ?_⟩
  simp only [e, Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv, Iso.symm_hom, Category.assoc,
    Scheme.Spec_map, pullbackSpecIso_inv_fst']
  change Spec.map (CommRingCat.ofHom E.toRingHom) ≫ (pullbackSpecIso R F T).inv ≫
    pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R F)))
      (Spec.map (CommRingCat.ofHom (algebraMap R T))) = _
  rw [pullbackSpecIso_inv_fst', ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext E.commutes

variable (K : Type u) [Field K] [CharZero K]

local instance explicitAffineFiberIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance explicitAffineFiberChartImmersion (i : MaximalChart) :
    IsOpenImmersion (maximalChartInclusion K i) := maximalChartInclusion_isOpenImmersion K i

variable [CharZero (toricScheme K).functionField]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Over a point specified in any of the eight toric charts, the actual
normalization fiber is affine with a 27-dimensional coordinate algebra. -/
theorem hBranchNormalization_affineFiber (i : MaximalChart)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3)
    (q : ChartRing K (chartFacets i) →+* F) :
    let S := Spec (CommRingCat.of F)
    let f := Spec.map (CommRingCat.ofHom q) ≫ maximalChartInclusion K i
    let p := toricKummerCoverMap K (hBranchRatio K)
    ∃ e : pullback f p ≅ Spec (CommRingCat.of (BranchAlgebra (q ∘ hBranchChartSections K i))),
      e.inv ≫ pullback.fst f p =
        Spec.map (CommRingCat.ofHom (algebraMap F (BranchAlgebra (q ∘ hBranchChartSections K i)))) ∧
      Module.finrank F (BranchAlgebra (q ∘ hBranchChartSections K i)) = 27 := by
  let s := hBranchChartSections K i
  let p := toricKummerCoverMap K (hBranchRatio K)
  let f := maximalChartInclusion K i
  letI : IsAffine (faceScheme K (chartFacets i)) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (ChartRing K (chartFacets i)))))
  let U := f ''ᵁ ⊤
  have hU : IsAffineOpen U := by
    change IsAffineOpen (f ''ᵁ ⊤)
    rw [f.image_top_eq_opensRange]
    exact isAffineOpen_opensRange f
  let a := affineChartCoordinates f
  let v := Spec.map (CommRingCat.ofHom q)
  let v' := Spec.map (a.inv ≫ CommRingCat.ofHom q)
  let r := Spec.map (CommRingCat.ofHom (algebraMap (ChartRing K (chartFacets i)) (BranchAlgebra s)))
  let p' := (p ∣_ U) ≫ hU.isoSpec.hom
  let w := Scheme.Spec.mapIso a.op
  obtain ⟨j, hj⟩ := hBranchNormalization_has_characterChart K i hζ
  have hj' : j.hom ≫ r = p' ≫ w.hom := by
    apply (cancel_mono f).mp
    change j.hom ≫ r ≫ f = p' ≫ Spec.map a.hom ≫ f
    rw [affineChartCoordinates_fromSpec f hU]
    simpa only [p', Category.assoc, IsAffineOpen.fromSpec, hU.isoSpec.hom_inv_id_assoc] using hj
  have hv : v' ≫ w.hom = v := by
    change Spec.map (a.inv ≫ CommRingCat.ofHom q) ≫ Spec.map a.hom = _
    rw [← Spec.map_comp, a.hom_inv_id_assoc]
  have hSquare : IsPullback (pullback.fst v' p') (pullback.snd v' p' ≫ j.hom) v r :=
    (IsPullback.of_hasPullback v' p').of_iso (Iso.refl _) (Iso.refl _) j w
      (by simp) (by simp) (by first | exact hv | exact hv.symm | simpa using hv)
      (by first | exact hj' | exact hj'.symm | simpa using hj')
  obtain ⟨b, hb⟩ := affineNormalizationChart_baseChange f p (CommRingCat.ofHom q) hU
  obtain ⟨c, hc⟩ := branchAlgebra_specFiber q s
  refine ⟨b.symm ≪≫ hSquare.isoPullback ≪≫ c, ?_, branchAlgebra_finrank _⟩
  change c.inv ≫ hSquare.isoPullback.inv ≫ b.hom ≫ pullback.fst (v ≫ f) p = _
  let H := hSquare.isoPullback
  have hFst : H.hom ≫ pullback.fst v r = pullback.fst v' p' :=
    hSquare.isoPullback_hom_fst
  have hInv : H.inv ≫ pullback.fst v' p' = pullback.fst v r := by
    rw [← hFst, H.inv_hom_id_assoc]
  rw [hb, hInv]
  exact hc

end

end Uniruledness.AbelianCover
