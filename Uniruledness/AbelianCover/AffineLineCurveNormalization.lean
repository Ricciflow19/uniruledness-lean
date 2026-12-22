import Uniruledness.AbelianCover.NormalizationBirationalFunctionField
import Uniruledness.AbelianCover.DominantSeparatedMorphismEquality

/-!
# The normalization of a proper integral affine-line compactification
is the geometric projective line
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K]
variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
variable (g : X ⟶ Spec (CommRingCat.of K)) [IsProper g]
variable (i : Spec (CommRingCat.of (Polynomial K)) ⟶ X) [IsOpenImmersion i]

local instance affineLineNormalizationWallIntegral : IsIntegral (wallCurve K 0) := wallCurve_isIntegral K 0
local instance affineLineNormalizationWallChart (e : Fin 2) : IsOpenImmersion (wallAffineChart K 0 e) :=
  wallAffineChart_isOpenImmersion K 0 e

set_option maxRecDepth 5120 in
set_option maxHeartbeats 24000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual normalization of an integral proper scheme containing
an affine line as a nonempty open is the wall projective line. The
isomorphism is over the field and extends that same affine-line chart. -/
theorem affineLineCurve_normalization_projectiveLine
    (hi : i ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K)))) :
    ∃ e : fieldNormalization X X.functionField ≅ wallCurve K 0,
      e.hom ≫ wallStructureMap K 0 = fieldNormalizationMap X X.functionField ≫ g ∧
      wallAffineChart K 0 0 ≫ e.inv ≫ fieldNormalizationMap X X.functionField = i ∧
      (letI : Surjective (fieldNormalizationMap X X.functionField) :=
        ⟨fieldNormalizationMap_surjective X X.functionField⟩
       dominantFunctionFieldMap e.hom (wallRationalParameter K 0 : (wallCurve K 0).functionField) =
         dominantFunctionFieldMap (fieldNormalizationMap X X.functionField)
           (affineChartFunctionFieldMap i Polynomial.X)) := by
  let F := X.functionField
  let N := fieldNormalization X F
  let n := fieldNormalizationMap X F
  let gn := n ≫ g
  letI : IsFinite n := finiteTypeNormalizationMap_finite K g
  letI : Surjective n := ⟨fieldNormalizationMap_surjective X F⟩
  letI : CompactSpace N := QuasiCompact.compactSpace_of_compactSpace n
  letI : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian n
  letI : IsNoetherian N := AlgebraicGeometry.IsNoetherian.mk
  letI : IsProper gn := inferInstance
  have hDim := integralFiniteTypeScheme_coheight_le_one_of_affineLine K g i hi
  have hN := finiteTypeNormalization_coheight_le_one K g hDim
  have hVal := normalIntegralCurve_stalk_valuationRing N hN (finiteTypeNormalization_stalk_normal K g)
  let U := i ''ᵁ ⊤
  let hU : IsAffineOpen U := finiteChartTargetOpen_isAffine i
  letI : Nonempty U := finiteChartTargetOpen_nonempty i
  have hnF := normalizationFunctionFieldMap_bijective X U hU
  let P := Polynomial K
  let t := affineChartFunctionFieldMap i
  let nF := dominantFunctionFieldMap n
  let v := nF (t Polynomial.X)
  have hv : v ≠ 0 := fun h => Polynomial.X_ne_zero
    (affineChartFunctionFieldMap_injective i (nF.hom.injective (h.trans (map_zero _).symm) |>.trans (map_zero _).symm))
  have hti := affineChartFunctionFieldMap_ground K g i
  rw [hi,Spec.preimage_map] at hti
  have htC (a : K) : t (Polynomial.C a) = genericPointGroundMap K g a :=
    DFunLike.congr_fun hti a
  have hnC (a : K) : nF (genericPointGroundMap K g a) = genericPointGroundMap K gn a :=
    DFunLike.congr_fun (dominantFunctionFieldMap_ground K n g) a
  have hPoly : Polynomial.eval₂RingHom (genericPointGroundMap K gn) v = nF.hom.comp t.hom := by
    apply Polynomial.ringHom_ext
    · intro a
      change Polynomial.eval₂ (genericPointGroundMap K gn) v (Polynomial.C a) = nF (t (Polynomial.C a))
      rw [Polynomial.eval₂_C,htC,hnC]
    · simp [v]
  have hTrans : Function.Injective (Polynomial.eval₂RingHom (genericPointGroundMap K gn) v) := by
    rw [hPoly]
    exact nF.hom.injective.comp (affineChartFunctionFieldMap_injective i)
  obtain ⟨p,hDom,hFin,hbase,hparam⟩ := properValuationCurve_finiteRationalWallMap
    K 0 gn v hv hVal hN hTrans
  letI := hDom
  letI := hFin
  let W := wallCurve K 0
  let j := wallAffineChart K 0 0
  let r := affineChartFunctionFieldMap j
  let pF := dominantFunctionFieldMap p
  have hr := affineChartFunctionFieldMap_ground K (wallStructureMap K 0) j
  have hjBase : j ≫ wallStructureMap K 0 = Spec.map (CommRingCat.ofHom (algebraMap K P)) :=
    wallAffineChart_comp_structureMap K 0 0
  rw [hjBase,Spec.preimage_map] at hr
  have hrC (a : K) : r (Polynomial.C a) = genericPointGroundMap K (wallStructureMap K 0) a :=
    DFunLike.congr_fun hr a
  have hpC (a : K) : pF (genericPointGroundMap K (wallStructureMap K 0) a) =
      genericPointGroundMap K gn a := by
    have h := DFunLike.congr_fun (dominantFunctionFieldMap_ground K p (wallStructureMap K 0)) a
    rw [hbase] at h
    exact h
  have hMap : r ≫ pF = t ≫ nF := by
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro a
      change pF (r (Polynomial.C a)) = nF (t (Polynomial.C a))
      rw [hrC,hpC,htC,hnC]
    · exact hparam
  letI : Algebra P F := t.hom.toAlgebra
  letI : IsFractionRing P F := affineChartFunctionFieldMap_isFractionRing i
  have hSurj : Function.Surjective pF := by
    intro y
    obtain ⟨x,hx⟩ := hnF.surjective y
    obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective P x
    refine ⟨r a / r b,?_⟩
    rw [map_div₀]
    change (r ≫ pF) a / (r ≫ pF) b = _
    rw [hMap]
    change nF (t a) / nF (t b) = _
    rw [← map_div₀]
    exact (congrArg nF hab).trans hx
  letI : IsIso p := finiteBirationalWallMap_isIso K 0 p hSurj
  let e := asIso p
  refine ⟨e,hbase,?_,hparam⟩
  let k := e.inv ≫ n
  have hk : k ≫ g = wallStructureMap K 0 := by
    change e.inv ≫ gn = _
    rw [← hbase]
    change e.inv ≫ e.hom ≫ wallStructureMap K 0 = _
    exact e.inv_hom_id_assoc _
  have hji : j ≫ k ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K P)) := by
    rw [hk]
    exact hjBase
  let q : Spec N.functionField ⟶ Spec (CommRingCat.of P) := Spec.map (t ≫ nF)
  have hqInjective : Function.Injective (t ≫ nF) :=
    nF.hom.injective.comp (affineChartFunctionFieldMap_injective i)
  letI : IsDominant q := (isDominant_iff _).mpr (by
    change DenseRange (PrimeSpectrum.comap (t ≫ nF).hom)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp hqInjective]
    exact bot_le)
  have hqi : q ≫ i = N.fromSpecStalk (genericPoint N) ≫ n := by
    change Spec.map (t ≫ nF) ≫ i = _
    rw [Spec.map_comp,Category.assoc,affineChartFunctionFieldMap_fromSpec,dominantFunctionFieldMap_fromSpec]
  have hqj : q ≫ j = N.fromSpecStalk (genericPoint N) ≫ p := by
    change Spec.map (t ≫ nF) ≫ j = _
    rw [← hMap,Spec.map_comp,Category.assoc,affineChartFunctionFieldMap_fromSpec,dominantFunctionFieldMap_fromSpec]
  change j ≫ k = i
  apply separatedMorphism_eq_of_dominant_comp _ g _ _ hji hi q
  rw [← Category.assoc,hqj,hqi]
  change (N.fromSpecStalk (genericPoint N) ≫ p) ≫ e.inv ≫ n = _
  rw [Category.assoc]
  change N.fromSpecStalk (genericPoint N) ≫ e.hom ≫ e.inv ≫ n = _
  rw [e.hom_inv_id_assoc]

end

end Uniruledness.AbelianCover
