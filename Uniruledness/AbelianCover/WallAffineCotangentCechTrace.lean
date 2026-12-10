import Uniruledness.AbelianCover.CotangentCechUnitTransitions
import Uniruledness.AbelianCover.SchemeAffineSectionEvaluationFunctoriality
import Uniruledness.AbelianCover.ToricWallChernTrace
import Uniruledness.AppendixA.WallCurveProper

/-!
# Laurent trace on the actual two-chart cotangent complex of a wall
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] (w : WallIndex)

local instance wallAffineCechChart_immersion (e : Fin 2) : IsOpenImmersion (wallAffineChart K w e) :=
  wallAffineChart_isOpenImmersion K w e

/-- The two affine opens of the wall curve, in the chosen wall coordinates. -/
def wallAffineCechOpen (e : Fin 2) : (wallCurve K w).Opens :=
  (wallAffineChart K w e).opensRange

theorem wallAffineCechOpen_isAffine (e : Fin 2) : IsAffineOpen (wallAffineCechOpen K w e) :=
  isAffineOpen_opensRange (wallAffineChart K w e)

theorem wallAffineCechOpen_iSup : iSup (wallAffineCechOpen K w) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨i, y, rfl⟩ := wallAffineCharts_jointlySurjective K w x
  apply TopologicalSpace.Opens.mem_iSup.mpr
  refine ⟨i, ?_⟩
  change wallAffineChart K w i y ∈ Set.range (wallAffineChart K w i)
  exact ⟨y, rfl⟩

private abbrev A := schemeSectionsOver K (wallStructureMap K w)
private abbrev P := schemeCotangentPresheaf K (wallStructureMap K w)
private abbrev pair := ({0, 1} : Finset (Fin 2))
private abbrev overlap := pair.inf (wallAffineCechOpen K w)

private theorem mem_pair (e : Fin 2) : e ∈ pair := by fin_cases e <;> simp [pair]

private theorem wallChart_target (e : Fin 2) :
    ⊤ ≤ (wallAffineChart K w e) ⁻¹ᵁ (({e} : Finset (Fin 2)).inf (wallAffineCechOpen K w)) := by
  rw [Finset.inf_singleton]
  intro x _
  change wallAffineChart K w e x ∈ Set.range (wallAffineChart K w e)
  exact ⟨x, rfl⟩

private theorem wallLaurent_target :
    ⊤ ≤ wallLaurentCurveMap K w ⁻¹ᵁ overlap K w := by
  have h (e : Fin 2) : ⊤ ≤ wallLaurentCurveMap K w ⁻¹ᵁ wallAffineCechOpen K w e := by
    intro x _
    change wallLaurentCurveMap K w x ∈ Set.range (wallAffineChart K w e)
    have hx := congrArg (fun g : Spec (CommRingCat.of (LaurentPolynomial K)) ⟶ wallCurve K w => g x)
      (wallLaurentProjection_comp_affineChart K w e)
    exact ⟨wallLaurentProjection K e x, hx⟩
  rw [show overlap K w = wallAffineCechOpen K w 0 ⊓ wallAffineCechOpen K w 1 by simp [overlap, pair],
    Scheme.Hom.preimage_inf]
  exact le_inf (h 0) (h 1)

set_option backward.isDefEq.respectTransparency false in
private theorem wallLaurent_ground :
    wallLaurentCurveMap K w ≫ wallStructureMap K w =
      Spec.map (CommRingCat.ofHom (algebraMap K (LaurentPolynomial K))) := by
  have h : wallAffineChart K w 0 ≫ wallStructureMap K w =
      Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) := wallAffineChart_comp_structureMap K w 0
  rw [← wallLaurentProjection_comp_affineChart K w 0, Category.assoc, h, wallLaurentProjection_eq_specMap]
  exact specMap_comp_affineGround K (wallLaurentAffineEvaluation K 0)

private def wallAffineCechEvaluation (e : Fin 2) :
    (A K w).obj (op (({e} : Finset (Fin 2)).inf (wallAffineCechOpen K w))) →ₐ[K] Polynomial K :=
  schemeAffineSectionEvaluation K (wallStructureMap K w) (wallAffineChart K w e) _
    (wallChart_target K w e) (wallAffineChart_comp_structureMap K w e)

/-- Evaluate the section algebra on the Laurent chart of the wall. -/
def wallLaurentCechEvaluation : (A K w).obj (op (overlap K w)) →ₐ[K] LaurentPolynomial K :=
  schemeAffineSectionEvaluation K (wallStructureMap K w) (wallLaurentCurveMap K w) _
    (wallLaurent_target K w) (wallLaurent_ground K w)

theorem wallLaurentCechEvaluation_apply (a : Γ(wallCurve K w, overlap K w)) :
    wallLaurentCechEvaluation K w a =
      (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial K))).hom
        ((wallLaurentCurveMap K w).appLE (overlap K w) ⊤ (wallLaurent_target K w) a) :=
  rfl

local instance wallLaurentCechImmersion : IsOpenImmersion (wallLaurentCurveMap K w) := by
  letI : IsOpenImmersion (wallLaurentLeft K) := wallLaurentLeft_isOpenImmersion K
  unfold wallLaurentCurveMap
  infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem wallLaurentCurveMap_opensRange_eq :
    (wallLaurentCurveMap K w).opensRange = overlap K w := by
  let a := wallAffineChart K w 0
  let b := wallAffineChart K w 1
  let e := wallLaurentPullbackIso K w
  have h : e.hom ≫ (pullback.fst a b ≫ a) = wallLaurentCurveMap K w := by
    rw [← Category.assoc]
    exact congrArg (· ≫ a) (wallLaurentPullbackIso_hom_fst K w)
  apply TopologicalSpace.Opens.ext
  change Set.range (wallLaurentCurveMap K w) = (overlap K w : Set (wallCurve K w))
  calc
    _ = Set.range (e.hom ≫ (pullback.fst a b ≫ a)) :=
      congrArg (fun f : Spec (CommRingCat.of (LaurentPolynomial K)) ⟶ wallCurve K w => Set.range f) h.symm
    _ = Set.range (pullback.fst a b ≫ a) :=
      congrArg (fun U : (wallCurve K w).Opens => (U : Set (wallCurve K w)))
        (Scheme.Hom.opensRange_comp_of_isIso e.hom (pullback.fst a b ≫ a))
    _ = Set.range a ∩ Set.range b := IsOpenImmersion.range_pullback_to_base_of_left a b
    _ = _ := by
      rw [show overlap K w = wallAffineCechOpen K w 0 ⊓ wallAffineCechOpen K w 1 by simp [overlap, pair]] <;> rfl

set_option maxHeartbeats 4900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Laurent evaluation is the coordinate isomorphism of the
actual intersection of the two wall opens. -/
theorem wallLaurentCechEvaluation_bijective : Function.Bijective (wallLaurentCechEvaluation K w) := by
  let q := wallLaurentCurveMap K w
  have hU : overlap K w = q ''ᵁ (⊤ : (Spec (CommRingCat.of (LaurentPolynomial K))).Opens) :=
    (wallLaurentCurveMap_opensRange_eq K w).symm.trans q.image_top_eq_opensRange.symm
  have hEval (U : (wallCurve K w).Opens) (h : U = q ''ᵁ ⊤) (hTop : ⊤ ≤ q ⁻¹ᵁ U) :
      Function.Bijective (schemeAffineSectionEvaluation K (wallStructureMap K w) q U hTop
        (wallLaurent_ground K w)) := by
    subst U
    let e := affineChartCoordinates q
    let E := schemeAffineSectionEvaluation K (wallStructureMap K w) q (q ''ᵁ ⊤) hTop
      (wallLaurent_ground K w)
    have hComp (x : LaurentPolynomial K) : E (e.hom x) = x :=
      schemeAffineSectionEvaluation_chart K (wallStructureMap K w) q hTop (wallLaurent_ground K w) x
    have hs := (ConcreteCategory.bijective_of_isIso e.hom).surjective
    refine ⟨?_, fun x => ⟨e.hom x, hComp x⟩⟩
    intro x y hxy
    obtain ⟨a, rfl⟩ := hs x
    obtain ⟨b, rfl⟩ := hs y
    exact congrArg e.hom ((hComp a).symm.trans (hxy.trans (hComp b)))
  exact hEval _ hU (wallLaurent_target K w)

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem wallLaurentCechEvaluation_restrict (e : Fin 2) :
    let h : overlap K w ≤ ({e} : Finset (Fin 2)).inf (wallAffineCechOpen K w) :=
      Finset.le_inf fun _ hi => Finset.inf_le (Finset.singleton_subset_iff.mpr (mem_pair e) hi)
    (wallLaurentCechEvaluation K w).comp ((A K w).map (homOfLE h).op).hom =
      (wallLaurentAffineEvaluation K e).comp (wallAffineCechEvaluation K w e) := by
  intro h
  have hComp : Spec.map (CommRingCat.ofHom (wallLaurentAffineEvaluation K e).toRingHom) ≫
      wallAffineChart K w e = wallLaurentCurveMap K w := by
    rw [show CommRingCat.ofHom (wallLaurentAffineEvaluation K e).toRingHom = wallLaurentProjectionRingHom K e
      from by fin_cases e <;> rfl, ← wallLaurentProjection_eq_specMap]
    exact wallLaurentProjection_comp_affineChart K w e
  exact schemeAffineSectionEvaluation_comp_restrict K (wallStructureMap K w) (wallAffineChart K w e)
    (wallLaurentCurveMap K w) (wallLaurentAffineEvaluation K e) hComp h _ _ _ _

private def wallAffineCechTraceOnCochains :
    ModulePresheafCechOne (P K w) (wallAffineCechOpen K w) →ₗ[K] K where
  toFun x := wallLaurentCotangentTrace K (cotangentOfAlgHom (wallLaurentCechEvaluation K w) (x 0 1))
  map_add' x y := by
    let F := (wallLaurentCotangentTrace K).comp (cotangentOfAlgHom (wallLaurentCechEvaluation K w))
    exact F.map_add (x 0 1) (y 0 1)
  map_smul' a x := by
    let F := (wallLaurentCotangentTrace K).comp (cotangentOfAlgHom (wallLaurentCechEvaluation K w))
    exact F.map_smul a (x 0 1)

set_option maxHeartbeats 5200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem wallAffineCechTrace_restriction (e : Fin 2)
    (x : ModulePresheafCechSection (P K w) (wallAffineCechOpen K w) {e}) :
    wallLaurentCotangentTrace K (cotangentOfAlgHom (wallLaurentCechEvaluation K w)
      (modulePresheafCechRes (P K w) (wallAffineCechOpen K w)
        (Finset.singleton_subset_iff.mpr (mem_pair e)) x)) = 0 := by
  let h : overlap K w ≤ ({e} : Finset (Fin 2)).inf (wallAffineCechOpen K w) :=
    Finset.le_inf fun _ hi => Finset.inf_le (Finset.singleton_subset_iff.mpr (mem_pair e) hi)
  let r := ((A K w).map (homOfLE h).op).hom
  let q := wallLaurentCechEvaluation K w
  let a := wallLaurentAffineEvaluation K e
  let b := wallAffineCechEvaluation K w e
  have hAlg : q.comp r = a.comp b := wallLaurentCechEvaluation_restrict K w e
  have hMap := (cotangentOfAlgHom_comp r q).symm.trans
    ((congrArg cotangentOfAlgHom hAlg).trans (cotangentOfAlgHom_comp b a))
  change wallLaurentCotangentTrace K (cotangentOfAlgHom q (cotangentOfAlgHom r x)) = 0
  exact (congrArg (wallLaurentCotangentTrace K) (DFunLike.congr_fun hMap x)).trans
    (wallLaurentAffineEvaluation_trace_zero K e (cotangentOfAlgHom b x))

set_option maxHeartbeats 4900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem wallAffineCechTrace_coboundary
    (z : ModulePresheafCechZero (P K w) (wallAffineCechOpen K w)) :
    wallAffineCechTraceOnCochains K w
      (modulePresheafCechDifferentialZero (P K w) (wallAffineCechOpen K w) z) = 0 := by
  let q := wallLaurentCechEvaluation K w
  let r (e : Fin 2) := modulePresheafCechRes (P K w) (wallAffineCechOpen K w)
    (Finset.singleton_subset_iff.mpr (mem_pair e))
  change wallLaurentCotangentTrace K (cotangentOfAlgHom q (r 1 (z 1) - r 0 (z 0))) = 0
  rw [map_sub, map_sub]
  exact sub_eq_zero.mpr
    ((wallAffineCechTrace_restriction K w 1 (z 1)).trans (wallAffineCechTrace_restriction K w 0 (z 0)).symm)

/-- Laurent evaluation gives a functional on the first cotangent Čech
group of the actual wall curve. -/
def wallAffineCotangentCechTrace :
    ModulePresheafCechHOne (P K w) (wallAffineCechOpen K w) →ₗ[K] K :=
  (cechOneBoundaries (modulePresheafCechDifferentialZero (P K w) (wallAffineCechOpen K w))
    (modulePresheafCechDifferentialOne (P K w) (wallAffineCechOpen K w))
    (modulePresheafCech_square (P K w) (wallAffineCechOpen K w))).range.liftQ
      ((wallAffineCechTraceOnCochains K w).domRestrict
        (modulePresheafCechDifferentialOne (P K w) (wallAffineCechOpen K w)).ker) (by
          rintro _ ⟨x, rfl⟩
          exact LinearMap.mem_ker.mpr (wallAffineCechTrace_coboundary K w x))

set_option backward.isDefEq.respectTransparency false in
theorem wallAffineCotangentCechTrace_unitClass (d : CechUnitTransitions (A K w) (wallAffineCechOpen K w)) :
    wallAffineCotangentCechTrace K w (cotangentCechUnitClass _ _ d) =
      wallLaurentCotangentTrace K (unitDLog K (Units.map
        (wallLaurentCechEvaluation K w).toMonoidHom (d.unit 0 1))) := by
  change wallLaurentCotangentTrace K (cotangentOfAlgHom _ (unitDLog K (d.unit 0 1))) = _
  exact congrArg (wallLaurentCotangentTrace K) (cotangentOfAlgHom_unitDLog K _ _)

end

end Uniruledness.AbelianCover
