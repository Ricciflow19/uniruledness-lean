import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Standard affine charts of a polynomial projective spectrum
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

noncomputable section

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {I : Type u} [DecidableEq I] (R : Type u) [CommRing R] (i : I)

private abbrev G := MvPolynomial.homogeneousSubmodule I R
private abbrev P := MvPolynomial {j : I // j ≠ i} R
private abbrev A := MvPolynomial I R
private abbrev t : A (I := I) R := MvPolynomial.X i

/-- The degree-zero coordinate ring of the standard open at a variable. -/
abbrev ProjectiveCoordinateRing := Away (G (I := I) R) (t R i)

/-- The ratio of a homogeneous coordinate to the chosen chart coordinate. -/
def projectiveCoordinateRatio (j : I) : ProjectiveCoordinateRing R i :=
  Away.mk (G (I := I) R) (MvPolynomial.isHomogeneous_X _ _) 1 (MvPolynomial.X j)
    (MvPolynomial.isHomogeneous_X _ _)

private def coefficientZero : R →+* G (I := I) R 0 where
  toFun r := ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ _⟩
  map_one' := Subtype.ext (map_one MvPolynomial.C)
  map_mul' a b := Subtype.ext (map_mul MvPolynomial.C a b)
  map_zero' := Subtype.ext (map_zero MvPolynomial.C)
  map_add' a b := Subtype.ext (map_add MvPolynomial.C a b)

/-- The inclusion of the coefficient ring into the chart. -/
def projectiveCoordinateConstant : R →+* ProjectiveCoordinateRing R i :=
  (fromZeroRingHom (G (I := I) R) _).comp (coefficientZero R)

private def toChart : P R i →+* ProjectiveCoordinateRing R i :=
  MvPolynomial.eval₂Hom (projectiveCoordinateConstant R i) (fun j => projectiveCoordinateRatio R i j)

/-- A homogeneous coordinate in the affine chart is one at the denominator
and a free coordinate at the other indices. -/
def projectiveCoordinateAffineValue (j : I) : P R i :=
  if h : j = i then 1 else MvPolynomial.X ⟨j, h⟩

private def dehom : A (I := I) R →+* P R i :=
  (MvPolynomial.aeval (projectiveCoordinateAffineValue R i)).toRingHom

private theorem dehom_coordinate : dehom R i (t R i) = 1 := by
  change MvPolynomial.aeval (projectiveCoordinateAffineValue R i) (MvPolynomial.X i) = 1
  simp [projectiveCoordinateAffineValue]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A homogeneous polynomial in the standard chart is its
dehomogenization divided by the corresponding power of the coordinate. -/
theorem projectiveCoordinate_dehomogenize (n : ℕ) (q : A (I := I) R) (hq : q.IsHomogeneous n) :
    toChart R i (dehom R i q) =
      Away.mk (G (I := I) R) (MvPolynomial.isHomogeneous_X _ _) n q (by simpa using hq) := by
  let W := ProjectiveCoordinateRing R i
  let D := Localization.Away (t R i)
  let m : W →+* D := algebraMap W D
  let e : A (I := I) R →+* D := algebraMap (A (I := I) R) D
  let c := e.comp (MvPolynomial.C : R →+* A (I := I) R)
  let z (j : I) := e (MvPolynomial.X j)
  let u : Dˣ := (IsLocalization.Away.algebraMap_isUnit (t R i)).unit
  let v : D := ↑u⁻¹
  have hu : (u : D) = e (t R i) := IsUnit.unit_spec _
  have hv : v * (u : D) = 1 := by
    change (↑u⁻¹ : D) * ↑u = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hPow (n : ℕ) (q : A (I := I) R) (hq : q ∈ G (I := I) R (n • 1)) :
      m (Away.mk (G (I := I) R) (MvPolynomial.isHomogeneous_X _ _) n q hq) * (u : D) ^ n = e q := by
    rw [hu]
    change m (Away.mk (G (I := I) R) (MvPolynomial.isHomogeneous_X _ _) n q hq) *
      (algebraMap (A (I := I) R) D (t R i)) ^ n = e q
    rw [← map_pow]
    change algebraMap W D (Away.mk (G (I := I) R) (MvPolynomial.isHomogeneous_X _ _) n q hq) *
      algebraMap (A (I := I) R) D ((t R i) ^ n) = algebraMap (A (I := I) R) D q
    rw [HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec D _ _
  have hRatio (j : I) : m (projectiveCoordinateRatio R i j) = v * z j := by
    have h := hPow 1 (MvPolynomial.X j) (by simpa using (MvPolynomial.isHomogeneous_X R j))
    rw [pow_one] at h
    calc
      _ = v * (m (projectiveCoordinateRatio R i j) * (u : D)) := by
        rw [mul_comm (m _), ← mul_assoc, hv, one_mul]
      _ = _ := by rw [show m (projectiveCoordinateRatio R i j) * (u : D) = z j from h]
  have hConst (r : R) : m (projectiveCoordinateConstant R i r) = c r := by
    change (algebraMap W D) (algebraMap (G (I := I) R 0) W (coefficientZero R r)) = _
    rw [← IsScalarTower.algebraMap_apply (G (I := I) R 0) W D]
    rfl
  have hEval : m.comp ((toChart R i).comp (dehom R i)) = MvPolynomial.eval₂Hom c (v • z) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change m (toChart R i (dehom R i (MvPolynomial.C r))) = _
      rw [show dehom R i (MvPolynomial.C r) = MvPolynomial.C r from MvPolynomial.aeval_C _ _,
        toChart, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
      exact hConst r
    · intro j
      change m (toChart R i (dehom R i (MvPolynomial.X j))) = _
      rw [show dehom R i (MvPolynomial.X j) = projectiveCoordinateAffineValue R i j from
        MvPolynomial.aeval_X (projectiveCoordinateAffineValue R i) j, MvPolynomial.eval₂Hom_X']
      by_cases h : j = i
      · subst j
        have hi : projectiveCoordinateAffineValue R i i = 1 := by simp [projectiveCoordinateAffineValue]
        rw [hi, map_one, map_one]
        change 1 = v * z i
        calc
          1 = v * (u : D) := hv.symm
          _ = v * z i := congrArg (v * ·) hu
      · simp only [projectiveCoordinateAffineValue, dif_neg h, toChart, MvPolynomial.eval₂Hom_X']
        exact hRatio j
  have hE : e = MvPolynomial.eval₂Hom c z := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact (MvPolynomial.eval₂Hom_C c z r).symm
    · intro j
      exact (MvPolynomial.eval₂Hom_X' c z j).symm
  have hScale : MvPolynomial.eval₂Hom c (v • z) q = v ^ n * e q := by
    have h := (hq.map c).eval_smul v z
    rw [MvPolynomial.eval_map, MvPolynomial.eval_map] at h
    exact h.trans (congrArg (fun x : D => v ^ n * x) (DFunLike.congr_fun hE q).symm)
  apply (show Function.Injective m from HomogeneousLocalization.val_injective _)
  change (m.comp ((toChart R i).comp (dehom R i))) q = _
  rw [hEval, hScale, ← hPow n q (by simpa using hq),
    mul_comm _ ((u : D) ^ n), ← mul_assoc, ← mul_pow, hv, one_pow, one_mul]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Removing the chosen coordinate identifies its standard chart ring
with a polynomial ring in the other coordinates. -/
def projectiveCoordinateRingEquiv : P R i ≃+* ProjectiveCoordinateRing R i := by
  let W := ProjectiveCoordinateRing R i
  let q := dehom R i
  have hq : q (t R i) * (1 : P R i) = 1 := by
    change dehom R i (t R i) * (1 : P R i) = 1
    rw [dehom_coordinate R i, mul_one]
  let g : W →+* P R i :=
    (Localization.awayLift q (t R i) (isUnit_iff_exists_inv.mpr ⟨1, hq⟩)).comp
      (algebraMap W (Localization.Away (t R i)))
  have hEval (a : A (I := I) R) (n : ℕ) (ha : a.IsHomogeneous n) :
      g (toChart R i (q a)) = q a := by
    rw [projectiveCoordinate_dehomogenize R i n a ha]
    simp only [g, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk]
    exact (Localization.awayLift_mk q (t R i) a 1 hq n).trans (by rw [one_pow, mul_one])
  have hInv : g.comp (toChart R i) = RingHom.id (P R i) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have h := hEval (MvPolynomial.C r) 0 (MvPolynomial.isHomogeneous_C I r)
      have hC : q (MvPolynomial.C r) = MvPolynomial.C r := MvPolynomial.aeval_C _ _
      rw [hC] at h
      exact h
    · intro j
      have h := hEval (MvPolynomial.X j.val) 1 (MvPolynomial.isHomogeneous_X R j.val)
      have hX : q (MvPolynomial.X j.val) = MvPolynomial.X j := by
        change MvPolynomial.aeval (projectiveCoordinateAffineValue R i) (MvPolynomial.X j.val) = _
        rw [MvPolynomial.aeval_X, projectiveCoordinateAffineValue, dif_neg j.property]
      rw [hX] at h
      exact h
  refine RingEquiv.ofBijective (toChart R i)
    ⟨(show Function.LeftInverse g (toChart R i) from DFunLike.congr_fun hInv).injective, ?_⟩
  intro b
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (G (I := I) R) (MvPolynomial.isHomogeneous_X _ _) b
  exact ⟨q a, projectiveCoordinate_dehomogenize R i n a (by simpa using ha)⟩

/-- The chart equivalence sends dehomogenization to the homogeneous fraction. -/
theorem projectiveCoordinateRingEquiv_dehomogenize (n : ℕ) (q : A (I := I) R)
    (hq : q.IsHomogeneous n) :
    projectiveCoordinateRingEquiv R i (MvPolynomial.aeval (projectiveCoordinateAffineValue R i) q) =
      Away.mk (G (I := I) R) (MvPolynomial.isHomogeneous_X _ _) n q (by simpa using hq) :=
  projectiveCoordinate_dehomogenize R i n q hq

theorem projectiveCoordinateRingEquiv_X (j : {j : I // j ≠ i}) :
    projectiveCoordinateRingEquiv R i (MvPolynomial.X j) = projectiveCoordinateRatio R i j :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem projectiveCoordinateRingEquiv_C (r : R) :
    projectiveCoordinateRingEquiv R i (MvPolynomial.C r) = projectiveCoordinateConstant R i r :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem projectiveCoordinateRingEquiv_affineValue (j : I) :
    projectiveCoordinateRingEquiv R i (projectiveCoordinateAffineValue R i j) = projectiveCoordinateRatio R i j := by
  have h := projectiveCoordinate_dehomogenize R i 1 (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X R j)
  have hX : dehom R i (MvPolynomial.X j) = projectiveCoordinateAffineValue R i j :=
    MvPolynomial.aeval_X (projectiveCoordinateAffineValue R i) j
  rw [← hX]
  exact h

/-- The projective spectrum of a polynomial ring with its usual grading. -/
def polynomialProjectiveSpace (I : Type u) (R : Type u) [CommRing R] : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule I R)

/-- The structural map is induced by the inclusion of the ground constants. -/
def polynomialProjectiveStructureMap (I : Type u) (R : Type u) [CommRing R] :
    polynomialProjectiveSpace I R ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (G (I := I) R) ≫ Spec.map (CommRingCat.ofHom (coefficientZero R))

/-- The affine-space parametrization of the open where a coordinate is nonzero. -/
def projectiveCoordinateInclusion :
    Spec (CommRingCat.of (P R i)) ⟶ polynomialProjectiveSpace I R :=
  Spec.map (CommRingCat.ofHom (projectiveCoordinateRingEquiv R i).symm.toRingHom) ≫
    Proj.awayι (G (I := I) R) (t R i) (MvPolynomial.isHomogeneous_X _ _) (by decide : 0 < 1)

set_option backward.isDefEq.respectTransparency false in
instance : IsOpenImmersion (projectiveCoordinateInclusion R i) := by
  let E := Scheme.Spec.mapIso (projectiveCoordinateRingEquiv R i).toCommRingCatIso.op
  letI : IsIso E.inv := E.isIso_inv
  let a := Proj.awayι (G (I := I) R) (t R i) (MvPolynomial.isHomogeneous_X _ _) (by decide : 0 < 1)
  letI : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion (Proj.awayι (G (I := I) R)
    (t R i) (MvPolynomial.isHomogeneous_X _ _) (by decide : 0 < 1)))
  exact IsOpenImmersion.comp E.inv a

set_option backward.isDefEq.respectTransparency false in
theorem projectiveCoordinateInclusion_comp_structureMap :
    projectiveCoordinateInclusion R i ≫ polynomialProjectiveStructureMap I R =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* P R i)) := by
  let e := projectiveCoordinateRingEquiv R i
  change (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
    Proj.awayι (G (I := I) R) (t R i) (MvPolynomial.isHomogeneous_X _ _) (by decide : 0 < 1)) ≫
      Proj.toSpecZero (G (I := I) R) ≫ Spec.map (CommRingCat.ofHom (coefficientZero R)) = _
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change e.symm (projectiveCoordinateConstant R i a) = MvPolynomial.C a
  rw [← projectiveCoordinateRingEquiv_C R i a, RingEquiv.symm_apply_apply]

variable (I)

private theorem projectiveVariables_span_irrelevant :
    (HomogeneousIdeal.irrelevant (G (I := I) R)).toIdeal ≤
      Ideal.span (Set.range (MvPolynomial.X : I → A (I := I) R)) := by
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro n hn f hf
  have h : f ∈ MvPolynomial.idealOfVars I R ^ 1 :=
    (MvPolynomial.mem_pow_idealOfVars_iff 1 f).mpr fun d hd => by
      have hD : Finsupp.degree d = n := by
        rw [Finsupp.degree_eq_weight_one]
        exact (show f.IsHomogeneous n from hf) (MvPolynomial.mem_support_iff.mp hd)
      exact hD.symm ▸ hn
  change f ∈ MvPolynomial.idealOfVars I R
  simpa only [pow_one] using h

/-- The standard polynomial charts cover projective space. -/
def polynomialProjectiveOpenCover : (polynomialProjectiveSpace I R).OpenCover where
  I₀ := I
  X i := Spec (CommRingCat.of (P R i))
  f i := projectiveCoordinateInclusion R i
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun i => inferInstance⟩
    let E := (Proj.affineOpenCoverOfIrrelevantLESpan (G (I := I) R)
      (MvPolynomial.X : I → A (I := I) R) (m := fun _ => 1) (MvPolynomial.isHomogeneous_X R)
      (fun _ => by decide) (projectiveVariables_span_irrelevant I R)).openCover
    obtain ⟨i, y, hy⟩ := E.exists_eq x
    change I at i
    let e := Scheme.Spec.mapIso (projectiveCoordinateRingEquiv R i).toCommRingCatIso.op
    refine ⟨i, e.hom y, ?_⟩
    have h : e.hom ≫ projectiveCoordinateInclusion R i = E.f i := by
      change e.hom ≫ e.inv ≫ _ = _
      exact e.hom_inv_id_assoc _
    exact (congrArg (fun f => f y) h).trans hy

private theorem coefficientZero_bijective : Function.Bijective (coefficientZero (I := I) R) := by
  refine ⟨fun a b h => MvPolynomial.C_injective I R (congrArg Subtype.val h), ?_⟩
  intro a
  refine ⟨(a : A (I := I) R).coeff 0, Subtype.ext ?_⟩
  exact (MvPolynomial.homogeneousComponent_zero (φ := (a : A (I := I) R))).symm.trans
    (MvPolynomial.homogeneousComponent_eq_self a.property)

/-- Polynomial projective space on finitely many coordinates is proper over the coefficient ring. -/
theorem polynomialProjectiveStructureMap_isProper [Finite I] :
    IsProper (polynomialProjectiveStructureMap I R) := by
  let g := coefficientZero (I := I) R
  let E := RingEquiv.ofBijective g (coefficientZero_bijective I R)
  let m := algebraMap (G (I := I) R 0) (A (I := I) R)
  have h : m.comp g = algebraMap R (A (I := I) R) := by
    apply RingHom.ext
    intro r
    rfl
  letI : Algebra.FiniteType (G (I := I) R 0) (A (I := I) R) :=
    RingHom.finiteType_algebraMap.mp (RingHom.FiniteType.of_comp_finiteType (f := g) (g := m)
      (h.symm ▸ RingHom.finiteType_algebraMap.mpr inferInstance))
  let D := Scheme.Spec.mapIso E.toCommRingCatIso.op
  change IsProper (Proj.toSpecZero (G (I := I) R) ≫ D.hom)
  infer_instance

variable {I}

set_option backward.isDefEq.respectTransparency false in
theorem projectiveCoordinateInclusion_opensRange :
    (projectiveCoordinateInclusion R i).opensRange = Proj.basicOpen (G (I := I) R) (t R i) := by
  let E := Scheme.Spec.mapIso (projectiveCoordinateRingEquiv R i).toCommRingCatIso.op
  letI : IsIso E.inv := E.isIso_inv
  change (E.inv ≫ Proj.awayι (G (I := I) R) (t R i) (MvPolynomial.isHomogeneous_X _ _)
    (by decide : 0 < 1)).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A second homogeneous coordinate is nonzero on a standard chart
exactly where its affine coordinate value is nonzero. -/
theorem projectiveCoordinateInclusion_preimage (j : I) :
    projectiveCoordinateInclusion R i ⁻¹ᵁ Proj.basicOpen (G (I := I) R) (t R j) =
      PrimeSpectrum.basicOpen (projectiveCoordinateAffineValue R i j) := by
  let e := projectiveCoordinateRingEquiv R i
  have h : Away.isLocalizationElem (MvPolynomial.isHomogeneous_X R i)
      (MvPolynomial.isHomogeneous_X R j) = projectiveCoordinateRatio R i j := by
    apply HomogeneousLocalization.val_injective
    rw [projectiveCoordinateRatio, Away.isLocalizationElem, Away.val_mk, Away.val_mk, pow_one]
  rw [projectiveCoordinateInclusion, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen (𝒜 := G (I := I) R) (MvPolynomial.isHomogeneous_X R i)
      (by decide) (MvPolynomial.isHomogeneous_X R j) (by decide), h]
  change PrimeSpectrum.basicOpen (e.symm (projectiveCoordinateRatio R i j)) = _
  rw [← projectiveCoordinateRingEquiv_affineValue R i j, RingEquiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Every standard chart is dense over a domain. -/
theorem projectiveCoordinateInclusion_isDominant [IsDomain R] :
    IsDominant (projectiveCoordinateInclusion R i) := by
  let η : ProjectiveSpectrum (G (I := I) R) :=
    ⟨⊥, Ideal.isPrime_bot, fun h => MvPolynomial.X_ne_zero i (h
      (HomogeneousIdeal.mem_irrelevant_of_mem (G (I := I) R) (by decide : 0 < 1)
        (MvPolynomial.isHomogeneous_X R i)))⟩
  have hη : η ∈ (projectiveCoordinateInclusion R i).opensRange := by
    rw [projectiveCoordinateInclusion_opensRange]
    change MvPolynomial.X i ∉ η.asHomogeneousIdeal
    exact MvPolynomial.X_ne_zero i
  constructor
  intro x
  exact closure_mono (Set.singleton_subset_iff.mpr hη)
    ((ProjectiveSpectrum.le_iff_mem_closure (G (I := I) R) η x).mp (bot_le : ⊥ ≤ x.asHomogeneousIdeal))

end

end Uniruledness.AppendixA
