import Uniruledness.AppendixA.WallGeometricFrameUnits
import Uniruledness.AppendixA.WallPairing

/-!
# Degree of a module with frames on the two wall charts

The Laurent order of the overlap transition is independent of the two
chosen affine frames, since the units on both affine lines are constants.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory LaurentPolynomial

universe u

variable (K : Type u) [Field K]

/-- Frames on the two affine charts of a wall curve. -/
abbrev WallAffineFrames {w : WallIndex} (M : (wallCurve K w).Modules) :=
  ∀ e : Fin 2, (Scheme.Modules.pullback (wallAffineChart K w e)).obj M ≅
    structureModule (Spec (CommRingCat.of (Polynomial K)))

/-- Degree measured by the transition from the right frame to the left frame. -/
noncomputable def wallLineBundleDegree {w : WallIndex} {M : (wallCurve K w).Modules}
    (E : WallAffineFrames K M) : ℤ :=
  orderAtChartOrigin K (specStructureModuleIsoUnit
    ((wallFrameOnLaurent K 1 (E 1)).symm ≪≫ wallFrameOnLaurent K 0 (E 0)))

/-- The ring map from an affine wall coordinate to the Laurent overlap. -/
noncomputable def wallLaurentProjectionRingHom (e : Fin 2) :
    CommRingCat.of (Polynomial K) ⟶ CommRingCat.of (LaurentPolynomial K) :=
  if e = 0 then CommRingCat.ofHom (Polynomial.toLaurentAlg (R := K)).toRingHom else
    CommRingCat.ofHom
      (LaurentPolynomial.invert.toAlgHom.comp (Polynomial.toLaurentAlg (R := K))).toRingHom

theorem wallLaurentProjection_eq_specMap (e : Fin 2) :
    wallLaurentProjection K e = Spec.map (wallLaurentProjectionRingHom K e) := by
  fin_cases e <;> rfl

private theorem wallLaurentProjectionRingHom_C (e : Fin 2) (c : K) :
    wallLaurentProjectionRingHom K e (Polynomial.C c) = C c := by
  fin_cases e
  · exact Polynomial.toLaurent_C c
  · change invert (Polynomial.toLaurent (Polynomial.C c)) = C c
    rw [Polynomial.toLaurent_C, invert_C]

set_option backward.isDefEq.respectTransparency false in
private theorem wallFrameOnLaurent_change_constant {w : WallIndex} {M : (wallCurve K w).Modules}
    (E F : WallAffineFrames K M) (e : Fin 2) :
    ∃ c : K, c ≠ 0 ∧
      (specStructureModuleIsoUnit ((wallFrameOnLaurent K e (E e)).symm ≪≫
        wallFrameOnLaurent K e (F e)) : LaurentPolynomial K) = C c := by
  let f := wallLaurentProjection K e
  let p := wallAffineChart K w e
  let Cmp := pullbackFactorization f p (wallLaurentCurveMap K w)
    (wallLaurentProjection_comp_affineChart K w e) M
  let r := wallLaurentProjectionRingHom K e
  have hf := wallLaurentProjection_eq_specMap K e
  change ∃ c : K, c ≠ 0 ∧
    (specStructureModuleIsoUnit ((Cmp ≪≫ pullbackFrame f (E e)).symm ≪≫
      (Cmp ≪≫ pullbackFrame f (F e))) : LaurentPolynomial K) = C c
  have hCancel : (Cmp ≪≫ pullbackFrame f (E e)).symm ≪≫ (Cmp ≪≫ pullbackFrame f (F e)) =
      (pullbackFrame f (E e)).symm ≪≫ pullbackFrame f (F e) := by
    apply Iso.ext
    simp
  rw [hCancel]
  change ∃ c : K, c ≠ 0 ∧ (specStructureModuleIsoUnit
    ((pullbackFrame (wallLaurentProjection K e) (E e)).symm ≪≫
      pullbackFrame (wallLaurentProjection K e) (F e)) : LaurentPolynomial K) = C c
  rw [hf, specPullbackFrame_change_unit]
  let u := specStructureModuleIsoUnit ((E e).symm ≪≫ F e)
  obtain ⟨c, hc, huv⟩ := Polynomial.isUnit_iff.mp u.isUnit
  refine ⟨c, hc.ne_zero, ?_⟩
  change r (u : Polynomial K) = C c
  rw [← huv]
  exact wallLaurentProjectionRingHom_C K e c

set_option backward.isDefEq.respectTransparency false in
/-- Changing either affine frame leaves the degree unchanged. -/
theorem wallLineBundleDegree_eq {w : WallIndex} {M : (wallCurve K w).Modules}
    (E F : WallAffineFrames K M) : wallLineBundleDegree K E = wallLineBundleDegree K F := by
  let E₀ := wallFrameOnLaurent K 0 (E 0)
  let E₁ := wallFrameOnLaurent K 1 (E 1)
  let F₀ := wallFrameOnLaurent K 0 (F 0)
  let F₁ := wallFrameOnLaurent K 1 (F 1)
  let u := specStructureModuleIsoUnit (E₁.symm ≪≫ E₀)
  obtain ⟨a, ha, hA⟩ := wallFrameOnLaurent_change_constant K E F 0
  obtain ⟨b, hb, hB⟩ := wallFrameOnLaurent_change_constant K F E 1
  change (specStructureModuleIsoUnit (E₀.symm ≪≫ F₀) : LaurentPolynomial K) = C a at hA
  change (specStructureModuleIsoUnit (F₁.symm ≪≫ E₁) : LaurentPolynomial K) = C b at hB
  have h : F₁.symm ≪≫ F₀ = (F₁.symm ≪≫ E₁) ≪≫
      ((E₁.symm ≪≫ E₀) ≪≫ (E₀.symm ≪≫ F₀)) := by
    apply Iso.ext
    simp
  change orderAtChartOrigin K (u : LaurentPolynomial K) =
    orderAtChartOrigin K (specStructureModuleIsoUnit (F₁.symm ≪≫ F₀) : LaurentPolynomial K)
  rw [h, specStructureModuleIsoUnit_trans, specStructureModuleIsoUnit_trans, Units.val_mul,
    Units.val_mul, hA, hB]
  change orderAtChartOrigin K (u : LaurentPolynomial K) =
    orderAtChartOrigin K (C b * (u * C a))
  have hprod : C b * ((u : LaurentPolynomial K) * C a) = C (b * a) * u := by
    rw [map_mul]
    ac_rfl
  rw [hprod, orderAtChartOrigin_C_mul_unit K (b * a) (mul_ne_zero hb ha)]

set_option backward.isDefEq.respectTransparency false in
/-- The geometric restriction of a boundary divisor has the wall-relation degree. -/
theorem divisorModuleOnWall_boundary_degree (w : WallIndex) (a : Fin 6)
    (E : WallAffineFrames K (divisorModuleOnWall K (boundaryDivisor a) w)) :
    wallLineBundleDegree K E = wallBoundaryDegree K w a := by
  rw [wallLineBundleDegree_eq K E (divisorWallAffineFrame K (boundaryDivisor a) w)]
  change orderAtChartOrigin K (specStructureModuleIsoUnit
    ((divisorWallLaurentFrame K (boundaryDivisor a) w 1).symm ≪≫
      divisorWallLaurentFrame K (boundaryDivisor a) w 0) : LaurentPolynomial K) = _
  rw [divisorWallLaurentFrame_boundary_value, orderAtChartOrigin_T, wallBoundaryDegree_eq_coefficient]

set_option backward.isDefEq.respectTransparency false in
/-- The degree of the actual pullback equals the sum of the boundary degrees. -/
theorem divisorModuleOnWall_degree (d : InvariantDivisor) (w : WallIndex)
    (E : WallAffineFrames K (divisorModuleOnWall K d w)) :
    wallLineBundleDegree K E = wallCombinationDegree K d w := by
  rw [wallLineBundleDegree_eq K E (divisorWallAffineFrame K d w)]
  change orderAtChartOrigin K (specStructureModuleIsoUnit
    ((divisorWallLaurentFrame K d w 1).symm ≪≫ divisorWallLaurentFrame K d w 0) :
      LaurentPolynomial K) = _
  rw [divisorWallLaurentFrame_eq_T, orderAtChartOrigin_T]
  simp only [wallCombinationDegree, wallBoundaryDegree_eq_coefficient]

/-- Restriction to the actual wall curve realizes the Cartier coordinate pairing. -/
theorem divisorModuleOnWall_degree_pairing (d : InvariantDivisor) (w : WallIndex)
    (E : WallAffineFrames K (divisorModuleOnWall K d w)) :
    wallLineBundleDegree K E = (classCoordinates d).dot (wallNumericalClass K w) :=
  (divisorModuleOnWall_degree K d w E).trans (wallCombinationDegree_eq_pairing K d w)

/-- Vanishing of all geometric wall degrees detects the character-divisor lattice. -/
theorem divisorModuleOnWall_degrees_zero_iff (d : InvariantDivisor) :
    (∀ w : WallIndex, wallLineBundleDegree K (divisorWallAffineFrame K d w) = 0) ↔
      ∃ m : Ray, characterDivisor m = d := by
  simpa only [divisorModuleOnWall_degree] using wallCombinationDegree_kernel K d

set_option backward.isDefEq.respectTransparency false in
private theorem wallFrameOnLaurent_precomp {w : WallIndex} {M N : (wallCurve K w).Modules}
    (e : Fin 2) (η : M ≅ N) (F : WallAffineFrames K N) :
    wallFrameOnLaurent K e ((Scheme.Modules.pullback (wallAffineChart K w e)).mapIso η ≪≫ F e) =
      (Scheme.Modules.pullback (wallLaurentCurveMap K w)).mapIso η ≪≫ wallFrameOnLaurent K e (F e) := by
  let f := wallLaurentProjection K e
  let p := wallAffineChart K w e
  let t := wallLaurentCurveMap K w
  let h := wallLaurentProjection_comp_affineChart K w e
  let a := pullbackFactorization f p t h M
  let i := (Scheme.Modules.pullback p).mapIso η
  let q := pullbackFrame f (F e)
  change a ≪≫ pullbackFrame f (i ≪≫ F e) =
    (Scheme.Modules.pullback t).mapIso η ≪≫ pullbackFactorization f p t h N ≪≫ q
  rw [pullbackFrame_precomp, ← Iso.trans_assoc a ((Scheme.Modules.pullback f).mapIso i) q,
    ← pullbackFactorization_naturality f p t h η, Iso.trans_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Isomorphic wall modules with affine frames have the same degree. -/
theorem wallLineBundleDegree_of_iso {w : WallIndex} {M N : (wallCurve K w).Modules}
    (η : M ≅ N) (E : WallAffineFrames K M) (F : WallAffineFrames K N) :
    wallLineBundleDegree K E = wallLineBundleDegree K F := by
  let E' : WallAffineFrames K M := fun e =>
    (Scheme.Modules.pullback (wallAffineChart K w e)).mapIso η ≪≫ F e
  rw [wallLineBundleDegree_eq K E E']
  have hf (e : Fin 2) : wallFrameOnLaurent K e (E' e) =
      (Scheme.Modules.pullback (wallLaurentCurveMap K w)).mapIso η ≪≫ wallFrameOnLaurent K e (F e) :=
    wallFrameOnLaurent_precomp K e η F
  unfold wallLineBundleDegree
  rw [hf 1, hf 0]
  have h : (((Scheme.Modules.pullback (wallLaurentCurveMap K w)).mapIso η ≪≫
        wallFrameOnLaurent K 1 (F 1)).symm ≪≫
          ((Scheme.Modules.pullback (wallLaurentCurveMap K w)).mapIso η ≪≫ wallFrameOnLaurent K 0 (F 0))) =
      (wallFrameOnLaurent K 1 (F 1)).symm ≪≫ wallFrameOnLaurent K 0 (F 0) := by
    apply Iso.ext
    simp
  rw [h]

variable {K}

/-- The degree of a toric line bundle on the geometric wall curve. -/
noncomputable def ToricLineBundle.wallDegree (b : ToricLineBundle K) (w : WallIndex) : ℤ :=
  letI := b.quasicoherent
  wallLineBundleDegree K (wallModuleAffineFrame K
    (maximalChartFramesOfLocalFrames K b.toModule b.localFrames) w)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the wall degree of a toric line bundle pairs its coordinates with the wall class. -/
theorem ToricLineBundle.wallDegree_eq_pairing (b : ToricLineBundle K) (w : WallIndex) :
    b.wallDegree w = b.coordinates.dot (wallNumericalClass K w) := by
  let _ := b.quasicoherent
  let d := liftCoordinates b.coordinates
  let c := divisorUnitCocycle K d
  let M := cocycleGluedModule K c
  let h := cocycleGluedModule_hasLocalFrames K c
  have hd : classCoordinates d = b.coordinates := classCoordinates_lift _
  have hCoord : lineBundleCoordinates K b.toModule b.localFrames = lineBundleCoordinates K M h :=
    (hd.symm.trans (ToricUnitCocycle.coordinates_divisor _).symm).trans
      (cocycleGluedModule_lineBundleCoordinates K c).symm
  obtain ⟨η⟩ := (lineBundleCoordinates_eq_iff_iso K b.localFrames h).mp hCoord
  let ηw := (Scheme.Modules.pullback (wallCurveInclusion K w)).mapIso η
  have hDeg := wallLineBundleDegree_of_iso K ηw
    (wallModuleAffineFrame K (maximalChartFramesOfLocalFrames K b.toModule b.localFrames) w)
    (divisorWallAffineFrame K d w)
  change b.wallDegree w = wallLineBundleDegree K (divisorWallAffineFrame K d w) at hDeg
  rw [hDeg, divisorModuleOnWall_degree_pairing, hd]

/-- Three geometric wall degrees recover the three Cartier coordinates. -/
theorem ToricLineBundle.coordinates_eq_wallDegrees (b : ToricLineBundle K) :
    b.coordinates = ⟨b.wallDegree 0, b.wallDegree 9, b.wallDegree 3⟩ := by
  have hp : (indexedWallRelation 0).curveClass = ⟨1, 0, 0⟩ := by decide
  have hq : (indexedWallRelation 9).curveClass = ⟨0, 1, 0⟩ := by decide
  have hh : (indexedWallRelation 3).curveClass = ⟨0, 0, 1⟩ := by decide
  simp only [ToricLineBundle.wallDegree_eq_pairing, wallNumericalClass_eq_curveClass, hp, hq, hh]
  cases b.coordinates
  simp [Ray.dot]

/-- Degrees on the actual wall curves classify geometric toric line bundles up to isomorphism. -/
theorem ToricLineBundle.wallDegrees_eq_iff_iso (b d : ToricLineBundle K) :
    (∀ w : WallIndex, b.wallDegree w = d.wallDegree w) ↔ Nonempty (b.toModule ≅ d.toModule) := by
  rw [← ToricLineBundle.coordinates_eq_iff_iso]
  constructor
  · intro h
    rw [b.coordinates_eq_wallDegrees, d.coordinates_eq_wallDegrees, h 0, h 9, h 3]
  · intro h w
    rw [b.wallDegree_eq_pairing, d.wallDegree_eq_pairing, h]

end Uniruledness.AppendixA
