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

private noncomputable def laurentProjectionRingHom (e : Fin 2) :
    CommRingCat.of (Polynomial K) ⟶ CommRingCat.of (LaurentPolynomial K) :=
  if e = 0 then CommRingCat.ofHom (Polynomial.toLaurentAlg (R := K)).toRingHom else
    CommRingCat.ofHom
      (LaurentPolynomial.invert.toAlgHom.comp (Polynomial.toLaurentAlg (R := K))).toRingHom

private theorem laurentProjectionRingHom_C (e : Fin 2) (c : K) :
    laurentProjectionRingHom K e (Polynomial.C c) = C c := by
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
  let r := laurentProjectionRingHom K e
  have hf : wallLaurentProjection K e = Spec.map (laurentProjectionRingHom K e) := by
    fin_cases e <;> rfl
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
  exact laurentProjectionRingHom_C K e c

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

end Uniruledness.AppendixA
