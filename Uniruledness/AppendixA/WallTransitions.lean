import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.Ideal
import Uniruledness.AppendixA.WallCurves

namespace Uniruledness.AppendixA

open LaurentPolynomial

universe u

variable (R : Type u) [CommRing R]

noncomputable def characterUnit {s : Finset (Fin 6)} (m : Character)
    (hm : ∀ b ∈ s, rayPairing b m = 0) : (ChartRing R s)ˣ := by
  let p : characterMonoid s := ⟨m, fun b hb => le_of_eq (hm b hb).symm⟩
  let q : characterMonoid s := ⟨-m, fun b hb => by rw [map_neg, hm b hb, neg_zero]⟩
  have hpq : p + q = 0 := Subtype.ext (add_neg_cancel m)
  let x : ChartRing R s := AddMonoidAlgebra.single p 1
  let y : ChartRing R s := AddMonoidAlgebra.single q 1
  have hxy : x * y = 1 := by simp [x, y, hpq, AddMonoidAlgebra.one_def]
  exact ⟨x, y, hxy, by simpa [mul_comm] using hxy⟩

theorem characterUnit_val {s : Finset (Fin 6)} (m : Character)
    (hm : ∀ b ∈ s, rayPairing b m = 0) :
    (characterUnit R m hm : ChartRing R s) =
      AddMonoidAlgebra.single (⟨m, fun b hb => le_of_eq (hm b hb).symm⟩ : characterMonoid s) 1 := rfl

private def wallAxisCharacter (w : WallIndex) : Character := faceDenominator (wallChart w 0) (wallRays w)

private theorem wallAxisCharacter_zero (w : WallIndex) (b : Fin 6) (hb : b ∈ wallRays w) :
    rayPairing b (wallAxisCharacter w) = 0 := by
  change rayPairing b (faceDenominator (wallChart w 0) (wallRays w)) = 0
  simp [faceDenominator_pairing (wallRays_subset_chart w 0 hb), hb]

private theorem wallAxisCharacter_smul_zero (w : WallIndex) (n : ℤ) (b : Fin 6) (hb : b ∈ wallRays w) :
    rayPairing b (n • wallAxisCharacter w) = 0 := by
  rw [map_zsmul, wallAxisCharacter_zero w b hb, smul_zero]

private noncomputable def wallAxisUnits (w : WallIndex) : Multiplicative ℤ →* (ChartRing R (wallRays w))ˣ where
  toFun n := characterUnit R (n.toAdd • wallAxisCharacter w) (wallAxisCharacter_smul_zero w n.toAdd)
  map_one' := by
    apply Units.ext
    rw [characterUnit_val, Units.val_one, AddMonoidAlgebra.one_def]
    congr 1
    apply Subtype.ext
    exact zero_zsmul _
  map_mul' x y := by
    apply Units.ext
    rw [characterUnit_val, Units.val_mul, characterUnit_val, characterUnit_val,
      AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    apply Subtype.ext
    exact add_zsmul _ _ _

private theorem wallAxisUnits_one_val (w : WallIndex) :
    (wallAxisUnits R w (Multiplicative.ofAdd 1) : ChartRing R (wallRays w)) =
      restrictChartRing R (wallRays_subset_chart w 0) (wallAxisEquation R w 0) := by
  let p : characterMonoid (chartFacets (wallChart w 0)) :=
    ⟨wallAxisCharacter w, faceDenominator_mem Finset.Subset.rfl _⟩
  change (↑(characterUnit R ((1 : ℤ) • wallAxisCharacter w) (wallAxisCharacter_smul_zero w 1)) :
      ChartRing R (wallRays w)) =
    restrictChartRing R (wallRays_subset_chart w 0) (AddMonoidAlgebra.single p 1)
  rw [characterUnit_val, restrictChartRing_single]
  apply congrArg (fun m : characterMonoid (wallRays w) => AddMonoidAlgebra.single m (1 : R))
  apply Subtype.ext
  exact one_zsmul _

private def rayRatioCharacter (w : WallIndex) (a : Fin 6) : Character :=
  (rayExponent (wallRays_subset_chart w 0) a : Character) -
    (rayExponent (wallRays_subset_chart w 1) a : Character)

private theorem rayRatioCharacter_zero (w : WallIndex) (a b : Fin 6) (hb : b ∈ wallRays w) :
    rayPairing b (rayRatioCharacter w a) = 0 := by
  simp [rayRatioCharacter, map_sub, rayExponent_pairing (wallRays_subset_chart w 0) a hb,
    rayExponent_pairing (wallRays_subset_chart w 1) a hb]

/-- The frame change for the dual of the boundary ideal, given by the ratio of its two equations. -/
noncomputable def wallRayTransitionUnit (w : WallIndex) (a : Fin 6) : (ChartRing R (wallRays w))ˣ :=
  characterUnit R (rayRatioCharacter w a) (rayRatioCharacter_zero w a)

theorem wallRayTransitionUnit_mul_equation (w : WallIndex) (a : Fin 6) :
    rayEquation R (wallRays_subset_chart w 1) a * (wallRayTransitionUnit R w a : ChartRing R (wallRays w)) =
      rayEquation R (wallRays_subset_chart w 0) a := by
  rw [rayEquation, wallRayTransitionUnit, characterUnit_val, AddMonoidAlgebra.single_mul_single, one_mul]
  unfold rayEquation
  apply congrArg (fun m : characterMonoid (wallRays w) => AddMonoidAlgebra.single m (1 : R))
  apply Subtype.ext
  change (rayExponent (wallRays_subset_chart w 1) a : Character) +
    ((rayExponent (wallRays_subset_chart w 0) a : Character) -
      (rayExponent (wallRays_subset_chart w 1) a : Character)) = _
  abel

private theorem wallRayTransitionUnit_eq_axisUnits (w : WallIndex) (a : Fin 6) :
    wallRayTransitionUnit R w a = wallAxisUnits R w (Multiplicative.ofAdd ((indexedWallRelation w).coefficient a)) := by
  apply Units.ext
  change (↑(characterUnit R (rayRatioCharacter w a) (rayRatioCharacter_zero w a)) : ChartRing R (wallRays w)) =
    (↑(characterUnit R ((indexedWallRelation w).coefficient a • wallAxisCharacter w)
      (wallAxisCharacter_smul_zero w _)) : ChartRing R (wallRays w))
  rw [characterUnit_val, characterUnit_val]
  apply congrArg (fun m : characterMonoid (wallRays w) => AddMonoidAlgebra.single m (1 : R))
  apply Subtype.ext
  change faceDenominator (wallChart w 0) ((chartFacets (wallChart w 0)).erase a) -
    faceDenominator (wallChart w 1) ((chartFacets (wallChart w 1)).erase a) = _
  exact sub_eq_iff_eq_add.mpr ((wallRayEquation_transition_character_all w a).trans (add_comm _ _))

private noncomputable def leftLaurentMap (w : WallIndex) :
    ChartRing R (chartFacets (wallChart w 0)) →ₐ[R] LaurentPolynomial R :=
  Polynomial.toLaurentAlg.comp (wallChartEvaluation R w 0)

private theorem leftLaurentMap_axis (w : WallIndex) :
    leftLaurentMap R w (wallAxisEquation R w 0) = T 1 := by
  simp [leftLaurentMap, wallChartEvaluation_axisEquation]

private theorem leftLaurentMap_axis_isUnit (w : WallIndex) : IsUnit (leftLaurentMap R w (wallAxisEquation R w 0)) := by
  rw [leftLaurentMap_axis]
  exact LaurentPolynomial.isUnit_T 1

private noncomputable def wallOverlapMapWithRestriction (w : WallIndex) :
    {g : ChartRing R (wallRays w) →ₐ[R] LaurentPolynomial R //
      g.comp (restrictChartRing R (wallRays_subset_chart w 0)) = leftLaurentMap R w} := by
  let f := restrictChartRing R (wallRays_subset_chart w 0)
  let _ := f.toRingHom.toAlgebra
  let _ : IsLocalization.Away (wallAxisEquation R w 0) (ChartRing R (wallRays w)) :=
    faceIsLocalization R Finset.Subset.rfl (wallRays_subset_chart w 0)
  let φ : ChartRing R (wallRays w) →+* LaurentPolynomial R :=
    IsLocalization.Away.lift (g := (leftLaurentMap R w).toRingHom) (wallAxisEquation R w 0)
      (leftLaurentMap_axis_isUnit R w)
  have hφ (p : ChartRing R (chartFacets (wallChart w 0))) : φ (f p) = leftLaurentMap R w p :=
    IsLocalization.Away.lift_eq _ (leftLaurentMap_axis_isUnit R w) p
  let g : ChartRing R (wallRays w) →ₐ[R] LaurentPolynomial R := ⟨φ, fun r => by
    rw [← f.commutes r]
    exact (hφ _).trans ((leftLaurentMap R w).commutes r)⟩
  exact ⟨g, AlgHom.ext hφ⟩

/-- Restriction to the wall overlap by localizing the left affine-line chart at its coordinate. -/
noncomputable def wallOverlapEvaluation (w : WallIndex) : ChartRing R (wallRays w) →ₐ[R] LaurentPolynomial R :=
  (wallOverlapMapWithRestriction R w).1

theorem wallOverlapEvaluation_left (w : WallIndex) :
    (wallOverlapEvaluation R w).comp (restrictChartRing R (wallRays_subset_chart w 0)) =
      Polynomial.toLaurentAlg.comp (wallChartEvaluation R w 0) :=
  (wallOverlapMapWithRestriction R w).2

private theorem wallOverlapEvaluation_axis_left (w : WallIndex) :
    wallOverlapEvaluation R w (restrictChartRing R (wallRays_subset_chart w 0) (wallAxisEquation R w 0)) = T 1 :=
  (DFunLike.congr_fun (wallOverlapEvaluation_left R w) _).trans (leftLaurentMap_axis R w)

private theorem wallOverlapEvaluation_axis_right (w : WallIndex) :
    wallOverlapEvaluation R w (restrictChartRing R (wallRays_subset_chart w 1) (wallAxisEquation R w 1)) = T (-1) := by
  have h := congrArg (wallOverlapEvaluation R w) (wallAxisEquation_overlap_mul R w)
  simp only [map_mul, map_one, wallOverlapEvaluation_axis_left] at h
  apply (LaurentPolynomial.isUnit_T (R := R) 1).mul_left_cancel
  rw [h, ← T_add]
  rfl

/-- The Laurent ring is the quotient of the common face ring by the two wall equations. -/
theorem wallOverlapEvaluation_ker (w : WallIndex) :
    RingHom.ker (wallOverlapEvaluation R w).toRingHom =
      Ideal.span (rayEquation R (wallRays_subset_chart w 0) '' (wallRays w : Set (Fin 6))) := by
  let f := restrictChartRing R (wallRays_subset_chart w 0)
  let _ := f.toRingHom.toAlgebra
  let _ : IsLocalization.Away (wallAxisEquation R w 0) (ChartRing R (wallRays w)) :=
    faceIsLocalization R Finset.Subset.rfl (wallRays_subset_chart w 0)
  let I := RingHom.ker (wallOverlapEvaluation R w).toRingHom
  have h : I.comap f.toRingHom = RingHom.ker (wallChartEvaluation R w 0).toRingHom := by
    ext p
    change ((wallOverlapEvaluation R w).comp f) p = 0 ↔ wallChartEvaluation R w 0 p = 0
    rw [wallOverlapEvaluation_left]
    exact Polynomial.toLaurent_eq_zero
  have hm : (I.comap f.toRingHom).map f.toRingHom = I :=
    IsLocalization.map_under (Submonoid.powers (wallAxisEquation R w 0)) (ChartRing R (wallRays w)) I
  change I = _
  rw [← hm, h, wallChartEvaluation_ker, Ideal.map_span, Set.image_image]
  apply congrArg Ideal.span
  apply congrArg (fun g : Fin 6 → ChartRing R (wallRays w) => g '' (wallRays w : Set (Fin 6)))
  funext a
  exact restrictChartRing_rayEquation R (wallRays_subset_chart w 0) Finset.Subset.rfl a

theorem wallOverlapEvaluation_surjective (w : WallIndex) : Function.Surjective (wallOverlapEvaluation R w) := by
  intro q
  obtain ⟨m, p, hp⟩ := LaurentPolynomial.exists_T_pow q
  obtain ⟨a, ha⟩ := wallChartEvaluation_surjective R w 0 p
  refine ⟨restrictChartRing R (wallRays_subset_chart w 0) a *
    (restrictChartRing R (wallRays_subset_chart w 1) (wallAxisEquation R w 1)) ^ m, ?_⟩
  have hleft := DFunLike.congr_fun (wallOverlapEvaluation_left R w) a
  change wallOverlapEvaluation R w (restrictChartRing R (wallRays_subset_chart w 0) a) =
    Polynomial.toLaurent (wallChartEvaluation R w 0 a) at hleft
  rw [map_mul, hleft, map_pow, wallOverlapEvaluation_axis_right, ha, hp, T_pow, mul_T_assoc]
  have hm : (m : ℤ) + (m : ℤ) * -1 = 0 := by ring
  rw [hm, T_zero, mul_one]

private theorem wallOverlapEvaluation_rayEquation_left (w : WallIndex) (a : Fin 6) (ha : a ∈ wallRays w) :
    wallOverlapEvaluation R w (rayEquation R (wallRays_subset_chart w 0) a) = 0 := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (wallRays_subset_chart w 0 ha)
  rw [← restrictChartRing_rayEquation R (wallRays_subset_chart w 0) Finset.Subset.rfl]
  change ((wallOverlapEvaluation R w).comp (restrictChartRing R (wallRays_subset_chart w 0)))
    (rayEquation R Finset.Subset.rfl _) = 0
  rw [wallOverlapEvaluation_left]
  simp [wallChartEvaluation_rayEquation, (wallAxis_iff w 0 k).mp ha]

private theorem wallOverlapEvaluation_rayEquation_right (w : WallIndex) (a : Fin 6) (ha : a ∈ wallRays w) :
    wallOverlapEvaluation R w (rayEquation R (wallRays_subset_chart w 1) a) = 0 := by
  have h := congrArg (wallOverlapEvaluation R w) (wallRayTransitionUnit_mul_equation R w a)
  simp only [map_mul, wallOverlapEvaluation_rayEquation_left R w a ha] at h
  have hu : IsUnit (wallOverlapEvaluation R w (wallRayTransitionUnit R w a : ChartRing R (wallRays w))) :=
    (wallRayTransitionUnit R w a).isUnit.map (wallOverlapEvaluation R w)
  apply hu.mul_right_cancel
  simpa only [zero_mul] using h

/-- Both chart maps give the same overlap restriction after the inversion of the right coordinate. -/
theorem wallOverlapEvaluation_right (w : WallIndex) :
    (wallOverlapEvaluation R w).comp (restrictChartRing R (wallRays_subset_chart w 1)) =
      LaurentPolynomial.invert.toAlgHom.comp (Polynomial.toLaurentAlg.comp (wallChartEvaluation R w 1)) := by
  let i := wallChart w 1
  let e := maximalChartRingEquiv R i
  let f := (wallOverlapEvaluation R w).comp (restrictChartRing R (wallRays_subset_chart w 1))
  let g := LaurentPolynomial.invert.toAlgHom.comp (Polynomial.toLaurentAlg.comp (wallChartEvaluation R w 1))
  have h : f.comp e.symm.toAlgHom = g.comp e.symm.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro k
    have hX : e.symm (MvPolynomial.X k) = rayEquation R (Finset.Subset.rfl : chartFacets i ⊆ _) (chartFacet i k) := by
      apply e.injective
      rw [AlgEquiv.apply_symm_apply]
      exact (maximalChartRingEquiv_rayEquation R i k).symm
    change f (e.symm (MvPolynomial.X k)) = g (e.symm (MvPolynomial.X k))
    rw [hX]
    by_cases hk : k = wallAxis w 1
    · subst k
      have he : rayEquation R (Finset.Subset.rfl : chartFacets i ⊆ _) (chartFacet i (wallAxis w 1)) =
          wallAxisEquation R w 1 := by
        change _ = faceMonomial R (Finset.Subset.rfl : chartFacets i ⊆ _) (wallRays w)
        rw [← wallRays_erase w 1]
        rfl
      change wallOverlapEvaluation R w (restrictChartRing R (wallRays_subset_chart w 1) (rayEquation R _ _)) =
        LaurentPolynomial.invert (Polynomial.toLaurent (wallChartEvaluation R w 1 (rayEquation R _ _)))
      rw [wallChartEvaluation_rayEquation, ite_eq_left rfl, he, wallOverlapEvaluation_axis_right]
      simp
    · have ha := (wallAxis_iff w 1 k).mpr hk
      change wallOverlapEvaluation R w (restrictChartRing R (wallRays_subset_chart w 1) (rayEquation R _ _)) =
        LaurentPolynomial.invert (Polynomial.toLaurent (wallChartEvaluation R w 1 (rayEquation R _ _)))
      rw [restrictChartRing_rayEquation, wallOverlapEvaluation_rayEquation_right R w _ ha,
        wallChartEvaluation_rayEquation, ite_eq_right hk, map_zero, map_zero]
  apply AlgHom.ext
  intro p
  change f p = g p
  have hp : f (e.symm (e p)) = g (e.symm (e p)) := DFunLike.congr_fun h (e p)
  rw [e.symm_apply_apply] at hp
  exact hp

/-- The Laurent monomial units, indexed by their integer exponent. -/
noncomputable def laurentAxisUnits : Multiplicative ℤ →* (LaurentPolynomial R)ˣ where
  toFun n := ⟨T n.toAdd, T (-n.toAdd), by rw [← T_add, add_neg_cancel, T_zero],
    by rw [← T_add, neg_add_cancel, T_zero]⟩
  map_one' := Units.ext T_zero
  map_mul' m n := Units.ext (T_add m.toAdd n.toAdd)

private theorem wallOverlapEvaluation_axisUnits (w : WallIndex) (n : ℤ) :
    Units.map (wallOverlapEvaluation R w).toRingHom.toMonoidHom (wallAxisUnits R w (Multiplicative.ofAdd n)) =
      laurentAxisUnits R (Multiplicative.ofAdd n) := by
  let f := (Units.map (wallOverlapEvaluation R w).toRingHom.toMonoidHom).comp (wallAxisUnits R w)
  let z : Multiplicative ℤ := Multiplicative.ofAdd 1
  have hz : f z = laurentAxisUnits R z := by
    apply Units.ext
    change wallOverlapEvaluation R w (wallAxisUnits R w z : ChartRing R (wallRays w)) = T 1
    rw [wallAxisUnits_one_val, wallOverlapEvaluation_axis_left]
  have hn : Multiplicative.ofAdd n = z ^ n := by
    change n = n • (1 : ℤ)
    simp
  change f (Multiplicative.ofAdd n) = laurentAxisUnits R (Multiplicative.ofAdd n)
  rw [hn, map_zpow, map_zpow, hz]

/-- The change of dual frames on the overlap of the two wall-curve charts. -/
noncomputable def wallRestrictedTransition (w : WallIndex) (a : Fin 6) : (LaurentPolynomial R)ˣ :=
  Units.map (wallOverlapEvaluation R w).toRingHom.toMonoidHom (wallRayTransitionUnit R w a)

theorem wallRestrictedTransition_eq_T (w : WallIndex) (a : Fin 6) :
    (wallRestrictedTransition R w a : LaurentPolynomial R) = T ((indexedWallRelation w).coefficient a) := by
  rw [wallRestrictedTransition, wallRayTransitionUnit_eq_axisUnits]
  exact congrArg Units.val (wallOverlapEvaluation_axisUnits R w _)

/-- Identification of the rank-one modules of the restricted dual frames, after inverting
the right coordinate on the overlap. -/
noncomputable def wallRestrictedFrameChange (w : WallIndex) (a : Fin 6) :
    LaurentPolynomial R ≃ₗ[LaurentPolynomial R] LaurentPolynomial R :=
  LinearEquiv.smulOfUnit (wallRestrictedTransition R w a)

@[simp] theorem wallRestrictedFrameChange_apply (w : WallIndex) (a : Fin 6) (p : LaurentPolynomial R) :
    wallRestrictedFrameChange R w a p = (wallRestrictedTransition R w a : LaurentPolynomial R) * p := rfl

end Uniruledness.AppendixA
