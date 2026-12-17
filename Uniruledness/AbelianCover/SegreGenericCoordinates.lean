import Uniruledness.AbelianCover.SegreAffineChart
import Uniruledness.AbelianCover.RationalPlaneField

/-!
# The common generic coordinates in Segre charts
-/

namespace Uniruledness.AbelianCover

noncomputable section

universe u

variable {I J : Type u} [DecidableEq I] [DecidableEq J]
variable (K : Type u) [Field K]

private abbrev A (I J : Type u) := MvPolynomial (I ⊕ J) K

/-- The field of the independent homogeneous coordinates of both factors. -/
abbrev SegreCoordinateField (I J : Type u) := FractionRing (A K I J)

/-- Each homogeneous coordinate maps to a nonzero indeterminate in the common field. -/
def segreGenericCoordinate (a : I ⊕ J) : SegreCoordinateField K I J :=
  algebraMap (A K I J) (SegreCoordinateField K I J) (MvPolynomial.X a)

theorem segreGenericCoordinate_ne_zero (a : I ⊕ J) : segreGenericCoordinate K a ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (A K I J) (SegreCoordinateField K I J))).mpr
    (MvPolynomial.X_ne_zero a)

variable (i : I) (j : J)

private abbrev P := MvPolynomial (SegreProductVariables i j) K

/-- The normalized ratios in either factor define one evaluation of the
polynomial ring of its affine product chart. -/
def segreGenericChartEvaluation : P K i j →ₐ[K] SegreCoordinateField K I J :=
  MvPolynomial.aeval (Sum.elim
    (fun a : SegreLeftVariables i => segreGenericCoordinate K (.inl a.val) / segreGenericCoordinate K (.inl i))
    (fun b : SegreRightVariables j => segreGenericCoordinate K (.inr b.val) / segreGenericCoordinate K (.inr j)))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- All affine coordinates of every standard projective product chart
remain algebraically independent in the common homogeneous coordinate field. -/
theorem segreGenericChartEvaluation_injective : Function.Injective (segreGenericChartEvaluation K i j) := by
  let F := SegreCoordinateField K I J
  let R := A K I J
  let x : R := MvPolynomial.X (.inl i)
  let y : R := MvPolynomial.X (.inr j)
  let t := x * y
  have ht : t ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)
  let D := Localization.Away t
  let c := algebraMap R D
  let f := IsScalarTower.toAlgHom K R F
  obtain ⟨m, hm, hF⟩ := injective_algHom_liftAway f (IsFractionRing.injective R F) t ht
  let a : I ⊕ J → P K i j := Sum.elim (segreLeftCoordinate K i j) (segreRightCoordinate K i j)
  let q : R →ₐ[K] P K i j := MvPolynomial.aeval a
  have hX (w : I ⊕ J) : q (MvPolynomial.X w) = a w := MvPolynomial.aeval_X a w
  have hx : q x = 1 := by
    change q (MvPolynomial.X (.inl i)) = 1
    rw [hX]
    simp [a, segreLeftCoordinate]
  have hy : q y = 1 := by
    change q (MvPolynomial.X (.inr j)) = 1
    rw [hX]
    simp [a, segreRightCoordinate]
  have hq : q t = 1 := by
    change q (x * y) = 1
    rw [map_mul, hx, hy, one_mul]
  have hqU : IsUnit (q t) := by rw [hq]; exact isUnit_one
  let r : D →ₐ[K] P K i j := IsLocalization.Away.liftAlgHom t (f := q) hqU
  have hr (s : R) : r (c s) = q s := IsLocalization.Away.lift_eq t hqU s
  have hU : IsUnit (c x * c y) := (map_mul c x y) ▸ IsLocalization.Away.algebraMap_isUnit t
  let u := (isUnit_of_dvd_unit (show c x ∣ c x * c y from ⟨c y, rfl⟩) hU).unit
  let v := (isUnit_of_dvd_unit (show c y ∣ c x * c y from ⟨c x, mul_comm _ _⟩) hU).unit
  have hu : (u : D) = c x := IsUnit.unit_spec _
  have hv : (v : D) = c y := IsUnit.unit_spec _
  let U : SegreProductVariables i j → D := Sum.elim
    (fun a => c (MvPolynomial.X (.inl a.val)) * ↑u⁻¹)
    (fun b => c (MvPolynomial.X (.inr b.val)) * ↑v⁻¹)
  let s : P K i j →ₐ[K] D := MvPolynomial.aeval U
  have hUnit (w : Dˣ) (hw : r (w : D) = 1) : r (↑w⁻¹ : D) = 1 := by
    have h₀ : (w : D) * (↑w⁻¹ : D) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h := congrArg r h₀
    rwa [map_mul, hw, one_mul, map_one] at h
  have hL : r (↑u⁻¹ : D) = 1 := hUnit u (by rw [hu, hr, hx])
  have hR : r (↑v⁻¹ : D) = 1 := hUnit v (by rw [hv, hr, hy])
  have hS : r.comp s = AlgHom.id K (P K i j) := by
    apply MvPolynomial.algHom_ext
    intro w
    change r (MvPolynomial.aeval U (MvPolynomial.X w)) = MvPolynomial.X w
    rw [MvPolynomial.aeval_X]
    cases w with
    | inl b =>
      change r (c (MvPolynomial.X (.inl b.val)) * (↑u⁻¹ : D)) = _
      rw [map_mul, hL, mul_one, hr, hX]
      simp [a, segreLeftCoordinate, b.property]
    | inr b =>
      change r (c (MvPolynomial.X (.inr b.val)) * (↑v⁻¹ : D)) = _
      rw [map_mul, hR, mul_one, hr, hX]
      simp [a, segreRightCoordinate, b.property]
  have hs : Function.Injective s := (show Function.LeftInverse r s from DFunLike.congr_fun hS).injective
  have hM (p : R) : m (c p) = algebraMap R F p := DFunLike.congr_fun hF p
  have hInv (w : Dˣ) : m (↑w⁻¹ : D) = (m (w : D))⁻¹ :=
    Units.val_inv_eq_inv_val (Units.map m.toMonoidHom w)
  have hComp : m.comp s = segreGenericChartEvaluation K i j := by
    apply MvPolynomial.algHom_ext
    intro w
    change m (MvPolynomial.aeval U (MvPolynomial.X w)) =
      MvPolynomial.aeval _ (MvPolynomial.X w)
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    cases w with
    | inl a => simp [U, hM, hInv u, hu, x, segreGenericCoordinate, div_eq_mul_inv] <;> rfl
    | inr b => simp [U, hM, hInv v, hv, y, segreGenericCoordinate, div_eq_mul_inv] <;> rfl
  rw [← hComp]
  exact hm.comp hs

end

end Uniruledness.AbelianCover
