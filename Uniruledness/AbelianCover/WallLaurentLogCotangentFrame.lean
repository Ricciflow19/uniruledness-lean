import Uniruledness.AbelianCover.ToricLogarithmicDerivations
import Uniruledness.AbelianCover.WallUnitDLogDegree

/-!
# The logarithmic basis of Laurent differentials
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential LaurentPolynomial Uniruledness.AppendixA

noncomputable section

variable (K : Type*) [Field K]

local notation "A" => LaurentPolynomial K

/-- The logarithmic differential of the Laurent coordinate. -/
def wallLaurentDLog : Ω[A⁄K] :=
  unitDLog K (laurentAxisUnits K (Multiplicative.ofAdd (1 : ℤ)))

/-- Extract the coefficient in the logarithmic coordinate frame. -/
def wallLaurentLogCotangentCoordinate : Ω[A⁄K] →ₗ[A] A :=
  (characterWeightDerivation K (AddMonoidHom.id ℤ)).liftKaehlerDifferential

theorem wallLaurentLogCotangentCoordinate_D_single (n : ℤ) (a : K) :
    wallLaurentLogCotangentCoordinate K (D K A (AddMonoidAlgebra.single n a)) =
      AddMonoidAlgebra.single n ((n : K) * a) := by
  rw [wallLaurentLogCotangentCoordinate, Derivation.liftKaehlerDifferential_comp_D]
  exact characterWeightDerivation_single K (AddMonoidHom.id ℤ) n a

theorem wallLaurentLogCotangentCoordinate_DLog :
    wallLaurentLogCotangentCoordinate K (wallLaurentDLog K) = 1 := by
  let u := laurentAxisUnits K (Multiplicative.ofAdd (1 : ℤ))
  change wallLaurentLogCotangentCoordinate K ((↑u⁻¹ : A) • D K A (AddMonoidAlgebra.single 1 1)) = 1
  rw [map_smul, wallLaurentLogCotangentCoordinate_D_single, Int.cast_one, one_mul]
  change (↑u⁻¹ : A) * (u : A) = 1
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

theorem wallLaurent_D_T (n : ℤ) : D K A (T n) = ((n : A) * T n) • wallLaurentDLog K := by
  let u := laurentAxisUnits K (Multiplicative.ofAdd n)
  have hOrder : orderAtChartOrigin K (u : A) = n := orderAtChartOrigin_T K n
  have h : unitDLog K u = n • wallLaurentDLog K := by
    simpa only [hOrder, wallLaurentDLog] using laurentUnit_dlog_eq_order K u
  calc
    D K A (T n) = (u : A) • unitDLog K u := by
      rw [unitDLog, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
      rfl
    _ = (T n : A) • (n • wallLaurentDLog K) := by rw [h]; rfl
    _ = ((n : A) * T n) • wallLaurentDLog K := by
      rw [← Int.cast_smul_eq_zsmul A, smul_smul, mul_comm]

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Laurent cotangent module has basis the logarithmic coordinate
differential. -/
def wallLaurentLogCotangentEquiv : Ω[A⁄K] ≃ₗ[A] A := by
  let p := wallLaurentLogCotangentCoordinate K
  let q := (LinearMap.id : A →ₗ[A] A).smulRight (wallLaurentDLog K)
  have hRight (a : A) : p (q a) = a := by
    change p (a • wallLaurentDLog K) = a
    rw [map_smul, wallLaurentLogCotangentCoordinate_DLog]
    exact mul_one a
  have hLeft : q.comp p = LinearMap.id := by
    apply Derivation.liftKaehlerDifferential_unique
    apply DFunLike.ext
    intro x
    change q (p (D K A x)) = D K A x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single n a =>
      change p (D K A (AddMonoidAlgebra.single n a)) • wallLaurentDLog K = _
      rw [wallLaurentLogCotangentCoordinate_D_single, single_eq_C_mul_T ((n : K) * a) n,
        single_eq_C_mul_T a n]
      have hC : D K A (C a) = 0 := by
        rw [LaurentPolynomial.C_eq_algebraMap, Derivation.map_algebraMap]
      rw [Derivation.leibniz, hC, smul_zero, add_zero, wallLaurent_D_T, smul_smul,
        ← mul_assoc, map_mul, map_intCast, mul_comm (C a)]
  have hl : Function.LeftInverse q p := fun x => by
    change (q.comp p) x = (LinearMap.id : Ω[A⁄K] →ₗ[A] Ω[A⁄K]) x
    exact DFunLike.congr_fun hLeft x
  exact LinearEquiv.ofBijective p ⟨hl.injective, fun a => ⟨q a, hRight a⟩⟩

@[simp]
theorem wallLaurentLogCotangentEquiv_apply (x : Ω[A⁄K]) :
    wallLaurentLogCotangentEquiv K x = wallLaurentLogCotangentCoordinate K x := rfl

end

end Uniruledness.AbelianCover
