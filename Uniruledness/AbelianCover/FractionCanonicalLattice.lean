import Uniruledness.AbelianCover.FractionCotangentCoordinates
import Uniruledness.AbelianCover.MixedChartCanonicalCubeUnits
import Uniruledness.AbelianCover.TopExteriorPowerDeterminant

/-!
# The regular canonical lattice in the fraction field
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential Module
open scoped TensorProduct

universe u

noncomputable section

variable (K A L : Type u) [CommRing K] [CommRing A] [IsDomain A] [Field L]
variable [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- After passage to the fraction field, the determinant of the images
of regular covectors is the image of their regular determinant. -/
theorem fractionCotangent_topExterior {M : Type*} [AddCommGroup M] [Module A M]
    {n : ℕ} (b : Basis (Fin n) A M) (c : Basis (Fin n) A Ω[A⁄K]) (p : M →ₗ[A] Ω[A⁄K]) :
    exteriorPower.ιMulti L n (fun j => KaehlerDifferential.map K K A L (p (b j))) =
      algebraMap A L (LinearMap.toMatrix b c p).det •
        exteriorPower.ιMulti L n (fractionCotangentBasis K A L c) := by
  let C := fractionCotangentBasis K A L c
  let v (j : Fin n) := KaehlerDifferential.map K K A L (p (b j))
  let q := C.constr L v
  have hq : q ∘ C = v := funext fun j => C.constr_basis L v j
  have hMatrix : LinearMap.toMatrix C C q = (algebraMap A L).mapMatrix (LinearMap.toMatrix b c p) := by
    ext i j
    change LinearMap.toMatrix C C q i j = algebraMap A L (LinearMap.toMatrix b c p i j)
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    change C.repr (q (C j)) i = algebraMap A L (c.repr (p (b j)) i)
    rw [show q (C j) = v j from congrFun hq j]
    exact fractionCotangentBasis_repr_map K A L c i (p (b j))
  have h := topExteriorPower_map_basis C C q
  rw [exteriorPower.map_apply_ιMulti, hq, hMatrix, ← RingHom.map_det] at h
  exact h

set_option maxHeartbeats 5300000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the cubed determinant is associated to a branch correction,
dividing by that correction gives the regular cubed canonical lattice
inside the rational top exterior power. -/
theorem fractionCanonicalCubeLattice_eq {M : Type*} [AddCommGroup M] [Module A M]
    {n : ℕ} (b : Basis (Fin n) A M) (c : Basis (Fin n) A Ω[A⁄K]) (p : M →ₗ[A] Ω[A⁄K])
    (e : A) (he : e ≠ 0) (hDet : Associated ((LinearMap.toMatrix b c p).det ^ 3) e) :
    let W := ⋀[L]^n Ω[L⁄K]
    let V := W ⊗[L] (W ⊗[L] W)
    letI : Module A V := Module.compHom V (algebraMap A L)
    let cube (w : W) : V := w ⊗ₜ[L] (w ⊗ₜ[L] w)
    let x := exteriorPower.ιMulti L n (fun j => KaehlerDifferential.map K K A L (p (b j)))
    let y := exteriorPower.ιMulti L n (fractionCotangentBasis K A L c)
    Submodule.span A ({cube y} : Set V) =
      Submodule.span A {((algebraMap A L e)⁻¹) • cube x} := by
  let W := ⋀[L]^n Ω[L⁄K]
  let V := W ⊗[L] (W ⊗[L] W)
  letI : Module A V := Module.compHom V (algebraMap A L)
  letI : IsScalarTower A L V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let cube (w : W) : V := w ⊗ₜ[L] (w ⊗ₜ[L] w)
  let x := exteriorPower.ιMulti L n (fun j => KaehlerDifferential.map K K A L (p (b j)))
  let y := exteriorPower.ιMulti L n (fractionCotangentBasis K A L c)
  let d := (LinearMap.toMatrix b c p).det ^ 3
  have hd : algebraMap A L d ≠ 0 := by
    obtain ⟨u, hu⟩ := hDet
    intro hz
    have hu' : algebraMap A L d * algebraMap A L (u : A) = algebraMap A L e := by
      rw [← map_mul]
      exact congrArg (algebraMap A L) hu
    rw [hz, zero_mul] at hu'
    exact (IsFractionRing.injective A L).ne he (by simpa only [map_zero] using hu'.symm)
  have hxy : x = algebraMap A L (LinearMap.toMatrix b c p).det • y :=
    fractionCotangent_topExterior K A L b c p
  have hCube : cube x = algebraMap A L d • cube y := by
    rw [hxy]
    simp only [cube, d, TensorProduct.smul_tmul_smul, map_mul, pow_succ, pow_zero, one_mul, mul_assoc]
  have hDivide : (algebraMap A L d)⁻¹ • cube x = cube y := by
    rw [hCube, ← mul_smul, inv_mul_cancel₀ hd, one_smul]
  change Submodule.span A ({cube y} : Set V) = Submodule.span A {((algebraMap A L e)⁻¹) • cube x}
  rw [← hDivide]
  exact principalRationalLattice_eq_of_associated hDet (cube x)

end

end Uniruledness.AbelianCover
