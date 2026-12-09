import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Uniruledness.AbelianCover.EtaleCoordinates

/-!
# Étale coordinates where the differential determinant is invertible
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential TensorProduct

noncomputable section

universe u

variable (k A : Type u) [Field k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]

def chartJacobian (b : Module.Basis (Fin 3) A Ω[A⁄k]) (r : Fin 3 → A) :
    Matrix (Fin 3) (Fin 3) A :=
  fun j i => b.repr (D k A (r i)) j

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a principal open where the determinant of the three differentials is
invertible, the functions are étale coordinates. -/
theorem chartJacobianOpen_etale (b₀ : Module.Basis (Fin 3) A Ω[A⁄k]) (r : Fin 3 → A) (d : A)
    (hd : (chartJacobian k A b₀ r).det ∣ d) :
    let S := Localization.Away d
    letI : Algebra k S := ((algebraMap A S).comp (algebraMap k A)).toAlgebra
    Etale (cubeChartCoordinateMap k S (algebraMap A S ∘ r)) := by
  let S := Localization.Away d
  let _ : Algebra k S := ((algebraMap A S).comp (algebraMap k A)).toAlgebra
  let _ : IsScalarTower k A S := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra.Etale A S := Algebra.Etale.of_isLocalizationAway d
  let _ : Algebra.Smooth k S := Algebra.Smooth.comp k A S
  let E := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A S
  let B := (b₀.baseChange S).map E
  let F (i : Fin 3) := D k S (algebraMap A S (r i))
  let ℓ : Ω[S⁄k] →ₗ[S] Ω[S⁄k] := B.constr S F
  have hMatrix : LinearMap.toMatrix B B ℓ = (algebraMap A S).mapMatrix (chartJacobian k A b₀ r) := by
    apply Matrix.ext
    intro j i
    rw [LinearMap.toMatrix_apply]
    change B.repr ((B.constr S F) (B i)) j = _
    rw [Module.Basis.constr_basis]
    change (b₀.baseChange S).repr (E.symm (D k S (algebraMap A S (r i)))) j =
      algebraMap A S (b₀.repr (D k A (r i)) j)
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
      Module.Basis.baseChange_repr_tmul,
      Algebra.smul_def, mul_one]
  let _ : Module.Free S Ω[S⁄k] := Module.Free.of_basis B
  let _ : Module.Finite S Ω[S⁄k] := Module.Finite.of_basis B
  have hDet : IsUnit ℓ.det := by
    rw [← LinearMap.det_toMatrix B, hMatrix, ← RingHom.map_det]
    exact isUnit_of_dvd_unit (map_dvd (algebraMap A S) hd) (IsLocalization.Away.algebraMap_isUnit d)
  have hUnit : IsUnit ℓ := (LinearMap.isUnit_iff_isUnit_det ℓ).mpr hDet
  let e := LinearEquiv.ofBijective ℓ ((Module.End.isUnit_iff ℓ).mp hUnit)
  let b := B.map e
  have hb (i : Fin 3) : b i = D k S ((algebraMap A S ∘ r) i) := by
    change (B.constr S F) (B i) = F i
    rw [Module.Basis.constr_basis]
  exact cubeChartCoordinateMap_etale_of_basis k S (algebraMap A S ∘ r) b hb

end

end Uniruledness.AbelianCover
