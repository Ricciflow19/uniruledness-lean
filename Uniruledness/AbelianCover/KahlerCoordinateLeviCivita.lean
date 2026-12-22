import Mathlib.LinearAlgebra.Matrix.PosDef
import Uniruledness.AbelianCover.KahlerClosedFormConnection
import Uniruledness.AbelianCover.CoordinateLeviCivita

/-!
# Agreement of the Kähler and real coordinate connections
-/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped BigOperators ComplexOrder Matrix Topology

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

local notation "V" => I → ℂ
local notation "E" => J → ℝ

/-- The real pairing underlying a complex matrix. -/
def hermitianRealPair (H : Matrix I I ℂ) (u v : V) : ℝ :=
  (star u ⬝ᵥ (H *ᵥ v)).re

omit [DecidableEq I] in
private theorem hermitianRealPair_symm (H : Matrix I I ℂ) (hH : H.IsHermitian) (u v : V) :
    hermitianRealPair H u v = hermitianRealPair H v u := by
  unfold hermitianRealPair
  rw [star_dotProduct, star_mulVec, ← dotProduct_mulVec, hH.eq]
  rfl

private def hermitianRealPairRight (H : Matrix I I ℂ) (u : V) : V →ₗ[ℝ] ℝ where
  toFun := hermitianRealPair H u
  map_add' v w := by
    unfold hermitianRealPair
    rw [Matrix.mulVec_add, dotProduct_add, Complex.add_re]
  map_smul' a v := by
    change (star u ⬝ᵥ (H *ᵥ (a • v))).re = a * (star u ⬝ᵥ (H *ᵥ v)).re
    rw [Matrix.mulVec_smul, dotProduct_smul]
    exact Complex.reCLM.map_smul a _

omit [DecidableEq I] in
private theorem hermitianRealPair_fderiv (H : V → Matrix I I ℂ) (x w u v : V)
    (hH : ∀ i j, DifferentiableAt ℝ (fun y => H y i j) x) :
    fderiv ℝ (fun y => hermitianRealPair (H y) u v) x w =
      hermitianRealPair (hermitianDerivativeMatrix H x w) u v := by
  let L (i j : I) : V →L[ℝ] ℂ :=
    star u i • (v j • fderiv ℝ (fun y => H y i j) x)
  have hD (i j : I) : HasFDerivAt (fun y => star u i * (H y i j * v j)) (L i j) x :=
    ((hH i j).hasFDerivAt.mul_const (v j)).const_mul (star u i)
  have hSum : HasFDerivAt (fun y => ∑ i, ∑ j, star u i * (H y i j * v j))
      (∑ i, ∑ j, L i j) x :=
    HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hD i j))
  have hPair : HasFDerivAt (fun y => hermitianRealPair (H y) u v)
      (Complex.reCLM.comp (∑ i, ∑ j, L i j)) x := by
    have heq : (fun y => hermitianRealPair (H y) u v) =
        Complex.reCLM ∘ (fun y => ∑ i, ∑ j, star u i * (H y i j * v j)) := by
      funext y
      simp only [hermitianRealPair, Matrix.mulVec, dotProduct, Finset.mul_sum,
        Function.comp_apply, Complex.reCLM_apply]
    rw [heq]
    exact Complex.reCLM.hasFDerivAt.comp x hSum
  rw [hPair.fderiv]
  simp only [ContinuousLinearMap.comp_apply, sum_apply, L, smul_apply, Complex.reCLM_apply,
    smul_eq_mul, hermitianRealPair, Matrix.mulVec, dotProduct, Finset.mul_sum, Matrix.of_apply,
    mul_comm (v _)]

private theorem hermitianRealPair_connectionCompatibility
    (H : V → Matrix I I ℂ) (x w u v : V)
    (hH : ∀ i j, DifferentiableAt ℝ (fun y => H y i j) x)
    (hHerm : ∀ᶠ y in 𝓝 x, (H y).IsHermitian) (hInv : IsUnit (H x).det) :
    let A := (H x)⁻¹ * hermitianMatrixPartial H x w
    hermitianRealPair (hermitianDerivativeMatrix H x w) u v =
      hermitianRealPair (H x) (A *ᵥ u) v + hermitianRealPair (H x) u (A *ᵥ v) := by
  let A := (H x)⁻¹ * hermitianMatrixPartial H x w
  change _ = hermitianRealPair (H x) (A *ᵥ u) v + hermitianRealPair (H x) u (A *ᵥ v)
  unfold hermitianRealPair
  rw [← Complex.add_re, star_mulVec A u,
    ← dotProduct_mulVec (star u) Aᴴ (H x *ᵥ v),
    Matrix.mulVec_mulVec v Aᴴ (H x), Matrix.mulVec_mulVec v (H x) A,
    ← dotProduct_add, ← Matrix.add_mulVec]
  exact congrArg (fun M : Matrix I I ℂ => (star u ⬝ᵥ (M *ᵥ v)).re)
    (hermitianMatrixPartial_metricCompatibility H x w hH hHerm hInv).symm

/-- The real metric matrix in a chosen real linear coordinate system. -/
def kahlerRealCoordinateMetric (C : E ≃L[ℝ] V) (H : V → Matrix I I ℂ) (y : E) : Matrix J J ℝ :=
  Matrix.of (fun i j => hermitianRealPair (H (C y)) (C (Pi.single i 1)) (C (Pi.single j 1)))

/-- Real coordinate coefficients of the Hermitian connection. -/
def kahlerRealCoordinateConnection (C : E ≃L[ℝ] V) (H : V → Matrix I I ℂ) (y : E)
    (k i j : J) : ℝ :=
  C.symm (((H (C y))⁻¹ * hermitianMatrixPartial H (C y) (C (Pi.single i 1))) *ᵥ
    C (Pi.single j 1)) k

omit [DecidableEq I] in
private theorem hermitianRealPair_coordinate_sum (C : E ≃L[ℝ] V) (A : Matrix I I ℂ)
    (u : V) (a : E) :
    (∑ l : J, hermitianRealPair A u (C (Pi.single l 1)) * a l) = hermitianRealPair A u (C a) := by
  let L := (hermitianRealPairRight A u).comp C.toLinearEquiv.toLinearMap
  have hSum : ∑ l : J, a l • Pi.single l 1 = a := by
    funext l
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]
  have hL := congrArg L hSum
  simp only [map_sum, map_smul, smul_eq_mul] at hL
  change (∑ l, L (Pi.single l 1) * a l) = L a
  simpa only [mul_comm] using hL

/-- Real coordinates preserve positive definiteness of the Hermitian metric. -/
theorem kahlerRealCoordinateMetric_posDef (C : E ≃L[ℝ] V) (H : V → Matrix I I ℂ)
    (y : E) (hPos : (H (C y)).PosDef) : (kahlerRealCoordinateMetric C H y).PosDef := by
  let A := H (C y)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    change hermitianRealPair A (C (Pi.single j 1)) (C (Pi.single i 1)) =
      hermitianRealPair A (C (Pi.single i 1)) (C (Pi.single j 1))
    exact hermitianRealPair_symm A hPos.isHermitian _ _
  · intro a ha
    have hCoord (k : J) :
        (kahlerRealCoordinateMetric C H y *ᵥ a) k =
          hermitianRealPair A (C (Pi.single k 1)) (C a) :=
      hermitianRealPair_coordinate_sum C A (C (Pi.single k 1)) a
    have hFull : star a ⬝ᵥ (kahlerRealCoordinateMetric C H y *ᵥ a) =
        hermitianRealPair A (C a) (C a) := by
      simp only [dotProduct, hCoord, star_trivial]
      simp_rw [hermitianRealPair_symm A hPos.isHermitian _ (C a), mul_comm (a _)]
      exact hermitianRealPair_coordinate_sum C A (C a) a
    rw [hFull]
    have hCa : C a ≠ 0 := fun h => ha (C.injective (h.trans C.map_zero.symm))
    exact (Complex.pos_iff.mp (hPos.dotProduct_mulVec_pos hCa)).1

private theorem coordinateConnectionLowered_kahler (C : E ≃L[ℝ] V) (H : V → Matrix I I ℂ)
    (y : E) (k i j : J) :
    coordinateConnectionLowered (kahlerRealCoordinateMetric C H y)
        (kahlerRealCoordinateConnection C H y) k i j =
      hermitianRealPair (H (C y)) (C (Pi.single k 1))
        (((H (C y))⁻¹ * hermitianMatrixPartial H (C y) (C (Pi.single i 1))) *ᵥ
          C (Pi.single j 1)) := by
  let z := ((H (C y))⁻¹ * hermitianMatrixPartial H (C y) (C (Pi.single i 1))) *ᵥ C (Pi.single j 1)
  change (∑ l, hermitianRealPair (H (C y)) (C (Pi.single k 1)) (C (Pi.single l 1)) *
      C.symm z l) = hermitianRealPair (H (C y)) (C (Pi.single k 1)) z
  rw [hermitianRealPair_coordinate_sum, C.apply_symm_apply]

/-- In real coordinates, the torsion-free Hermitian connection
is the Levi–Civita connection of the underlying Riemannian metric. -/
theorem kahlerRealCoordinateConnection_eq_christoffel
    (C : E ≃L[ℝ] V) (H : V → Matrix I I ℂ) (y : E)
    (hH : ∀ i j, DifferentiableAt ℝ (fun z => H z i j) (C y))
    (hHerm : ∀ᶠ z in 𝓝 (C y), (H z).IsHermitian)
    (hInv : IsUnit (H (C y)).det)
    (hG : IsUnit (kahlerRealCoordinateMetric C H y).det)
    (hClosed : ∀ i j k, hermitianMatrixPartial H (C y) (Pi.single i 1) k j =
      hermitianMatrixPartial H (C y) (Pi.single j 1) k i) :
    kahlerRealCoordinateConnection C H y = coordinateChristoffel (kahlerRealCoordinateMetric C H) y := by
  apply coordinateChristoffel_unique _ _ hG
  · intro k i j
    unfold kahlerRealCoordinateConnection
    rw [hermitianMatrixPartial_connection_torsionFree H (C y) hClosed]
  · intro i j k
    let f (z : V) := hermitianRealPair (H z) (C (Pi.single j 1)) (C (Pi.single k 1))
    have hf : DifferentiableAt ℝ f (C y) := by
      unfold f hermitianRealPair Matrix.mulVec dotProduct
      fun_prop
    have h := (hf.hasFDerivAt.comp y C.toContinuousLinearMap.hasFDerivAt).fderiv
    unfold metricCoordinateDerivative coordinatePartial
    change fderiv ℝ (f ∘ C) y (Pi.single i 1) = _
    rw [h, coordinateConnectionLowered_kahler, coordinateConnectionLowered_kahler]
    change fderiv ℝ f (C y) (C (Pi.single i 1)) = _
    rw [hermitianRealPair_fderiv H (C y) _ _ _ hH, hermitianRealPair_connectionCompatibility
      H (C y) _ _ _ hH hHerm hInv]
    rw [hermitianRealPair_symm _ hHerm.self_of_nhds
      (((H (C y))⁻¹ * hermitianMatrixPartial H (C y) (C (Pi.single i 1))) *ᵥ C (Pi.single j 1))]

/-- For a positive Hermitian metric with closed associated form, the
underlying real Christoffel symbols come from its Hermitian connection. -/
theorem kahlerRealCoordinateConnection_eq_christoffel_of_closedForm
    (C : E ≃L[ℝ] V) (H : V → Matrix I I ℂ) (ω : V → V [⋀^Fin 2]→L[ℝ] ℝ) (y : E)
    (hH : ∀ i j, DifferentiableAt ℝ (fun z => H z i j) (C y))
    (hPos : ∀ᶠ z in 𝓝 (C y), (H z).PosDef)
    (hω : DifferentiableAt ℝ ω (C y))
    (hForm : ∀ᶠ z in 𝓝 (C y), ∀ i j : I, ∀ a b : ℂ,
      ω z ![Pi.single i a, Pi.single j b] = (star a * H z i j * b).im)
    (hClosed : extDeriv ω (C y) = 0) :
    kahlerRealCoordinateConnection C H y = coordinateChristoffel (kahlerRealCoordinateMetric C H) y := by
  have hHerm := hPos.mono (fun _ hz => hz.isHermitian)
  have hInv := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.PosDef.isUnit hPos.self_of_nhds)
  have hG := (Matrix.isUnit_iff_isUnit_det _).mp (kahlerRealCoordinateMetric_posDef C H y hPos.self_of_nhds).isUnit
  apply kahlerRealCoordinateConnection_eq_christoffel C H y hH hHerm hInv hG
  exact hermitianMatrixPartial_symm_of_closedForm H ω (C y) hH hHerm hω hForm hClosed

end

end Uniruledness.AbelianCover
