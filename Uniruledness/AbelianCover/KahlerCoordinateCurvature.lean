import Mathlib.LinearAlgebra.Matrix.ToLin
import Uniruledness.AbelianCover.KahlerCoordinateLeviCivita
import Uniruledness.AbelianCover.LocalComplexConnectionCurvature
import Uniruledness.AbelianCover.ModelChristoffelConnection

/-!
# Real tangent curvature in a holomorphic coordinate frame
-/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped Manifold Matrix Matrix.Norms.Elementwise Topology

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

local notation "V" => I → ℂ
local notation "E" => J → ℝ

/-- The matrix of the Hermitian connection in the holomorphic frame. -/
def kahlerCoordinateMatrixConnection (H : V → Matrix I I ℂ) (x u : V) : Matrix I I ℂ :=
  (H x)⁻¹ * hermitianMatrixPartial H x u

private theorem kahlerCoordinateMatrixConnection_add (H : V → Matrix I I ℂ) (x u v : V) :
    kahlerCoordinateMatrixConnection H x (u + v) =
      kahlerCoordinateMatrixConnection H x u + kahlerCoordinateMatrixConnection H x v := by
  simp only [kahlerCoordinateMatrixConnection, ← hermitianMatrixPartialLinear_apply H x,
    map_add, Matrix.mul_add]

private theorem kahlerCoordinateMatrixConnection_smul (H : V → Matrix I I ℂ) (x : V)
    (a : ℝ) (u : V) :
    kahlerCoordinateMatrixConnection H x (a • u) = a • kahlerCoordinateMatrixConnection H x u := by
  have hCast : (a : ℂ) • u = a • u := IsScalarTower.algebraMap_smul ℂ a u
  rw [← hCast, kahlerCoordinateMatrixConnection, kahlerCoordinateMatrixConnection,
    ← hermitianMatrixPartialLinear_apply H x, LinearMap.map_smul,
    hermitianMatrixPartialLinear_apply, Matrix.mul_smul]
  exact IsScalarTower.algebraMap_smul ℂ a _

private theorem modelConnectionBilinear_kahler (C : E ≃L[ℝ] V) (H : V → Matrix I I ℂ)
    (y u v : E) :
    modelConnectionBilinear (kahlerRealCoordinateConnection C H) y u v =
      C.symm (kahlerCoordinateMatrixConnection H (C y) (C u) *ᵥ C v) := by
  let B := modelConnectionBilinear (kahlerRealCoordinateConnection C H) y
  let A := kahlerCoordinateMatrixConnection H (C y)
  let e := Pi.basisFun ℝ J
  let F (v : E) : E →ₗ[ℝ] E :=
    { toFun := fun u => C.symm (A (C u) *ᵥ C v)
      map_add' := fun u w => by
        simp only [map_add, A, kahlerCoordinateMatrixConnection_add, Matrix.add_mulVec]
      map_smul' := fun a u => by
        simp only [RingHom.id_apply, map_smul, A, kahlerCoordinateMatrixConnection_smul, Matrix.smul_mulVec] }
  let G (u : E) : E →ₗ[ℝ] E :=
    { toFun := fun v => C.symm (A (C u) *ᵥ C v)
      map_add' := fun v w => by simp only [map_add, Matrix.mulVec_add]
      map_smul' := fun a v => by simp only [RingHom.id_apply, map_smul, Matrix.mulVec_smul] }
  have hBasis (i j : J) : B (e i) (e j) = F (e j) (e i) := by
    simp only [e, Pi.basisFun_apply, B, modelConnectionBilinear_single]
    rfl
  have hLeft (j : J) : (B.flip (e j)).toLinearMap = F (e j) :=
    e.ext (fun i => hBasis i j)
  have hRight : (B u).toLinearMap = G u :=
    e.ext (fun j => DFunLike.congr_fun (hLeft j) u)
  exact DFunLike.congr_fun hRight v

private def mulVecAt (w : V) : Matrix I I ℂ →L[ℝ] V :=
  letI : FiniteDimensional ℝ (Matrix I I ℂ) := Module.Finite.matrix
  ({ toFun := fun A => A *ᵥ w
     map_add' := fun A B => Matrix.add_mulVec A B w
     map_smul' := fun a A => Matrix.smul_mulVec a A w } : Matrix I I ℂ →ₗ[ℝ] V).toContinuousLinearMap

private def constantCoordinateField (u : E) (x : E) : TangentSpace (𝓘(ℝ, E)) x := u

private theorem constantCoordinateField_bracket (y u v : E) :
    VectorField.mlieBracket (𝓘(ℝ, E)) (constantCoordinateField u) (constantCoordinateField v) y = 0 := by
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  change VectorField.lieBracketWithin ℝ (fun _ : E => u) (fun _ : E => v) Set.univ y = 0
  simp [VectorField.lieBracketWithin, fderivWithin_univ]

/-- The matrix curvature is the actual tangent curvature of the
real coordinate connection, transported to the holomorphic frame. -/
theorem kahlerRealCoordinateConnection_curvature_eq
    (C : E ≃L[ℝ] V) (H : V → Matrix I I ℂ) (y u v w : E)
    (hA : ∀ z, DifferentiableAt ℝ (fun x => kahlerCoordinateMatrixConnection H x z) (C y)) :
    C (covariantCurvature (𝓘(ℝ, E)) (modelCovariantDerivative (kahlerRealCoordinateConnection C H))
        (constantCoordinateField u) (constantCoordinateField v) (constantCoordinateField w) y) =
      localComplexConnectionCurvature (kahlerCoordinateMatrixConnection H) (C y) (C u) (C v) *ᵥ C w := by
  let A := kahlerCoordinateMatrixConnection H
  let Γ := kahlerRealCoordinateConnection C H
  have hDir (p q : E) : covariantInDirection (𝓘(ℝ, E)) (modelCovariantDerivative Γ)
      (constantCoordinateField p) (constantCoordinateField q) = fun z => C.symm (A (C z) (C p) *ᵥ C q) := by
    funext z
    change modelCovariantDerivative Γ (fun _ : E => q) z p = _
    rw [modelCovariantDerivative_apply, fderiv_fun_const]
    change ((0 : E →L[ℝ] E) p + modelConnectionBilinear Γ z p q : E) = _
    rw [zero_apply, zero_add]
    exact modelConnectionBilinear_kahler C H z p q
  have hD (p q r : E) :
      fderiv ℝ (fun z => C.symm (A (C z) (C p) *ᵥ C q)) y r =
        C.symm (fderiv ℝ (fun z => A z (C p)) (C y) (C r) *ᵥ C q) := by
    let L := C.symm.toContinuousLinearMap.comp (mulVecAt (C q))
    have h := L.hasFDerivAt.comp y ((hA (C p)).hasFDerivAt.comp y C.toContinuousLinearMap.hasFDerivAt)
    change HasFDerivAt (fun z => C.symm (A (C z) (C p) *ᵥ C q)) _ y at h
    rw [h.fderiv]
    rfl
  change C (covariantCurvature (𝓘(ℝ, E)) (modelCovariantDerivative Γ)
      (constantCoordinateField u) (constantCoordinateField v) (constantCoordinateField w) y) = _
  simp only [covariantCurvature, hDir, constantCoordinateField_bracket, map_zero, sub_zero]
  change C (modelCovariantDerivative Γ (fun z => C.symm (A (C z) (C v) *ᵥ C w)) y u -
    modelCovariantDerivative Γ (fun z => C.symm (A (C z) (C u) *ᵥ C w)) y v) = _
  rw [modelCovariantDerivative_apply, modelCovariantDerivative_apply]
  let U : E → E := fun z => C.symm (A (C z) (C v) *ᵥ C w)
  let W : E → E := fun z => C.symm (A (C z) (C u) *ᵥ C w)
  change C ((fderiv ℝ U y u + modelConnectionBilinear Γ y u (U y)) -
    (fderiv ℝ W y v + modelConnectionBilinear Γ y v (W y))) = _
  simp only [U, W, hD, Γ, modelConnectionBilinear_kahler, map_add, map_sub, C.apply_symm_apply, A]
  rw [localComplexConnectionCurvature, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel

private theorem modelCurvature_eventuallyEq
    (Γ Δ : E → J → J → J → ℝ) (y u v w : E) (hNear : Γ =ᶠ[𝓝 y] Δ) :
    covariantCurvature (𝓘(ℝ, E)) (modelCovariantDerivative Γ)
        (constantCoordinateField u) (constantCoordinateField v) (constantCoordinateField w) y =
      covariantCurvature (𝓘(ℝ, E)) (modelCovariantDerivative Δ)
        (constantCoordinateField u) (constantCoordinateField v) (constantCoordinateField w) y := by
  have hPoint : modelConnectionBilinear Γ y = modelConnectionBilinear Δ y := by
    unfold modelConnectionBilinear
    rw [hNear.self_of_nhds]
  have hDir (Λ : E → J → J → J → ℝ) (p q : E) :
      covariantInDirection (𝓘(ℝ, E)) (modelCovariantDerivative Λ)
        (constantCoordinateField p) (constantCoordinateField q) =
      fun z => modelConnectionBilinear Λ z p q := by
    funext z
    change modelCovariantDerivative Λ (fun _ : E => q) z p = _
    rw [modelCovariantDerivative_apply, fderiv_fun_const]
    change ((0 : E →L[ℝ] E) p + modelConnectionBilinear Λ z p q : E) = _
    rw [zero_apply, zero_add]
  have hEval (p q : E) :
      (fun z => modelConnectionBilinear Γ z p q) =ᶠ[𝓝 y]
        fun z => modelConnectionBilinear Δ z p q := by
    filter_upwards [hNear] with z hz
    unfold modelConnectionBilinear
    rw [hz]
  simp only [covariantCurvature, hDir, constantCoordinateField_bracket, map_zero, sub_zero]
  change (modelCovariantDerivative Γ (fun z => modelConnectionBilinear Γ z v w) y u : E) -
      modelCovariantDerivative Γ (fun z => modelConnectionBilinear Γ z u w) y v =
    modelCovariantDerivative Δ (fun z => modelConnectionBilinear Δ z v w) y u -
      modelCovariantDerivative Δ (fun z => modelConnectionBilinear Δ z u w) y v
  simp only [modelCovariantDerivative_apply, (hEval v w).fderiv_eq (𝕜 := ℝ),
    (hEval u w).fderiv_eq (𝕜 := ℝ), hPoint]

open scoped ComplexOrder in
/-- The curvature of the underlying Levi–Civita connection of a Kähler
metric is the curvature of H⁻¹ ∂H in its holomorphic frame. -/
theorem kahlerRealChristoffel_curvature_eq
    (C : E ≃L[ℝ] V) (H : V → Matrix I I ℂ) (ω : V → V [⋀^Fin 2]→L[ℝ] ℝ) (y u v w : E)
    (hH : ∀ᶠ z in 𝓝 (C y), ∀ i j, DifferentiableAt ℝ (fun p => H p i j) z)
    (hPos : ∀ᶠ z in 𝓝 (C y), (H z).PosDef)
    (hClosed : ∀ᶠ z in 𝓝 (C y), DifferentiableAt ℝ ω z ∧ extDeriv ω z = 0)
    (hForm : ∀ᶠ z in 𝓝 (C y), ∀ i j : I, ∀ a b : ℂ,
      ω z ![Pi.single i a, Pi.single j b] = (star a * H z i j * b).im)
    (hA : ∀ z, DifferentiableAt ℝ (fun x => kahlerCoordinateMatrixConnection H x z) (C y)) :
    C (covariantCurvature (𝓘(ℝ, E))
        (modelCovariantDerivative (coordinateChristoffel (kahlerRealCoordinateMetric C H)))
        (fun _ => u) (fun _ => v) (fun _ => w) y) =
      localComplexConnectionCurvature (kahlerCoordinateMatrixConnection H) (C y) (C u) (C v) *ᵥ C w := by
  have hNear : kahlerRealCoordinateConnection C H =ᶠ[𝓝 y]
      coordinateChristoffel (kahlerRealCoordinateMetric C H) := by
    filter_upwards [C.continuousAt.eventually hH, C.continuousAt.eventually hPos.eventually_nhds,
      C.continuousAt.eventually hClosed, C.continuousAt.eventually hForm.eventually_nhds] with z hz hp hc hf
    exact kahlerRealCoordinateConnection_eq_christoffel_of_closedForm C H ω z hz hp hc.1 hf hc.2
  change C (covariantCurvature (𝓘(ℝ, E)) _
      (constantCoordinateField u) (constantCoordinateField v) (constantCoordinateField w) y) = _
  rw [← modelCurvature_eventuallyEq _ _ y u v w hNear]
  exact kahlerRealCoordinateConnection_curvature_eq C H y u v w hA

end

end Uniruledness.AbelianCover
