import Uniruledness.AbelianCover.CoordinatePullbackCurvature
import Mathlib.LinearAlgebra.Trace

/-! Ricci curvature as the trace of the curvature endomorphism. -/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped BigOperators ContDiff Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev V := I → ℝ

omit [DecidableEq I] in
private theorem coordinateConnectionMatrix_add_velocity (Γ : I → I → I → ℝ) (u v : V (I := I)) :
    coordinateConnectionMatrix Γ (u + v) = coordinateConnectionMatrix Γ u + coordinateConnectionMatrix Γ v := by
  ext i j
  simp only [coordinateConnectionMatrix, Matrix.of_apply, Matrix.add_apply, Pi.add_apply,
    add_mul, Finset.sum_add_distrib]

omit [DecidableEq I] in
private theorem coordinateConnectionMatrix_smul_velocity (Γ : I → I → I → ℝ) (a : ℝ) (v : V (I := I)) :
    coordinateConnectionMatrix Γ (a • v) = a • coordinateConnectionMatrix Γ v := by
  ext i j
  simp only [coordinateConnectionMatrix, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

omit [DecidableEq I] in
private theorem matrixDirectionalDerivative_smul (A : V (I := I) → Matrix I I ℝ) (a : ℝ) (x u : V (I := I))
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x) :
    matrixDirectionalDerivative (fun y => a • A y) x u = a • matrixDirectionalDerivative A x u := by
  ext i j
  exact congrArg (fun L : V (I := I) →L[ℝ] ℝ => L u) ((hA i j).hasFDerivAt.const_smul a).fderiv

private theorem coordinateConnectionMatrix_differentiableAt (g : V (I := I) → Matrix I I ℝ)
    (x v : V (I := I)) (hΓ : ∀ a b c, ContDiffAt ℝ 1 (fun y => coordinateChristoffel g y a b c) x) (i j : I) :
    DifferentiableAt ℝ (fun y => coordinateConnectionMatrix (coordinateChristoffel g y) v i j) x :=
  (coordinateConnectionMatrix_family_contDiffAt (coordinateChristoffel g) id (fun _ => v) x
    hΓ contDiffAt_id contDiffAt_const i j).differentiableAt one_ne_zero

private theorem coordinateCurvatureEndomorphism_antisymm (g : V (I := I) → Matrix I I ℝ) (x u v : V (I := I)) :
    coordinateCurvatureEndomorphism g x u v = -coordinateCurvatureEndomorphism g x v u := by
  unfold coordinateCurvatureEndomorphism
  ext a b
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply]
  ring

theorem coordinateCurvatureEndomorphism_add_right (g : V (I := I) → Matrix I I ℝ) (x u v w : V (I := I))
    (hΓ : ∀ a b c, ContDiffAt ℝ 1 (fun y => coordinateChristoffel g y a b c) x) :
    coordinateCurvatureEndomorphism g x u (v + w) =
      coordinateCurvatureEndomorphism g x u v + coordinateCurvatureEndomorphism g x u w := by
  let C (v : V (I := I)) (y : V (I := I)) := coordinateConnectionMatrix (coordinateChristoffel g y) v
  have hDir : matrixDirectionalDerivative (C u) x (v + w) =
      matrixDirectionalDerivative (C u) x v + matrixDirectionalDerivative (C u) x w := by
    ext i j
    exact map_add (fderiv ℝ (fun y => C u y i j) x) v w
  have hAdd : C (v + w) = fun y => C v y + C w y :=
    funext fun y => coordinateConnectionMatrix_add_velocity (coordinateChristoffel g y) v w
  change matrixDirectionalDerivative (C (v + w)) x u - matrixDirectionalDerivative (C u) x (v + w) +
      C u x * C (v + w) x - C (v + w) x * C u x = _
  rw [hDir, hAdd, matrixDirectionalDerivative_add (C v) (C w) x u
    (coordinateConnectionMatrix_differentiableAt g x v hΓ) (coordinateConnectionMatrix_differentiableAt g x w hΓ)]
  simp only [Matrix.mul_add, Matrix.add_mul, coordinateCurvatureEndomorphism]
  change _ = (matrixDirectionalDerivative (C v) x u - matrixDirectionalDerivative (C u) x v +
    C u x * C v x - C v x * C u x) + (matrixDirectionalDerivative (C w) x u -
      matrixDirectionalDerivative (C u) x w + C u x * C w x - C w x * C u x)
  abel

theorem coordinateCurvatureEndomorphism_smul_right (g : V (I := I) → Matrix I I ℝ) (x u v : V (I := I)) (a : ℝ)
    (hΓ : ∀ i j k, ContDiffAt ℝ 1 (fun y => coordinateChristoffel g y i j k) x) :
    coordinateCurvatureEndomorphism g x u (a • v) = a • coordinateCurvatureEndomorphism g x u v := by
  let C (v : V (I := I)) (y : V (I := I)) := coordinateConnectionMatrix (coordinateChristoffel g y) v
  have hDir : matrixDirectionalDerivative (C u) x (a • v) = a • matrixDirectionalDerivative (C u) x v := by
    ext i j
    exact map_smul (fderiv ℝ (fun y => C u y i j) x) a v
  have hSmul : C (a • v) = fun y => a • C v y :=
    funext fun y => coordinateConnectionMatrix_smul_velocity (coordinateChristoffel g y) a v
  change matrixDirectionalDerivative (C (a • v)) x u - matrixDirectionalDerivative (C u) x (a • v) +
      C u x * C (a • v) x - C (a • v) x * C u x = _
  rw [hDir, hSmul, matrixDirectionalDerivative_smul (C v) a x u
    (coordinateConnectionMatrix_differentiableAt g x v hΓ)]
  change a • matrixDirectionalDerivative (C v) x u - a • matrixDirectionalDerivative (C u) x v +
      C u x * (a • C v x) - (a • C v x) * C u x =
    a • (matrixDirectionalDerivative (C v) x u - matrixDirectionalDerivative (C u) x v +
      C u x * C v x - C v x * C u x)
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add]

theorem coordinateCurvatureEndomorphism_add_left (g : V (I := I) → Matrix I I ℝ) (x u v w : V (I := I))
    (hΓ : ∀ a b c, ContDiffAt ℝ 1 (fun y => coordinateChristoffel g y a b c) x) :
    coordinateCurvatureEndomorphism g x (u + v) w =
      coordinateCurvatureEndomorphism g x u w + coordinateCurvatureEndomorphism g x v w := by
  rw [coordinateCurvatureEndomorphism_antisymm g x (u + v) w,
    coordinateCurvatureEndomorphism_add_right g x w u v hΓ, neg_add,
    ← coordinateCurvatureEndomorphism_antisymm g x u w, ← coordinateCurvatureEndomorphism_antisymm g x v w]

theorem coordinateCurvatureEndomorphism_smul_left (g : V (I := I) → Matrix I I ℝ) (x u v : V (I := I)) (a : ℝ)
    (hΓ : ∀ i j k, ContDiffAt ℝ 1 (fun y => coordinateChristoffel g y i j k) x) :
    coordinateCurvatureEndomorphism g x (a • u) v = a • coordinateCurvatureEndomorphism g x u v := by
  rw [coordinateCurvatureEndomorphism_antisymm g x (a • u) v,
    coordinateCurvatureEndomorphism_smul_right g x v u a hΓ, ← smul_neg,
    ← coordinateCurvatureEndomorphism_antisymm g x u v]

/-- For fixed `u` and `v`, the endomorphism whose trace is `Ric(u,v)`. -/
def coordinateRicciTraceMap (g : V (I := I) → Matrix I I ℝ) (x u v : V (I := I))
    (hΓ : ∀ i j k, ContDiffAt ℝ 1 (fun y => coordinateChristoffel g y i j k) x) : V (I := I) →ₗ[ℝ] V (I := I) where
  toFun w := coordinateCurvatureEndomorphism g x w v *ᵥ u
  map_add' a b := by rw [coordinateCurvatureEndomorphism_add_left g x a b v hΓ, Matrix.add_mulVec]
  map_smul' a b := by rw [coordinateCurvatureEndomorphism_smul_left g x b v a hΓ, Matrix.smul_mulVec]; rfl

@[simp] theorem coordinateRicciTraceMap_apply (g : V (I := I) → Matrix I I ℝ) (x u v w : V (I := I))
    (hΓ : ∀ i j k, ContDiffAt ℝ 1 (fun y => coordinateChristoffel g y i j k) x) :
    coordinateRicciTraceMap g x u v hΓ w = coordinateCurvatureEndomorphism g x w v *ᵥ u := rfl

private theorem coordinateRicciTraceMap_trace_basis (g : V (I := I) → Matrix I I ℝ) (x : V (I := I))
    (hΓ : ∀ a b c, ContDiffAt ℝ 1 (fun y => coordinateChristoffel g y a b c) x)
    (hSymm : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a) (i j : I) :
    LinearMap.trace ℝ (V (I := I)) (coordinateRicciTraceMap g x (Pi.single i 1) (Pi.single j 1) hΓ) =
      ricciFromConnection (coordinateChristoffel g x)
        (connectionCoordinateDerivative (coordinateChristoffel g) x) i j := by
  let Γ := coordinateChristoffel g
  let e (i : I) : V (I := I) := Pi.single i 1
  let C (i : I) (y : V (I := I)) := coordinateConnectionMatrix (Γ y) (e i)
  let dΓ := connectionCoordinateDerivative Γ x
  have hC (l k m : I) (y : V (I := I)) : C l y k m = Γ y k l m := by
    simp [C, e, coordinateConnectionMatrix, Pi.single_apply]
  have hD (l a k m : I) : matrixDirectionalDerivative (C a) x (e l) k m = dΓ l k a m := by
    change fderiv ℝ (fun y => C a y k m) x (e l) = _
    simp only [hC]
    rfl
  have hNear : ∀ᶠ y in 𝓝 x, ∀ a b c, Γ y a b c = Γ y a c b :=
    (eventually_eventually_nhds.mpr hSymm).mono fun y hy => coordinateChristoffel_lower_indices_symm g y hy
  have hAt := hNear.self_of_nhds
  have hdSym (l a b c : I) : dΓ l a b c = dΓ l a c b := by
    have h : (fun y => Γ y a b c) =ᶠ[𝓝 x] fun y => Γ y a c b := hNear.mono fun y hy => hy a b c
    exact congrArg (fun T : V (I := I) →L[ℝ] ℝ => T (e l)) (h.fderiv_eq (𝕜 := ℝ))
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ I), LinearMap.toMatrix_eq_toMatrix']
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix'_apply, coordinateRicciTraceMap_apply,
    Matrix.mulVec_single_one, Matrix.col, ricciFromConnection]
  apply Finset.sum_congr rfl
  intro k _
  change (matrixDirectionalDerivative (C j) x (e k) - matrixDirectionalDerivative (C k) x (e j) +
      C k x * C j x - C j x * C k x) k i = _
  simp only [Matrix.sub_apply, Matrix.add_apply, hD, Matrix.mul_apply, hC, Finset.sum_sub_distrib]
  rw [hdSym k k j i, hdSym j k k i]
  have hP : ∑ l, Γ x k k l * Γ x l j i = ∑ l, Γ x k k l * Γ x l i j :=
    Finset.sum_congr rfl fun l _ => congrArg (fun d => Γ x k k l * d) (hAt l j i)
  have hQ : ∑ l, Γ x k j l * Γ x l k i = ∑ l, Γ x k j l * Γ x l i k :=
    Finset.sum_congr rfl fun l _ => congrArg (fun d => Γ x k j l * d) (hAt l k i)
  change dΓ k k i j - dΓ j k i k + (∑ l, Γ x k k l * Γ x l j i) - (∑ l, Γ x k j l * Γ x l k i) = _
  rw [hP, hQ]
  abel

set_option maxHeartbeats 1400000 in
/-- The coordinate Ricci pairing is the trace of `w ↦ R(w,v)u`. -/
theorem coordinateRicciTraceMap_trace (g : V (I := I) → Matrix I I ℝ) (x u v : V (I := I))
    (hΓ : ∀ a b c, ContDiffAt ℝ 1 (fun y => coordinateChristoffel g y a b c) x)
    (hSymm : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a) :
    LinearMap.trace ℝ (V (I := I)) (coordinateRicciTraceMap g x u v hΓ) =
      u ⬝ᵥ (ricciFromConnection (coordinateChristoffel g x)
        (connectionCoordinateDerivative (coordinateChristoffel g) x) *ᵥ v) := by
  let T (u v : V (I := I)) := coordinateRicciTraceMap g x u v hΓ
  have hTAdd₁ (a b v : V (I := I)) : T (a + b) v = T a v + T b v := by
    apply LinearMap.ext
    intro w
    simp only [T, coordinateRicciTraceMap_apply, Matrix.mulVec_add, LinearMap.add_apply]
  have hTAdd₂ (u a b : V (I := I)) : T u (a + b) = T u a + T u b := by
    apply LinearMap.ext
    intro w
    simp only [T, coordinateRicciTraceMap_apply, coordinateCurvatureEndomorphism_add_right g x w a b hΓ,
      Matrix.add_mulVec, LinearMap.add_apply]
  have hTSmul₁ (a : ℝ) (b v : V (I := I)) : T (a • b) v = a • T b v := by
    apply LinearMap.ext
    intro w
    simp only [T, coordinateRicciTraceMap_apply, Matrix.mulVec_smul, LinearMap.smul_apply]
  have hTSmul₂ (a : ℝ) (u b : V (I := I)) : T u (a • b) = a • T u b := by
    apply LinearMap.ext
    intro w
    simp only [T, coordinateRicciTraceMap_apply, coordinateCurvatureEndomorphism_smul_right g x w b a hΓ,
      Matrix.smul_mulVec, LinearMap.smul_apply]
  let R : V (I := I) →ₗ[ℝ] V (I := I) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v => LinearMap.trace ℝ (V (I := I)) (T u v))
      (fun a b v => by rw [hTAdd₁, map_add]) (fun a b v => by rw [hTSmul₁, map_smul])
      (fun u a b => by rw [hTAdd₂, map_add]) (fun a u b => by rw [hTSmul₂, map_smul])
  let ric := ricciFromConnection (coordinateChristoffel g x) (connectionCoordinateDerivative (coordinateChristoffel g) x)
  let S : V (I := I) →ₗ[ℝ] V (I := I) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v => u ⬝ᵥ (ric *ᵥ v))
      (fun a b v => add_dotProduct a b _) (fun a b v => smul_dotProduct a b _)
      (fun u a b => by rw [Matrix.mulVec_add, dotProduct_add])
      (fun a u b => by rw [Matrix.mulVec_smul, dotProduct_smul])
  have hRS : R = S := by
    apply (Pi.basisFun ℝ I).ext
    intro i
    apply (Pi.basisFun ℝ I).ext
    intro j
    simp only [Pi.basisFun_apply, R, S, LinearMap.mk₂_apply, Matrix.mulVec_single_one, Matrix.col, single_one_dotProduct]
    exact coordinateRicciTraceMap_trace_basis g x hΓ hSymm i j
  exact congrArg (fun L : V (I := I) →ₗ[ℝ] V (I := I) →ₗ[ℝ] ℝ => L u v) hRS

end

end Uniruledness.AbelianCover
