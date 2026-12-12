import Uniruledness.AbelianCover.KahlerDeterminantScalarWedge

/-!
# Recovering Hermitian frame changes from the associated two-form
-/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped BigOperators Matrix Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "V" => I → ℂ
local notation "Mat" => Matrix I I ℂ
local notation "TwoForm" => V [⋀^Fin 2]→L[ℝ] ℝ

private theorem matrixPair_single (H : Mat) (i j : I) (a b : ℂ) :
    (star (Pi.single i a) ⬝ᵥ (H *ᵥ Pi.single j b)) = star a * H i j * b := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply, apply_ite, ite_mul, mul_assoc]

/-- The Hermitian matrices in two complex frames are related by
congruence if their associated real alternating forms agree by pullback. -/
theorem hermitianCoordinateMatrix_eq_of_twoForm_pullback (H G P : Mat) (η ζ : TwoForm)
    (hη : ∀ i j : I, ∀ a b : ℂ, η ![Pi.single i a, Pi.single j b] = (star a * H i j * b).im)
    (hζ : ∀ i j : I, ∀ a b : ℂ, ζ ![Pi.single i a, Pi.single j b] = (star a * G i j * b).im)
    (hPull : ∀ u v : V, η ![u, v] = ζ ![P *ᵥ u, P *ᵥ v]) :
    H = Pᴴ * G * P := by
  have hPair (u v : V) :
      (star u ⬝ᵥ (H *ᵥ v)).im = (star u ⬝ᵥ ((Pᴴ * G * P) *ᵥ v)).im := by
    calc
      _ = η ![u, v] := (hermitianCoordinateTwoForm_apply H η hη u v).symm
      _ = ζ ![P *ᵥ u, P *ᵥ v] := hPull u v
      _ = (star (P *ᵥ u) ⬝ᵥ (G *ᵥ (P *ᵥ v))).im := hermitianCoordinateTwoForm_apply G ζ hζ _ _
      _ = _ := by rw [star_mulVec, ← dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  ext i j : 1
  apply Complex.ext
  · have h := hPair (Pi.single i 1) (Pi.single j Complex.I)
    simpa only [matrixPair_single, star_one, one_mul, Complex.mul_I_im] using h
  · have h := hPair (Pi.single i 1) (Pi.single j 1)
    simpa only [matrixPair_single, star_one, one_mul, mul_one] using h

/-- The complex matrix of the derivative of a change of charts. -/
def complexChartTransitionMatrix (T : V → V) (x : V) : Mat :=
  LinearMap.toMatrix' (fderiv ℂ T x).toLinearMap

/-- The entries of a holomorphic transition derivative are holomorphic. -/
theorem complexChartTransitionMatrix_entry_analyticAt {T : V → V} {x : V}
    (hT : AnalyticAt ℂ T x) (i j : I) :
    AnalyticAt ℂ (fun y => complexChartTransitionMatrix T y i j) x := by
  let L := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℂ V (Pi.single j 1 : V))
  simp only [complexChartTransitionMatrix, LinearMap.toMatrix'_apply]
  change AnalyticAt ℂ (L ∘ fderiv ℂ T) x
  exact (L.analyticAt (fderiv ℂ T x)).comp hT.fderiv

/-- The determinant of a holomorphic transition derivative is holomorphic. -/
theorem complexChartTransitionMatrix_det_analyticAt {T : V → V} {x : V}
    (hT : AnalyticAt ℂ T x) : AnalyticAt ℂ (fun y => (complexChartTransitionMatrix T y).det) x := by
  simp_rw [Matrix.det_apply']
  refine Finset.analyticAt_fun_sum Finset.univ fun σ _ => ?_
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ
    (fun i _ => complexChartTransitionMatrix_entry_analyticAt hT (σ i) i))

/-- The transition matrix acts by the complex differential on vectors. -/
theorem complexChartTransitionMatrix_mulVec (T : V → V) (x v : V) :
    complexChartTransitionMatrix T x *ᵥ v = fderiv ℂ T x v := by
  change (Matrix.toLin' (LinearMap.toMatrix' (fderiv ℂ T x).toLinearMap)) v = _
  rw [Matrix.toLin'_toMatrix']
  rfl

/-- The derivatives of mutually inverse holomorphic chart transitions
have invertible matrices wherever both derivatives are defined. -/
theorem complexChartTransitionMatrix_det_ne_zero (T : OpenPartialHomeomorph V V) (x : V)
    (hx : x ∈ T.source) (hT : DifferentiableAt ℂ T x)
    (hInv : DifferentiableAt ℂ T.symm (T x)) : (complexChartTransitionMatrix T x).det ≠ 0 := by
  have hEq : (T.symm ∘ T) =ᶠ[𝓝 x] id :=
    (T.open_source.eventually_mem hx).mono (fun y hy => T.left_inv hy)
  have hComp : (fderiv ℂ T.symm (T x)).comp (fderiv ℂ T x) = ContinuousLinearMap.id ℂ V := by
    rw [← (hInv.hasFDerivAt.comp x hT.hasFDerivAt).fderiv, hEq.fderiv_eq, fderiv_id]
  have hMat : complexChartTransitionMatrix T.symm (T x) * complexChartTransitionMatrix T x = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    change (Matrix.toLin' (LinearMap.toMatrix' (fderiv ℂ T.symm (T x)).toLinearMap)).comp
      (Matrix.toLin' (LinearMap.toMatrix' (fderiv ℂ T x).toLinearMap)) = _
    rw [Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
    exact congrArg ContinuousLinearMap.toLinearMap hComp
  exact (Matrix.isUnit_det_of_left_inverse hMat).ne_zero

/-- Holomorphic chart transitions recover the Hermitian frame law from
compatibility of the associated alternating two-forms. -/
theorem hermitianChartTransition_congruence {X : Type*} [TopologicalSpace X]
    (c d : OpenPartialHomeomorph X V) (H G : V → Mat) (η ζ : V → TwoForm)
    (x : X) (hc : x ∈ c.source) (hd : x ∈ d.source)
    (hCD : DifferentiableAt ℂ (c.symm.trans d) (c x))
    (hDC : DifferentiableAt ℂ (d.symm.trans c) (d x))
    (hη : ∀ i j : I, ∀ a b : ℂ,
      η (c x) ![Pi.single i a, Pi.single j b] = (star a * H (c x) i j * b).im)
    (hζ : ∀ i j : I, ∀ a b : ℂ,
      ζ (d x) ![Pi.single i a, Pi.single j b] = (star a * G (d x) i j * b).im)
    (hPull : η (c x) = (ζ (d x)).compContinuousLinearMap
      ((fderiv ℂ (c.symm.trans d) (c x)).restrictScalars ℝ)) :
    let P := complexChartTransitionMatrix (c.symm.trans d) (c x)
    P.det ≠ 0 ∧ H (c x) = Pᴴ * G (d x) * P := by
  let T := c.symm.trans d
  let P := complexChartTransitionMatrix T (c x)
  have hSource : c x ∈ T.source := by
    change c x ∈ c.target ∧ c.symm (c x) ∈ d.source
    exact ⟨c.map_source hc, (c.left_inv hc).symm ▸ hd⟩
  have hEval : T (c x) = d x := by
    change d (c.symm (c x)) = d x
    rw [c.left_inv hc]
  have hInv : DifferentiableAt ℂ T.symm (T (c x)) := by
    rw [hEval]
    exact hDC
  refine ⟨complexChartTransitionMatrix_det_ne_zero T (c x) hSource hCD hInv, ?_⟩
  apply hermitianCoordinateMatrix_eq_of_twoForm_pullback (H (c x)) (G (d x)) P (η (c x)) (ζ (d x)) hη hζ
  intro u v
  have h := congrArg (fun ω : TwoForm => ω ![u, v]) hPull
  rw [show P *ᵥ u = _ from complexChartTransitionMatrix_mulVec T (c x) u,
    show P *ᵥ v = _ from complexChartTransitionMatrix_mulVec T (c x) v]
  have hVec : (fun j : Fin 2 => fderiv ℂ T (c x) (![u, v] j)) =
      ![fderiv ℂ T (c x) u, fderiv ℂ T (c x) v] := by
    funext j
    fin_cases j <;> rfl
  change η (c x) ![u, v] = ζ (d x) (fun j : Fin 2 => fderiv ℂ T (c x) (![u, v] j)) at h
  rwa [hVec] at h

end

end Uniruledness.AbelianCover
