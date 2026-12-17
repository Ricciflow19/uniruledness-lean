import Uniruledness.AbelianCover.ConformalRiemannianMetric
import Uniruledness.AbelianCover.UnitSpherePositiveScalarCurvature
import Uniruledness.AbelianCover.RiemannianProductCoordinateMetric
import Uniruledness.AbelianCover.TorpedoConformalScalarCurvature
import Uniruledness.AbelianCover.BlockPositiveDefinite
import Uniruledness.AbelianCover.CoordinateGeodesicStraightening
import Uniruledness.AbelianCover.CoordinateMetricConstantScaling
import Uniruledness.AbelianCover.CoordinateProductScalarCurvature
import Uniruledness.AbelianCover.LogarithmicPolarHomeomorph

/-! The torpedo times round metric on the native surgery handle. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Metric Set
open scoped BigOperators ContDiff InnerProductSpace Manifold Topology

noncomputable section

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private abbrev Sphere (V : Type*) [NormedAddCommGroup V] := sphere (0 : V) 1
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

omit [FiniteDimensional ℝ E] in
private theorem euclideanIdentity_mvfderiv_injective (p : E) :
    Function.Injective (mvfderiv 𝓘(ℝ, E) (id : E → E) p) := by
  rw [mvfderiv_eq_fderiv, fderiv_id]
  exact Function.injective_id

/-- The Euclidean metric on an inner product space as a native tangent metric. -/
def euclideanNativeRiemannianMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace (M := E) 𝓘(ℝ, E)) :=
  inducedInnerProductRiemannianMetric (id : E → E) contMDiff_id euclideanIdentity_mvfderiv_injective

private abbrev nativeTorpedoScale (c : ℝ) (x : E) : ℝ :=
  c * Real.exp (2 * torpedoConformalPotential (‖x‖ ^ 2))

omit [FiniteDimensional ℝ E] in
private theorem nativeTorpedoScale_contDiff (c : ℝ) :
    ContDiff ℝ ∞ (nativeTorpedoScale (E := E) c) :=
  contDiff_const.mul (Real.contDiff_exp.comp
    (contDiff_const.mul (torpedoConformalPotential_contDiff.comp (contDiff_norm_sq ℝ))))

/-- The scaled torpedo metric on the actual ambient space of the cap disk. -/
def nativeTorpedoRiemannianMetric (c : ℝ) (hc : 0 < c) :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace (M := E) 𝓘(ℝ, E)) :=
  conformalRiemannianMetric euclideanNativeRiemannianMetric (nativeTorpedoScale c)
    (nativeTorpedoScale_contDiff c).contMDiff (fun _ => mul_pos hc (Real.exp_pos _))

/-- In orthonormal coordinates the native metric is the previously
verified torpedo matrix. -/
theorem nativeTorpedoRiemannianMetric_coordinateMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (c : ℝ) (hc : 0 < c) (e : (I → ℝ) ≃L[ℝ] E)
    (he : ∀ x y, ⟪e x, e y⟫_ℝ = x ⬝ᵥ y) (p : E) (x : I → ℝ) :
    riemannianMetricCoordinateMatrix (nativeTorpedoRiemannianMetric c hc) p e x =
      c • torpedoConformalMetric x := by
  have hx : e x ∈ (chartAt E p).target := by simp [chartAt_self_eq]
  have hNorm : ‖e x‖ ^ 2 = quadraticRadialDenominator 0 x := by
    rw [← real_inner_self_eq_norm_sq, he]
    simp only [quadraticRadialDenominator, zero_add, pow_two, dotProduct]
  have hEucl : riemannianMetricCoordinateMatrix euclideanNativeRiemannianMetric p e x = 1 := by
    ext i j
    change riemannianMetricCoordinateMatrix
      (inducedInnerProductRiemannianMetric (id : E → E) contMDiff_id euclideanIdentity_mvfderiv_injective)
      p e x i j = _
    rw [inducedInnerProductRiemannianMetric_coordinateMatrix _ _ _ p e x hx]
    simp [chartAt_self_eq, he, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [nativeTorpedoRiemannianMetric, conformalRiemannianMetric_coordinateMatrix _ _ _ _ p e x hx, hEucl]
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply,
    id_eq, nativeTorpedoScale, hNorm, torpedoConformalMetric, expConformalCoordinateMetric,
    conformalCoordinateMetric, Function.comp_apply, smul_smul]

omit [FiniteDimensional ℝ E] in
private theorem logarithmicPolarHomeomorph_mvfderiv {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]
    (p₀ : Sphere E) (y : ℝ × Sphere E) (u : ℝ × Euc m) :
    mvfderiv ((𝓘(ℝ, ℝ)).prod (𝓡 m)) (logarithmicPolarHomeomorph p₀) y u =
      Real.exp y.1 • ((mvfderiv (𝓡 m) (Subtype.val : Sphere E → E) y.2) u.2 + u.1 • (y.2 : E)) := by
  let I := (𝓘(ℝ, ℝ)).prod (𝓡 m)
  let a : ℝ × Sphere E → ℝ := Real.exp ∘ Prod.fst
  let b : ℝ × Sphere E → E := Subtype.val ∘ Prod.snd
  let uT : TangentSpace I y := u
  have he : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Real.exp y.1 :=
    (Real.contDiff_exp (n := ∞)).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have ha : MDifferentiableAt I 𝓘(ℝ, ℝ) a y :=
    he.comp y mdifferentiableAt_fst
  have hinc : MDifferentiableAt (𝓡 m) 𝓘(ℝ, E) (Subtype.val : Sphere E → E) y.2 :=
    (contMDiff_coe_sphere (n := m) (m := ∞) y.2).mdifferentiableAt (by simp)
  have hb : MDifferentiableAt I 𝓘(ℝ, E) b y := hinc.comp y mdifferentiableAt_snd
  have ha' : mvfderiv I a y uT = Real.exp y.1 * u.1 := by
    rw [show a = Real.exp ∘ Prod.fst from rfl,
      mvfderiv_comp y he mdifferentiableAt_fst,
      mvfderiv_eq_fderiv, mfderiv_fst, (Real.hasDerivAt_exp y.1).hasFDerivAt.fderiv]
    change u.1 * Real.exp y.1 = _
    exact mul_comm _ _
  have hb' : mvfderiv I b y uT = (mvfderiv (𝓡 m) (Subtype.val : Sphere E → E) y.2) u.2 := by
    rw [show b = Subtype.val ∘ Prod.snd from rfl, mvfderiv_comp y hinc mdifferentiableAt_snd, mfderiv_snd]
    rfl
  change mvfderiv I (fun p => a p • b p) y uT = _
  rw [mvfderiv_fun_smul ha hb, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ha', hb', smul_add, smul_smul]
  rfl

/-- On the cylindrical end the normalized native torpedo metric pulls back
to the unit-speed line times the genuine round sphere metric. -/
theorem nativeTorpedoRiemannianMetric_exact_cylinder {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]
    (p₀ : Sphere E) :
    ∃ (a : ℝ) (ha : 0 < a), ∀ (y : ℝ × Sphere E), 0 < y.1 → ∀ u w : ℝ × Euc m,
      let F := logarithmicPolarHomeomorph p₀
      let D := mvfderiv ((𝓘(ℝ, ℝ)).prod (𝓡 m)) F y;
      (nativeTorpedoRiemannianMetric a ha).inner (F y) (D u) (D w) =
        u.1 * w.1 + unitSphereRoundRiemannianMetric.inner y.2 u.2 w.2 := by
  obtain ⟨C, hC, hEnd⟩ := torpedoConformalPotential_cylindricalEnd
  refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
  intro y hy u w
  let F := logarithmicPolarHomeomorph p₀
  let v := (y.2 : E)
  let D := mvfderiv (𝓡 m) (Subtype.val : Sphere E → E) y.2
  have hEucl (x s t : E) : euclideanNativeRiemannianMetric.inner x s t = ⟪s, t⟫_ℝ := by
    change ⟪mvfderiv 𝓘(ℝ, E) (id : E → E) x s, mvfderiv 𝓘(ℝ, E) (id : E → E) x t⟫_ℝ = _
    simp only [mvfderiv_eq_fderiv, fderiv_id]
    rfl
  have hv : ‖v‖ = 1 := norm_eq_of_mem_sphere y.2
  have hDot (x : Euc m) : ⟪v, D x⟫_ℝ = 0 := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    rw [← range_mvfderiv_subtypeVal (n := m) y.2]
    exact ⟨x, rfl⟩
  have hPair : ⟪D u.2 + u.1 • v, D w.2 + w.1 • v⟫_ℝ =
      u.1 * w.1 + ⟪D u.2, D w.2⟫_ℝ := by
    have hCross : ⟪D u.2, v⟫_ℝ = 0 := (real_inner_comm _ _).trans (hDot u.2)
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hDot, hCross, real_inner_self_eq_norm_sq, hv, one_pow, mul_zero, mul_one, zero_add, add_zero]
    ring
  have hNorm : ‖F y‖ = Real.exp y.1 := norm_logarithmicPolarHomeomorph p₀ y.1 y.2
  have hLarge : 1 < ‖F y‖ ^ 2 := by
    rw [hNorm]
    have h := Real.one_lt_exp_iff.mpr hy
    nlinarith [sq_nonneg (Real.exp y.1 - 1)]
  have hScale : nativeTorpedoScale C⁻¹ (F y) * (Real.exp y.1 * Real.exp y.1) = 1 := by
    have h := hEnd _ hLarge
    rw [pow_two, hNorm] at h
    change C⁻¹ * Real.exp (2 * torpedoConformalPotential (‖F y‖ ^ 2)) * _ = _
    rw [hNorm, pow_two, mul_assoc, h, inv_mul_cancel₀ hC.ne']
  change nativeTorpedoScale C⁻¹ (F y) *
    euclideanNativeRiemannianMetric.inner (F y) (mvfderiv ((𝓘(ℝ, ℝ)).prod (𝓡 m)) F y u)
      (mvfderiv ((𝓘(ℝ, ℝ)).prod (𝓡 m)) F y w) = u.1 * w.1 + ⟪D u.2, D w.2⟫_ℝ
  rw [hEucl, logarithmicPolarHomeomorph_mvfderiv, logarithmicPolarHomeomorph_mvfderiv,
    real_inner_smul_left, real_inner_smul_right]
  change _ * (Real.exp y.1 * (Real.exp y.1 * ⟪D u.2 + u.1 • v, D w.2 + w.1 • v⟫_ℝ)) = _
  rw [hPair, ← mul_assoc (Real.exp y.1), ← mul_assoc, hScale, one_mul]

variable {n : ℕ} [Fact (Module.finrank ℝ V = n + 1)]

/-- The round metric multiplied by a positive constant. -/
def scaledNativeRoundSphereMetric (c : ℝ) (hc : 0 < c) :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (Euc n) (TangentSpace (M := Sphere V) (𝓡 n)) :=
  conformalRiemannianMetric unitSphereRoundRiemannianMetric (fun _ => c) contMDiff_const (fun _ => hc)

private theorem scaledNativeRoundSphereMetric_coordinateMatrix (c : ℝ) (hc : 0 < c)
    (p : Sphere V) (x : Fin n → ℝ) :
    riemannianMetricCoordinateMatrix (scaledNativeRoundSphereMetric c hc) p
        (unitSphereRoundCoordinateBasis n) x =
      c • conformalCoordinateMetric roundStereographicScale x := by
  have hx : unitSphereRoundCoordinateBasis n x ∈ (chartAt (Euc n) p).target := by
    change _ ∈ (stereographic' n (-p)).target
    simp
  rw [scaledNativeRoundSphereMetric, conformalRiemannianMetric_coordinateMatrix _ _ _ _ p _ x hx,
    unitSphereRoundRiemannianMetric_coordinateMatrix]

/-- The actual product metric on the handle, with independent positive
scales on the disk and normal sphere. -/
def nativeSurgeryHandleRiemannianMetric (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ContMDiffRiemannianMetric ((𝓘(ℝ, E)).prod (𝓡 n)) ∞ (E × Euc n)
      (TangentSpace (M := E × Sphere V) ((𝓘(ℝ, E)).prod (𝓡 n))) :=
  productRiemannianMetric (nativeTorpedoRiemannianMetric a ha) (scaledNativeRoundSphereMetric c hc)

/-- In the intrinsic product charts the native handle matrix has the
two blocks used in the positive scalar curvature estimate. -/
theorem nativeSurgeryHandleRiemannianMetric_coordinateMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (e : (I → ℝ) ≃L[ℝ] E)
    (he : ∀ x y, ⟪e x, e y⟫_ℝ = x ⬝ᵥ y) (p : E × Sphere V) (z : I ⊕ Fin n → ℝ) :
    riemannianProductMetricCoordinateMatrix (nativeTorpedoRiemannianMetric a ha)
        (scaledNativeRoundSphereMetric c hc) p e (unitSphereRoundCoordinateBasis n) z =
      productCoordinateMetric (fun x => a • torpedoConformalMetric x)
        (fun y => c • conformalCoordinateMetric roundStereographicScale y) z := by
  have hx : e (firstCoordinateProjection z) ∈ (chartAt E p.1).target := by simp [chartAt_self_eq]
  have hy : unitSphereRoundCoordinateBasis n (secondCoordinateProjection z) ∈ (chartAt (Euc n) p.2).target := by
    change _ ∈ (stereographic' n (-p.2)).target
    simp
  rw [riemannianProductMetricCoordinateMatrix_eq _ _ _ _ _ _ hx hy,
    funext (nativeTorpedoRiemannianMetric_coordinateMatrix a ha e he p.1),
    funext (scaledNativeRoundSphereMetric_coordinateMatrix c hc p.2)]

/-- On every bounded cap disk, a sufficiently small round normal sphere
gives a PSC handle in every native product chart, including at the disk center. -/
theorem nativeSurgeryHandle_exists_positiveScalarCurvature {I : Type*} [Fintype I] [DecidableEq I]
    (a : ℝ) (ha : 0 < a) (e : (I → ℝ) ≃L[ℝ] E)
    (he : ∀ x y, ⟪e x, e y⟫_ℝ = x ⬝ᵥ y) (hn : 1 < n) {R : ℝ} (hR : 0 ≤ R) :
    ∃ c₀ > 0, ∀ (c : ℝ) (hc : 0 < c), c ≤ c₀ →
      ∀ (p : E × Sphere V) (z : I ⊕ Fin n → ℝ), ‖e (firstCoordinateProjection z)‖ ≤ R →
        positiveSmoothCoordinateMetricAt
          (riemannianProductMetricCoordinateMatrix (nativeTorpedoRiemannianMetric a ha)
            (scaledNativeRoundSphereMetric c hc) p e (unitSphereRoundCoordinateBasis n)) z := by
  let A (x : I → ℝ) := a • torpedoConformalMetric x
  let B : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := conformalCoordinateMetric roundStereographicScale
  let SA x := coordinateScalarCurvature A (coordinateChristoffel A) x
  let σ : ℝ := (n : ℝ) * ((n : ℝ) - 1)
  have hA (x : I → ℝ) : (A x).PosDef := (torpedoConformalMetric_posDef x).smul ha
  have hAsm (x : I → ℝ) (i j : I) : ContDiffAt ℝ ∞ (fun y => A y i j) x :=
    contDiffAt_const.mul (torpedoConformalMetric_contDiff i j).contDiffAt
  have hB (x : Fin n → ℝ) : (B x).PosDef := Matrix.PosDef.one.smul (roundStereographicScale_pos x)
  have hBsm (x : Fin n → ℝ) (i j : Fin n) : ContDiffAt ℝ ∞ (fun y => B y i j) x :=
    roundStereographicMetric_smoothAt x i j
  have hσ : 0 < σ := by
    have h := roundStereographicScalarCurvature_pos (0 : Fin n → ℝ) (by simpa only [Fintype.card_fin] using hn)
    rw [roundStereographicScalarCurvature, Fintype.card_fin] at h
    exact h
  have hSA : Continuous SA := continuous_iff_continuousAt.mpr fun x =>
    coordinateScalarCurvature_continuousAt_of_contDiffAt A x
      (fun i j => (hAsm x i j).of_le (by simp)) ((Matrix.isUnit_iff_isUnit_det _).mp (hA x).isUnit)
  let K := e.symm '' closedBall (0 : E) R
  have hK : IsCompact K := (isCompact_closedBall _ _).image e.symm.continuous
  have hKn : K.Nonempty := ⟨e.symm 0, mem_image_of_mem e.symm (mem_closedBall_self hR)⟩
  obtain ⟨x₀, _, hMin⟩ := hK.exists_isMinOn hKn hSA.continuousOn
  let D := |SA x₀| + 1
  have hD : 0 < D := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  refine ⟨σ / D, div_pos hσ hD, ?_⟩
  intro c hc hSmall p z hz
  let C (y : Fin n → ℝ) := c • B y
  have hC (y : Fin n → ℝ) : (C y).PosDef := (hB y).smul hc
  have hCsm (y : Fin n → ℝ) (i j : Fin n) : ContDiffAt ℝ ∞ (fun x => C x i j) y :=
    contDiffAt_const.mul (hBsm y i j)
  have hScC (y : Fin n → ℝ) : coordinateScalarCurvature C (coordinateChristoffel C) y = c⁻¹ * σ := by
    rw [coordinateScalarCurvature_const_smul c B y hc.ne' (Eventually.of_forall fun w =>
      ⟨(Matrix.isUnit_iff_isUnit_det _).mp (hB w).isUnit, fun i j => (hBsm w i j).differentiableAt (by simp)⟩)]
    rw [show coordinateScalarCurvature B (coordinateChristoffel B) y = σ by
      simpa only [B, σ, Fintype.card_fin] using roundStereographicScalarCurvature y]
  rw [show riemannianProductMetricCoordinateMatrix (nativeTorpedoRiemannianMetric a ha)
        (scaledNativeRoundSphereMetric c hc) p e (unitSphereRoundCoordinateBasis n) =
      productCoordinateMetric A C from
    funext (nativeSurgeryHandleRiemannianMetric_coordinateMatrix a c ha hc e he p)]
  have hAK : firstCoordinateProjection z ∈ K :=
    ⟨e (firstCoordinateProjection z), by simpa only [mem_closedBall, dist_zero_right] using hz, e.symm_apply_apply _⟩
  have hBound : D ≤ c⁻¹ * σ := by
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using (le_div_iff₀ hD).mp hSmall)
  refine ⟨productCoordinateMetric_posDef A C z (hA _) (hC _),
    productCoordinateMetric_contDiffAt A C z ∞ (hAsm _) (hCsm _), ?_⟩
  rw [coordinateScalarCurvature_product_of_contDiffAt A C z (fun i j => (hAsm _ i j).of_le (by simp))
    (fun i j => (hCsm _ i j).of_le (by simp)) ((Matrix.isUnit_iff_isUnit_det _).mp (hA _).isUnit)
    ((Matrix.isUnit_iff_isUnit_det _).mp (hC _).isUnit), hScC]
  change 0 < SA (firstCoordinateProjection z) + c⁻¹ * σ
  have hFloor : -|SA x₀| ≤ SA (firstCoordinateProjection z) :=
    (neg_abs_le (SA x₀)).trans (hMin hAK)
  have hPositive : 0 < SA (firstCoordinateProjection z) + D := by dsimp only [D]; linarith
  exact hPositive.trans_le (add_le_add le_rfl hBound)

/-- A native surgery cap can be chosen PSC on any fixed bounded disk
and exactly cylindrical past the unit disk in logarithmic radius. -/
theorem nativeSurgeryHandle_exists_psc_exact_cylinder {I : Type*} [Fintype I] [DecidableEq I]
    {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)] (p₀ : Sphere E)
    (e : (I → ℝ) ≃L[ℝ] E) (he : ∀ x y, ⟪e x, e y⟫_ℝ = x ⬝ᵥ y) (hn : 1 < n)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ (a c₀ : ℝ) (ha : 0 < a), 0 < c₀ ∧
      ∀ (c : ℝ) (hc : 0 < c), c ≤ c₀ →
        (∀ (p : E × Sphere V) (z : I ⊕ Fin n → ℝ), ‖e (firstCoordinateProjection z)‖ ≤ R →
          positiveSmoothCoordinateMetricAt
            (riemannianProductMetricCoordinateMatrix (nativeTorpedoRiemannianMetric a ha)
              (scaledNativeRoundSphereMetric c hc) p e (unitSphereRoundCoordinateBasis n)) z) ∧
        ∀ (y : (ℝ × Sphere E) × Sphere V), 0 < y.1.1 → ∀ u w : (ℝ × Euc m) × Euc n,
          let F : ((ℝ × Sphere E) × Sphere V) → E × Sphere V :=
            Prod.map (logarithmicPolarHomeomorph p₀) id
          let D := mfderiv (((𝓘(ℝ, ℝ)).prod (𝓡 m)).prod (𝓡 n)) ((𝓘(ℝ, E)).prod (𝓡 n)) F y;
          (nativeSurgeryHandleRiemannianMetric a c ha hc).inner (F y) (D u) (D w) =
            u.1.1 * w.1.1 + unitSphereRoundRiemannianMetric.inner y.1.2 u.1.2 w.1.2 +
              c * unitSphereRoundRiemannianMetric.inner y.2 u.2 w.2 := by
  obtain ⟨a, ha, hEnd⟩ := nativeTorpedoRiemannianMetric_exact_cylinder (m := m) p₀
  obtain ⟨c₀, hc₀, hPSC⟩ := nativeSurgeryHandle_exists_positiveScalarCurvature (V := V) (n := n) a ha e he hn hR
  refine ⟨a, c₀, ha, hc₀, fun c hc hcLe => ⟨hPSC c hc hcLe, ?_⟩⟩
  intro y hy u w
  let I₁ := (𝓘(ℝ, ℝ)).prod (𝓡 m)
  let F₁ := logarithmicPolarHomeomorph p₀
  let F : ((ℝ × Sphere E) × Sphere V) → E × Sphere V := Prod.map F₁ id
  let D := mfderiv (I₁.prod (𝓡 n)) ((𝓘(ℝ, E)).prod (𝓡 n)) F y
  have hF₁ : MDifferentiableAt I₁ 𝓘(ℝ, E) F₁ y.1 :=
    ((logarithmicPolarHomeomorph_contMDiff (n := m) p₀) y.1).mdifferentiableAt (by simp)
  have hId : MDifferentiableAt (𝓡 n) (𝓡 n) (id : Sphere V → Sphere V) y.2 := mdifferentiableAt_id
  have hD : D = (mfderiv I₁ 𝓘(ℝ, E) F₁ y.1).prodMap
      (ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) y.2)) := by
    dsimp only [D, F]
    rw [mfderiv_prodMap hF₁ hId, mfderiv_id]
  let T (v : (ℝ × Euc m) × Euc n) : E × Euc n := D v
  change (productRiemannianMetric (nativeTorpedoRiemannianMetric a ha) (scaledNativeRoundSphereMetric c hc)).inner
      (F y) (T u) (T w) = _
  rw [productRiemannianMetric_inner_apply]
  have hT (v : (ℝ × Euc m) × Euc n) : T v = (mvfderiv I₁ F₁ y.1 v.1, v.2) := by
    let vT : TangentSpace (I₁.prod (𝓡 n)) y := v
    change D vT = _
    rw [hD]
    rfl
  rw [hT u, hT w]
  change (nativeTorpedoRiemannianMetric a ha).inner (F₁ y.1)
      (mvfderiv I₁ F₁ y.1 u.1) (mvfderiv I₁ F₁ y.1 w.1) +
        c * unitSphereRoundRiemannianMetric.inner y.2 u.2 w.2 = _
  rw [hEnd y.1 hy u.1 w.1]

end

end Uniruledness.AbelianCover
