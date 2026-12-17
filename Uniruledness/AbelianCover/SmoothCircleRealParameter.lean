import Uniruledness.AbelianCover.SmoothSphereNormalization
import Uniruledness.AbelianCover.CompactLocalDiffeomorphNeighborhood
import Uniruledness.AbelianCover.ManifoldLocalInverse
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Smooth maps on the circle can be checked in a real
periodic parameter. -/

namespace Uniruledness.AbelianCover

open Function Filter Metric Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

local instance smoothCircleRealParameterDim : Fact (finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

private abbrev R := 𝓘(ℝ, ℝ)
private abbrev C := 𝓘(ℝ, ℂ)

set_option maxHeartbeats 3100000 in
/-- The real exponential parameter is a smooth immersion
into the unit complex circle. -/
theorem circle_exp_smooth_and_immersive : ContMDiff R (𝓡 1) ∞ Circle.exp ∧
    ∀ t : ℝ, Injective (mfderiv R (𝓡 1) Circle.exp t) := by
  let g (t : ℝ) := Complex.exp ((t : ℂ) * Complex.I)
  have hG : ContDiff ℝ ∞ g :=
    Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hEq (t : ℝ) : (Circle.exp t).val = g t := Circle.coe_exp t
  have hS : ContMDiff R (𝓡 1) ∞ Circle.exp := by
    have hSph (t : ℝ) : g t ∈ sphere (0 : ℂ) 1 := hEq t ▸ (Circle.exp t).property
    have hC := hG.contMDiff.codRestrict_sphere (n := 1) hSph
    have he : Set.codRestrict g (sphere (0 : ℂ) 1) hSph = Circle.exp := by
      funext t
      exact Subtype.ext (hEq t).symm
    exact he ▸ hC
  refine ⟨hS, fun t => ?_⟩
  have hD₀ : HasDerivAt (fun x : ℂ => x * Complex.I) Complex.I (t : ℂ) := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id (t : ℂ)).mul_const Complex.I
  have hD₁ := (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp (t : ℂ) hD₀
  have hD : HasDerivAt g (g t * Complex.I) t := hD₁.comp_ofReal
  have hNZ : g t * Complex.I ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero
  have hImm : Injective (mfderiv R C g t) := by
    rw [mfderiv_eq_fderiv, hD.hasFDerivAt.fderiv]
    change Injective ((1 : ℝ →L[ℝ] ℝ).smulRight (g t * Complex.I))
    intro x y he
    change x • (g t * Complex.I) = y • (g t * Complex.I) at he
    exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, he, sub_self])).resolve_right hNZ)
  let val : Circle → ℂ := fun z => z.val
  have hCo : ContMDiff (𝓡 1) C ∞ val := contMDiff_coe_sphere (n := 1) (E := ℂ)
  have hNative : g = val ∘ Circle.exp := funext fun _ => (hEq _).symm
  have hChain := mfderiv_comp (f := (Circle.exp : ℝ → Circle)) (g := val) t
    ((hCo (Circle.exp t)).mdifferentiableAt (by simp)) ((hS t).mdifferentiableAt (by simp))
  rw [hNative, hChain] at hImm
  intro a b he
  apply hImm
  change mfderiv (𝓡 1) C val (Circle.exp t) (mfderiv R (𝓡 1) Circle.exp t a) =
    mfderiv (𝓡 1) C val (Circle.exp t) (mfderiv R (𝓡 1) Circle.exp t b)
  rw [he]

set_option maxHeartbeats 3500000 in
/-- The period-one parametrization is locally smoothly
invertible everywhere on the unit complex circle. -/
theorem isLocalDiffeomorphAt_circle_period_one (t : ℝ) :
    IsLocalDiffeomorphAt R (𝓡 1) ∞ (fun x : ℝ => Circle.exp (2 * Real.pi * x)) t := by
  let e (x : ℝ) := Circle.exp (2 * Real.pi * x)
  let α (x : ℝ) := (2 * Real.pi) * x
  have hα : ContMDiff R R ∞ α := (contDiff_const.mul contDiff_id).contMDiff
  have hS : ContMDiff R (𝓡 1) ∞ e := circle_exp_smooth_and_immersive.1.comp hα
  have hαI : Injective (mfderiv R R α t) := by
    have hD : HasDerivAt α (2 * Real.pi) t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (2 * Real.pi)
    rw [mfderiv_eq_fderiv, hD.hasFDerivAt.fderiv]
    change Injective ((1 : ℝ →L[ℝ] ℝ).smulRight (2 * Real.pi))
    intro x y he
    change x * (2 * Real.pi) = y * (2 * Real.pi) at he
    exact mul_right_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero) he
  have hE : Injective (mfderiv R (𝓡 1) e t) := by
    have he : e = Circle.exp ∘ α := rfl
    rw [he, mfderiv_comp t ((circle_exp_smooth_and_immersive.1 _).mdifferentiableAt (by simp))
      ((hα t).mdifferentiableAt (by simp))]
    exact (circle_exp_smooth_and_immersive.2 _).comp hαI
  let D := mfderiv R (𝓡 1) e t
  have hRank : finrank ℝ ℝ = finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [finrank_self, finrank_euclideanSpace_fin]
  have hSurj : Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hRank (f := D.toLinearMap)).mp hE
  let L := (LinearEquiv.ofBijective D.toLinearMap ⟨hE, hSurj⟩).toContinuousLinearEquiv
  exact isLocalDiffeomorphAt_of_smooth_invertible e t isOpen_univ (mem_univ _)
    hS.contMDiffOn ⟨L, rfl⟩

variable {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]

omit [IsManifold 𝓘(ℝ, F) ∞ Y] in
/-- Constancy under the periodic parametrization lets
one check the smoothness of a circle map on its real lift. -/
theorem contMDiff_circle_of_smooth_real_lift
    (g : Circle → Y) (lift : ℝ → Y) (hLift : ContMDiff R 𝓘(ℝ, F) ∞ lift)
    (hEq : ∀ t, g (Circle.exp (2 * Real.pi * t)) = lift t) :
    ContMDiff (𝓡 1) 𝓘(ℝ, F) ∞ g := by
  intro y
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let E := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let a := E.symm y
  let t : ℝ := (AddCircle.equivIco (1 : ℝ) 0 a).val
  let e (x : ℝ) := Circle.exp (2 * Real.pi * x)
  have ht : e t = y := by
    have ha : (t : AddCircle (1 : ℝ)) = a := (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply a
    have he : E (t : AddCircle (1 : ℝ)) = e t := by
      rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
    exact he.symm.trans ((congrArg E ha).trans (E.apply_symm_apply y))
  have hLoc : IsLocalDiffeomorphOn R (𝓡 1) ∞ e ({t} : Set ℝ) := by
    rintro ⟨u, hu⟩
    change u = t at hu
    subst u
    exact isLocalDiffeomorphAt_circle_period_one t
  have hInj : InjOn e ({t} : Set ℝ) := fun _ hx _ hy _ => hx.trans hy.symm
  obtain ⟨T, hSrc, _, _, hT, _, hTi⟩ := exists_openPartialHomeomorph_near_compact
    R (𝓡 1) e (isCompact_singleton (x := t)) isOpen_univ (subset_univ _) hInj hLoc
  have hTY : y ∈ T.target := by
    rw [← ht, ← congrFun hT t]
    exact T.map_source (hSrc (mem_singleton t))
  have hComp := (hLift (T.symm y)).comp y (hTi.contMDiffAt (T.open_target.mem_nhds hTY))
  apply hComp.congr_of_eventuallyEq
  filter_upwards [T.open_target.eventually_mem hTY] with x hx
  have he : e (T.symm x) = x := (congrFun hT (T.symm x)).symm.trans (T.right_inv hx)
  exact (congrArg g he.symm).trans (hEq (T.symm x))

omit [IsManifold 𝓘(ℝ, F) ∞ Y] in
/-- The immersion of a smooth real lift descends to the
circle because the exponential parameter is locally invertible. -/
theorem injective_mfderiv_circle_of_immersive_real_lift
    (g : Circle → Y) (lift : ℝ → Y) (hLift : ContMDiff R 𝓘(ℝ, F) ∞ lift)
    (hImm : ∀ t, Injective (mfderiv R 𝓘(ℝ, F) lift t))
    (hEq : ∀ t, g (Circle.exp (2 * Real.pi * t)) = lift t) (y : Circle) :
    Injective (mfderiv (𝓡 1) 𝓘(ℝ, F) g y) := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let E := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let a := E.symm y
  let t : ℝ := (AddCircle.equivIco (1 : ℝ) 0 a).val
  let e (x : ℝ) := Circle.exp (2 * Real.pi * x)
  have ht : e t = y := by
    have ha : (t : AddCircle (1 : ℝ)) = a := (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply a
    have he : E (t : AddCircle (1 : ℝ)) = e t := by
      rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
    exact he.symm.trans ((congrArg E ha).trans (E.apply_symm_apply y))
  have hG := contMDiff_circle_of_smooth_real_lift g lift hLift hEq
  have hLoc := isLocalDiffeomorphAt_circle_period_one t
  obtain ⟨L, hL⟩ := hLoc.isInvertible_mfderiv (by simp)
  have heq : g ∘ e = lift := funext hEq
  have hChain := mfderiv_comp (f := e) (g := g) t
    ((hG (e t)).mdifferentiableAt (by simp)) (hLoc.contMDiffAt.mdifferentiableAt (by simp))
  have hInj : Injective ((mfderiv (𝓡 1) 𝓘(ℝ, F) g (e t)).comp (mfderiv R (𝓡 1) e t)) := by
    rw [← hChain, heq]
    exact hImm t
  change L.toContinuousLinearMap = mfderiv R (𝓡 1) e t at hL
  rw [← hL] at hInj
  rw [← ht]
  intro u v h
  obtain ⟨x, rfl⟩ := L.surjective u
  obtain ⟨z, rfl⟩ := L.surjective v
  exact congrArg L (hInj h)


end

end Uniruledness.AbelianCover
