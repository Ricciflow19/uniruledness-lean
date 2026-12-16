import Uniruledness.AbelianCover.SmoothCircleIsotopyFromAnnulus
import Uniruledness.AbelianCover.DisjointFramedCircleTubes

/-! Two disjoint homotopic framed circles in dimension at least five
are connected by a smooth isotopy of their cores. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

local instance smoothHomotopicFramedCoresDim : Fact (finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

private abbrev Euc (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev J (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)

variable {D M Y : Type} {r : ℕ}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace Y] [ChartedSpace D Y] [IsManifold (J D) ∞ Y] [SecondCountableTopology Y]
  [TopologicalSpace M] [ChartedSpace (Euc (r + 1)) M] [IsManifold (J (Euc (r + 1))) ∞ M]
  [T2Space M] [CompactSpace M]

private abbrev Framed := FramedInteriorCircleTube (J (Euc (r + 1))) M r

/-- A radial collar that exactly returns to the framed core at
the ends of one half-period. -/
private def radialCollar (A : Framed (M := M) (r := r)) (n : Euc r) (s : ℝ) (z : ℝ × Circle) :=
  A.tube (z.2, (A.radius / 2 * Real.sin (Real.pi * (z.1 - s))) • n)

omit [IsManifold (J (Euc (r + 1))) ∞ M] [T2Space M] [CompactSpace M] in
private theorem radialCollar_mem_source (A : Framed (M := M) (r := r))
    (n : Euc r) (hn : ‖n‖ = 1) (s : ℝ) (z : ℝ × Circle) :
    (z.2, (A.radius / 2 * Real.sin (Real.pi * (z.1 - s))) • n) ∈ A.tube.source := by
  rw [A.tube_source]
  refine ⟨mem_univ _, ?_⟩
  rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, hn, mul_one, abs_mul,
    abs_of_pos (half_pos A.radius_pos)]
  exact (mul_le_of_le_one_right (half_pos A.radius_pos).le (Real.abs_sin_le_one _)).trans_lt
    (half_lt_self A.radius_pos)

omit [IsManifold (J (Euc (r + 1))) ∞ M] [T2Space M] [CompactSpace M] in
private theorem radialCollar_smooth (A : Framed (M := M) (r := r))
    (n : Euc r) (hn : ‖n‖ = 1) (s : ℝ) :
    ContMDiff ((J ℝ).prod (𝓡 1)) (J (Euc (r + 1))) ∞ (radialCollar A n s) := by
  have h : ContDiff ℝ ∞ (fun t => A.radius / 2 * Real.sin (Real.pi * (t - s))) :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  exact A.smooth.comp_contMDiff
    (contMDiff_snd.prodMk ((h.contMDiff.comp contMDiff_fst).smul contMDiff_const))
    (radialCollar_mem_source A n hn s)

omit [IsManifold (J (Euc (r + 1))) ∞ M] [T2Space M] [CompactSpace M] in
private theorem radialCollar_core_of_sin_zero (A : Framed (M := M) (r := r))
    (n : Euc r) (s t : ℝ) (z : Circle) (h : Real.sin (Real.pi * (t - s)) = 0) :
    radialCollar A n s (t, z) = A.core z := by
  unfold radialCollar
  rw [h, mul_zero, zero_smul, A.tube_core]

omit [T2Space M] [CompactSpace M] [IsManifold (J (Euc (r + 1))) ∞ M] in
private theorem radialCollar_immersive (A : Framed (M := M) (r := r))
    (n : Euc r) (hn : ‖n‖ = 1) (s t : ℝ) (z : Circle) (h : Real.cos (Real.pi * (t - s)) ≠ 0) :
    Injective (mfderiv ((J ℝ).prod (𝓡 1)) (J (Euc (r + 1))) (radialCollar A n s) (t, z)) := by
  let β (x : ℝ) := (A.radius / 2 * Real.sin (Real.pi * (x - s))) • n
  let B (q : ℝ × Circle) := (q.2, β q.1)
  have hB : ContMDiff ((J ℝ).prod (𝓡 1)) ((𝓡 1).prod (J (Euc r))) ∞ B := by
    have hβ : ContDiff ℝ ∞ β :=
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))).smul
        contDiff_const
    exact contMDiff_snd.prodMk (hβ.contMDiff.comp contMDiff_fst)
  let A' : PartialDiffeomorph ((𝓡 1).prod (J (Euc r))) (J (Euc (r + 1))) (Circle × Euc r) M ∞ :=
    { toPartialEquiv := A.tube.toPartialEquiv, open_source := A.tube.open_source,
      open_target := A.tube.open_target, contMDiffOn_toFun := A.smooth, contMDiffOn_invFun := A.inv_smooth }
  have hA' : IsLocalDiffeomorphAt ((𝓡 1).prod (J (Euc r))) (J (Euc (r + 1))) ∞ A.tube (B (t, z)) :=
    A'.isLocalDiffeomorphAt _ _ _ (radialCollar_mem_source A n hn s (t, z))
  have hTInj : Injective (mfderiv ((𝓡 1).prod (J (Euc r))) (J (Euc (r + 1))) A.tube (B (t, z))) := by
    obtain ⟨L, hL⟩ := hA'.isInvertible_mfderiv (by simp)
    rw [← hL]
    exact L.injective
  change Injective (mfderiv ((J ℝ).prod (𝓡 1)) (J (Euc (r + 1))) (A.tube ∘ B) (t, z))
  rw [mfderiv_comp _ (hA'.contMDiffAt.mdifferentiableAt (by simp)) ((hB _).mdifferentiableAt (by simp))]
  apply hTInj.comp
  let d := A.radius / 2 * (Real.cos (Real.pi * (t - s)) * Real.pi)
  have hScalar : HasDerivAt (fun x => A.radius / 2 * Real.sin (Real.pi * (x - s))) d t := by
    have hx : HasDerivAt (fun x => Real.pi * (x - s)) Real.pi t := by
      have hId : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
      simpa only [mul_one] using (hId.sub_const s).const_mul Real.pi
    exact ((Real.hasDerivAt_sin _).comp t hx).const_mul (A.radius / 2)
  have hβ : HasFDerivAt β ((1 : ℝ →L[ℝ] ℝ).smulRight (d • n)) t := by
    convert hScalar.hasFDerivAt.smul_const n using 1
    ext x
    simp [ContinuousLinearMap.toSpanSingleton_apply, smul_smul]
  have hβD : mfderiv (J ℝ) (J (Euc r)) β t = ((1 : ℝ →L[ℝ] ℝ).smulRight (d • n)) := by
    rw [mfderiv_eq_fderiv]
    exact hβ.fderiv
  change Injective (mfderiv ((J ℝ).prod (𝓡 1)) ((𝓡 1).prod (J (Euc r)))
    (fun q : ℝ × Circle => (q.2, (β ∘ Prod.fst) q)) (t, z))
  have hβDiff : MDifferentiableAt (J ℝ) (J (Euc r)) β t := hβ.differentiableAt.mdifferentiableAt
  rw [mfderiv_prodMk mdifferentiableAt_snd (hβDiff.comp _ mdifferentiableAt_fst),
    mfderiv_comp _ hβDiff mdifferentiableAt_fst, hβD, mfderiv_fst, mfderiv_snd]
  intro v w he
  have h₂ := congrArg Prod.fst he
  have h₁ : (v.1 - w.1) • (d • n) = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact congrArg Prod.snd he
  have hn' : n ≠ 0 := fun he => by simp [he] at hn
  have hd : d ≠ 0 := mul_ne_zero (half_pos A.radius_pos).ne' (mul_ne_zero h Real.pi_ne_zero)
  have hvw := (smul_eq_zero.mp h₁).resolve_right (smul_ne_zero hd hn')
  exact Prod.ext (sub_eq_zero.mp hvw) h₂

set_option maxHeartbeats 11000000 in
/-- The cores of two disjoint framed tubes that are freely homotopic
are joined by a smooth isotopy through embedded circles. Its interior
can be chosen to avoid the prescribed lower-dimensional obstacle. -/
theorem exists_smooth_isotopy_of_homotopic_framed_cores
    (A₀ A₁ : Framed (M := M) (r := r)) (hDisj : Disjoint A₀.tube.target A₁.tube.target)
    (n₀ n₁ : Euc r) (hn₀ : ‖n₀‖ = 1) (hn₁ : ‖n₁‖ = 1)
    (hHom : A₀.core.Homotopic A₁.core)
    {k : Y → M} (hk : ContMDiff (J D) (J (Euc (r + 1))) ∞ k)
    (hDim : 4 < r + 1) (hObsDim : 2 + finrank ℝ D < r + 1) :
    ∃ g : ℝ × Circle → M, ContMDiff ((J ℝ).prod (𝓡 1)) (J (Euc (r + 1))) ∞ g ∧
      (∀ t : ℝ, Injective (fun z : Circle => g (t, z))) ∧
      (∀ t : ℝ, ∀ z : Circle, Injective (mfderiv (𝓡 1) (J (Euc (r + 1))) (fun v => g (t, v)) z)) ∧
      (∀ z : Circle, g (0, z) = A₀.core z) ∧ (∀ z : Circle, g (1, z) = A₁.core z) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z : Circle, g (t, z) ∉ range k := by
  obtain ⟨H⟩ := hHom
  let L := radialCollar A₀ n₀ 1
  let R := radialCollar A₁ n₁ 3
  have hL := radialCollar_smooth A₀ n₀ hn₀ 1
  have hR := radialCollar_smooth A₁ n₁ hn₁ 3
  obtain ⟨f, hf, hfL, hfR, _⟩ :=
    exists_collared_circle_homotopy_annulus H (1 : Circle) L R hL.continuous.continuousOn hR.continuous.continuousOn
      (fun z => radialCollar_core_of_sin_zero _ _ _ _ z (by rw [show (2 : ℝ) - 1 = 1 by norm_num, mul_one, Real.sin_pi]))
      (fun z => radialCollar_core_of_sin_zero _ _ _ _ z (by rw [sub_self, mul_zero, Real.sin_zero]))
  let p : Circle := 1
  let P := polarCoordinates (E := ℂ) p
  let O₀ := {z : ℂ | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2}
  let O₁ := {z : ℂ | ‖z‖ ∈ Ioo (3 : ℝ) (9 / 2)}
  have hO₀ : IsOpen O₀ := isOpen_Ioo.preimage continuous_norm
  have hO₁ : IsOpen O₁ := isOpen_Ioo.preimage continuous_norm
  have hP (z : ℂ) (hz : 0 < ‖z‖) := polarCoordinates_smooth_and_immersive (m := 1) p (norm_ne_zero_iff.mp hz.ne')
  have hCover {z : ℂ} (hz : ‖z‖ = 1 ∨ ‖z‖ = 4) : z ∈ O₀ ∪ O₁ := by
    rcases hz with hz | hz
    · left
      change ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2
      rw [hz]
      norm_num [mem_Ioo]
    · right
      change ‖z‖ ∈ Ioo (3 : ℝ) (9 / 2)
      rw [hz]
      norm_num [mem_Ioo]
  have hSm : ContMDiffOn (J ℂ) (J (Euc (r + 1))) ∞ f (O₀ ∪ O₁) := by
    apply ContMDiffOn.union_of_isOpen _ _ hO₀ hO₁
    · refine (hL.comp_contMDiffOn (fun z hz => ?_)).congr (fun z hz => hfL z hz.2.le)
      exact (hP z ((by norm_num : (0 : ℝ) < 1 / 2).trans hz.1)).1.contMDiffWithinAt
    · refine (hR.comp_contMDiffOn (fun z hz => ?_)).congr (fun z hz => hfR z hz.1.le)
      exact (hP z ((by norm_num : (0 : ℝ) < 3).trans hz.1)).1.contMDiffWithinAt
  have hPInv (x y : ℂ) (hn : ‖x‖ = ‖y‖) (h : (P x).2 = (P y).2) : x = y := by
    calc
      x = ‖x‖ • (P x).2.val := (polarCoordinates_left_inv p x).symm
      _ = ‖y‖ • (P y).2.val := by rw [hn, h]
      _ = y := polarCoordinates_left_inv p y
  have hTL (z : ℂ) : L (P z) ∈ A₀.tube.target :=
    A₀.tube.map_source (radialCollar_mem_source A₀ n₀ hn₀ 1 (P z))
  have hTR (z : ℂ) : R (P z) ∈ A₁.tube.target :=
    A₁.tube.map_source (radialCollar_mem_source A₁ n₁ hn₁ 3 (P z))
  have hInj : InjOn f {z : ℂ | ‖z‖ = 1 ∨ ‖z‖ = 4} := by
    intro x hx y hy he
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [hfL x (hx.trans_le (by norm_num)), hfL y (hy.trans_le (by norm_num))] at he
      exact hPInv x y (hx.trans hy.symm) (congrArg Prod.fst
        (A₀.tube.injOn (radialCollar_mem_source A₀ n₀ hn₀ 1 (P x))
          (radialCollar_mem_source A₀ n₀ hn₀ 1 (P y)) he))
    · rw [hfL x (hx.trans_le (by norm_num)), hfR y (hy.symm ▸ (by norm_num : (3 : ℝ) ≤ 4))] at he
      have he' : L (P x) = R (P y) := he
      exact (Set.disjoint_left.mp hDisj (hTL x) (he'.symm ▸ hTR y)).elim
    · rw [hfR x (hx.symm ▸ (by norm_num : (3 : ℝ) ≤ 4)), hfL y (hy.trans_le (by norm_num))] at he
      have he' : R (P x) = L (P y) := he
      exact (Set.disjoint_left.mp hDisj (hTL y) (he' ▸ hTR x)).elim
    · rw [hfR x (hx.symm ▸ (by norm_num : (3 : ℝ) ≤ 4)), hfR y (hy.symm ▸ (by norm_num : (3 : ℝ) ≤ 4))] at he
      exact hPInv x y (hx.trans hy.symm) (congrArg Prod.fst
        (A₁.tube.injOn (radialCollar_mem_source A₁ n₁ hn₁ 3 (P x))
          (radialCollar_mem_source A₁ n₁ hn₁ 3 (P y)) he))
  have hImm (z : ℂ) (hz : ‖z‖ = 1 ∨ ‖z‖ = 4) :
      Injective (mfderiv (J ℂ) (J (Euc (r + 1))) f z) := by
    have hz' : 0 < ‖z‖ := by rcases hz with h | h <;> rw [h] <;> norm_num
    obtain ⟨hPS, hPI⟩ := hP z hz'
    rcases hz with hz | hz
    · have hz₀ : z ∈ O₀ := by change ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2; rw [hz]; norm_num [mem_Ioo]
      have he : f =ᶠ[𝓝 z] L ∘ P := (hO₀.eventually_mem hz₀).mono fun w hw => hfL w hw.2.le
      rw [he.mfderiv_eq, mfderiv_comp z ((hL (P z)).mdifferentiableAt (by simp))
        (hPS.mdifferentiableAt (by simp))]
      exact (radialCollar_immersive A₀ n₀ hn₀ 1 (P z).1 (P z).2 (by
        change Real.cos (Real.pi * (‖z‖ - 1)) ≠ 0
        rw [hz, sub_self, mul_zero, Real.cos_zero]
        norm_num)).comp hPI
    · have hz₁ : z ∈ O₁ := by change ‖z‖ ∈ Ioo (3 : ℝ) (9 / 2); rw [hz]; norm_num [mem_Ioo]
      have he : f =ᶠ[𝓝 z] R ∘ P := (hO₁.eventually_mem hz₁).mono fun w hw => hfR w hw.1.le
      rw [he.mfderiv_eq, mfderiv_comp z ((hR (P z)).mdifferentiableAt (by simp))
        (hPS.mdifferentiableAt (by simp))]
      exact (radialCollar_immersive A₁ n₁ hn₁ 3 (P z).1 (P z).2 (by
        change Real.cos (Real.pi * (‖z‖ - 3)) ≠ 0
        rw [hz, show (4 : ℝ) - 3 = 1 by norm_num, mul_one, Real.cos_pi]
        norm_num)).comp hPI
  obtain ⟨g, hg, hGInj, hGImm, hG₀, hG₁, hAvoid⟩ :=
    exists_smooth_circle_isotopy_of_collared_annulus p f hf (hO₀.union hO₁) (fun _ h => hCover h) hSm hInj hImm hk
      (by simpa [Euc] using hDim) (by simpa [Euc] using hObsDim)
  refine ⟨g, hg, hGInj, hGImm, ?_, ?_, hAvoid⟩
  · intro z
    have hPol : P z.val = (1, z) := by
      exact (congrArg P (one_smul ℝ z.val).symm).trans
        (polarCoordinates_smul (E := ℂ) p z zero_lt_one)
    rw [hG₀, hfL _ ((mem_sphere_zero_iff_norm.mp z.property).trans_le (by norm_num))]
    change L (P z.val) = _
    rw [hPol]
    exact radialCollar_core_of_sin_zero _ _ _ _ z (by rw [sub_self, mul_zero, Real.sin_zero])
  · intro z
    have hPol : P ((4 : ℝ) • z.val) = (4, z) := polarCoordinates_smul (E := ℂ) p z (by norm_num)
    have hn : ‖(4 : ℝ) • z.val‖ = 4 := congrArg Prod.fst hPol
    rw [hG₁, hfR _ (hn.symm ▸ (by norm_num : (3 : ℝ) ≤ 4))]
    change R (P ((4 : ℝ) • z.val)) = _
    rw [hPol]
    exact radialCollar_core_of_sin_zero _ _ _ _ z
      (by rw [show (4 : ℝ) - 3 = 1 by norm_num, mul_one, Real.sin_pi])

end

end Uniruledness.AbelianCover
