import Uniruledness.AbelianCover.MorseBirthDeathChart

/-! A compactly supported perturbation removes both critical
points of a sufficiently small exact cubic pair. The smallness
bound is uniform over heights agreeing with the chart model. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private abbrev V := Option ι → ℝ
private abbrev J (β : Type*) [Fintype β] := 𝓘(ℝ, V (ι := β))
private abbrev R := 𝓘(ℝ, ℝ)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (V (ι := ι)) M]
  [IsManifold (J ι) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]

private theorem contDiff_birthDeathHeight_zero (s : ι → ℝ) :
    ContDiff ℝ ∞ (birthDeathHeight s 0) := by
  let P (i : Option ι) : V (ι := ι) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change ContDiff ℝ ∞ (fun x : V (ι := ι) =>
    (1 / 3 : ℝ) * (P none x) ^ 3 - 0 * P none x + ∑ i, s i * (P (some i) x) ^ 2)
  simp only [zero_mul, sub_zero]
  have hCubic : ContDiff ℝ ∞ (fun x => (P none x) ^ 3) := (P none).contDiff.pow 3
  have hQuad (i : ι) : ContDiff ℝ ∞ (fun x => (P (some i) x) ^ 2) := (P (some i)).contDiff.pow 2
  have hSum : ContDiff ℝ ∞ (fun x : V (ι := ι) => ∑ i : ι, s i * (P (some i) x) ^ 2) :=
    ContDiff.sum (s := Finset.univ) fun i _ => (contDiff_const (c := s i)).mul (hQuad i)
  exact (contDiff_const.mul hCubic).add hSum

set_option maxHeartbeats 8400000 in
set_option maxRecDepth 1750 in
/-- The critical pair of a small positive cubic parameter can
be cancelled by a height change supported inside the chart. -/
theorem exists_cancel_exact_birthDeath_pair
    (c : OpenPartialHomeomorph M (V (ι := ι)))
    (hc : ContMDiffOn (J ι) (J ι) ∞ c c.source)
    (hci : ContMDiffOn (J ι) (J ι) ∞ c.symm c.target)
    {p : M} (hp : p ∈ c.source) (hp₀ : c p = 0)
    (s : ι → ℝ) (hs : ∀ i, s i ≠ 0)
    {G : Set M} (hG : IsOpen G) (hpG : p ∈ G) :
    ∃ (K : Set M) (ε₀ : ℝ),
      IsCompact K ∧ p ∈ interior K ∧ K ⊆ G ∩ c.source ∧ 0 < ε₀ ∧
      ∀ ε ∈ Ioo 0 ε₀, ∀ f : M → ℝ, ContMDiff (J ι) R ∞ f →
        (∀ x ∈ c.source, f x = f p + birthDeathHeight s ε (c x)) →
        {x ∈ K | mfderiv (J ι) R f x = 0} =
          {c.symm (Pi.single none (Real.sqrt ε)), c.symm (Pi.single none (-Real.sqrt ε))} ∧
        ∃ g : M → ℝ, ContMDiff (J ι) R ∞ g ∧ EqOn g f (interior K)ᶜ ∧
          ∀ x ∈ K, mfderiv (J ι) R g x ≠ 0 := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (V (ι := ι)) M
  obtain ⟨K, hK, hpK, hKG⟩ := exists_compact_subset (hG.inter c.open_source) ⟨hpG, hp⟩
  obtain ⟨K₀, hK₀, hpK₀, hK₀K⟩ := exists_compact_subset isOpen_interior hpK
  have hKc : K ⊆ c.source := hKG.trans inter_subset_right
  have hK₀c : K₀ ⊆ c.source := hK₀K.trans (interior_subset.trans hKc)
  obtain ⟨u, U, hu, hU, hK₀U, hUChart, huEq, huZero⟩ :=
    exists_smooth_cutoff_coordinate_map_of_chart c hc hK₀ isOpen_interior
      (show K₀ ⊆ interior K ∩ c.source from subset_inter hK₀K hK₀c)
  obtain ⟨v, W, hv, hW, hKW, hWChart, hvEq, _⟩ :=
    exists_smooth_cutoff_coordinate_map_of_chart c hc hK c.open_source
      (show K ⊆ c.source ∩ c.source from subset_inter hKc hKc)
  let P : V (ι := ι) →L[ℝ] ℝ := ContinuousLinearMap.proj none
  let F (ε : ℝ) (x : M) := birthDeathHeight s 0 (v x) + ε * (2 * u x none - v x none)
  have hF : ContMDiff (R.prod (J ι)) R ∞ (uncurry F) := by
    have huP : ContMDiff (R.prod (J ι)) R ∞ (fun z : ℝ × M => u z.2 none) :=
      P.contDiff.contMDiff.comp (hu.comp contMDiff_snd)
    have hvP : ContMDiff (R.prod (J ι)) R ∞ (fun z : ℝ × M => v z.2 none) :=
      P.contDiff.contMDiff.comp (hv.comp contMDiff_snd)
    exact ((contDiff_birthDeathHeight_zero s).contMDiff.comp (hv.comp contMDiff_snd)).add
      (contMDiff_fst.mul ((contMDiff_const.mul huP).sub hvP))
  have hFε (ε : ℝ) : ContMDiff (J ι) R ∞ (F ε) :=
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hChartDerivative {g : M → ℝ} (hg : ContMDiff (J ι) R ∞ g)
      {x : M} (hx : x ∈ c.source) {k ε : ℝ}
      (he : g ∘ c.symm =ᶠ[𝓝 (c x)] fun y => k + birthDeathHeight s ε y) :
      mfderiv (J ι) R g x = 0 ↔ fderiv ℝ (birthDeathHeight s ε) (c x) = 0 := by
    rw [← fderiv_smooth_openChart_eq_zero_iff_mfderiv_eq_zero hg c hc hci hx]
    rw [he.fderiv_eq, fderiv_const_add]
  have hChartGerm {D : Set M} (hD : IsOpen D) (hDc : D ⊆ c.source)
      {g : M → ℝ} {k ε : ℝ}
      (h : ∀ x ∈ D, g x = k + birthDeathHeight s ε (c x)) {x : M} (hx : x ∈ D) :
      g ∘ c.symm =ᶠ[𝓝 (c x)] fun y => k + birthDeathHeight s ε y := by
    have hImage := c.isOpen_image_of_subset_source hD hDc
    filter_upwards [hImage.eventually_mem (mem_image_of_mem c hx)] with y hy
    obtain ⟨z, hz, rfl⟩ := hy
    simpa only [Function.comp_apply, c.left_inv (hDc hz)] using h z hz
  have hFW (ε : ℝ) (x : M) (hx : x ∈ W) :
      F ε x = birthDeathHeight s ε (c x) + 2 * ε * u x none := by
    simp only [F, hvEq hx, birthDeathHeight, zero_mul, sub_zero]
    ring
  let S := K \ interior K₀
  have hS : IsCompact S := hK.diff isOpen_interior
  have hRegular (x : M) (hx : x ∈ S) : mfderiv (J ι) R (F 0) x ≠ 0 := by
    intro hCritical
    have he := hChartGerm hW (fun _ hz => (hWChart hz).2)
      (g := F 0) (k := 0) (ε := 0) (fun z hz => by simpa using hFW 0 z hz) (hKW hx.1)
    have hd := (hChartDerivative (hFε 0) (hKc hx.1) he).mp hCritical
    obtain ⟨h₁, h₂⟩ := (fderiv_birthDeathHeight_eq_zero_iff s hs 0 (c x)).mp hd
    have hZero : c x = 0 := by
      funext i
      cases i with
      | none => exact not_ne_iff.mp (fun hn => pow_ne_zero 2 hn h₁)
      | some i => exact h₂ i
    exact hx.2 ((c.injOn (hKc hx.1) hp (hZero.trans hp₀.symm)).symm ▸ hpK₀)
  have hReg := eventually_mfderiv_ne_zero_on_compact_parameter_family hF hS hRegular
  let A := c '' interior K
  have hA : IsOpen A := c.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hKc)
  have h0A : 0 ∈ A := hp₀ ▸ mem_image_of_mem c hpK
  let axis (r : ℝ) : V (ι := ι) := Pi.single none r
  have hAxis : Continuous axis := continuous_pi fun i => by
    cases i with
    | none => exact continuous_id
    | some i => simpa [axis] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  have hPlus : ∀ᶠ ε in 𝓝 (0 : ℝ), axis (Real.sqrt ε) ∈ A := by
    apply (hAxis.comp Real.continuous_sqrt).continuousAt
    simpa [axis] using hA.mem_nhds h0A
  have hMinus : ∀ᶠ ε in 𝓝 (0 : ℝ), axis (-Real.sqrt ε) ∈ A := by
    apply (hAxis.comp Real.continuous_sqrt.neg).continuousAt
    simpa [axis] using hA.mem_nhds h0A
  obtain ⟨ε₀, hε₀, hBall⟩ := Metric.mem_nhds_iff.mp (hReg.and (hPlus.and hMinus))
  refine ⟨K, ε₀, hK, hpK, hKG, hε₀, ?_⟩
  intro ε hε f hf hModel
  have hεball : ε ∈ ball (0 : ℝ) ε₀ := by
    simpa [Real.dist_eq, abs_of_pos hε.1] using hε.2
  obtain ⟨hShell, hInPos, hInNeg⟩ := hBall hεball
  have hFcrit (x : M) (hx : x ∈ c.source) :
      mfderiv (J ι) R f x = 0 ↔ fderiv ℝ (birthDeathHeight s ε) (c x) = 0 :=
    hChartDerivative hf hx (hChartGerm c.open_source Subset.rfl hModel hx)
  have hRoots := birthDeathHeight_critical_points_of_pos_parameter s hs hε.1
  have hCriticalSet :
      {x ∈ K | mfderiv (J ι) R f x = 0} =
        {c.symm (axis (Real.sqrt ε)), c.symm (axis (-Real.sqrt ε))} := by
    ext x
    constructor
    · rintro ⟨hx, hd⟩
      have hxC := hKc hx
      have hr : c x ∈ {axis (Real.sqrt ε), axis (-Real.sqrt ε)} :=
        hRoots ▸ (show c x ∈ {y | fderiv ℝ (birthDeathHeight s ε) y = 0} from
          (hFcrit x hxC).mp hd)
      rw [← c.left_inv hxC]
      rcases hr with hr | hr
      · exact Or.inl (congrArg c.symm (show c x = axis (Real.sqrt ε) from hr))
      · exact Or.inr (congrArg c.symm (show c x = axis (-Real.sqrt ε) from hr))
    · have atRoot (r : ℝ) (hIn : axis r ∈ A)
          (hr : axis r ∈ ({axis (Real.sqrt ε), axis (-Real.sqrt ε)} : Set V)) :
          c.symm (axis r) ∈ {x ∈ K | mfderiv (J ι) R f x = 0} := by
        obtain ⟨y, hy, he⟩ := hIn
        have hyK := interior_subset hy
        rw [← he, c.left_inv (hKc hyK)]
        have hDeriv : axis r ∈ {z | fderiv ℝ (birthDeathHeight s ε) z = 0} :=
          hRoots.symm ▸ hr
        refine ⟨hyK, (hFcrit y (hKc hyK)).mpr ?_⟩
        rw [he]
        exact hDeriv
      rintro (rfl | rfl)
      · exact atRoot _ hInPos (Or.inl rfl)
      · exact atRoot _ hInNeg (Or.inr rfl)
  let g (x : M) := f x + 2 * ε * u x none
  have hg : ContMDiff (J ι) R ∞ g :=
    hf.add (contMDiff_const.mul (P.contDiff.contMDiff.comp hu))
  have hgFixed : EqOn g f (interior K)ᶜ := fun x hx => by simp [g, huZero x hx]
  have hInnerModel (x : M) (hx : x ∈ U) :
      g x = f p + birthDeathHeight s (-ε) (c x) := by
    rw [show g x = f x + 2 * ε * u x none from rfl, hModel x (hUChart hx).2, huEq hx]
    simp only [birthDeathHeight]
    ring
  refine ⟨hCriticalSet, g, hg, hgFixed, ?_⟩
  intro x hx hd
  by_cases hInt : x ∈ interior K₀
  · have hxU := hK₀U (interior_subset hInt)
    have he := hChartGerm hU (fun _ hz => (hUChart hz).2) hInnerModel hxU
    exact birthDeathHeight_regular_of_neg_parameter s hs (neg_neg_of_pos hε.1) (c x)
      ((hChartDerivative hg (hKc hx) he).mp hd)
  · have he : g =ᶠ[𝓝 x] fun y => f p + F ε y := by
      filter_upwards [hW.eventually_mem (hKW hx)] with y hy
      change f y + 2 * ε * u y none = f p + F ε y
      rw [hModel y (hWChart hy).2, hFW ε y hy, add_assoc]
    have hxC := hKc hx
    have hCont : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
      have H := c.continuousOn_symm.continuousAt (c.open_target.mem_nhds (c.map_source hxC))
      change Tendsto c.symm (𝓝 (c x)) (𝓝 (c.symm (c x))) at H
      simpa only [c.left_inv hxC] using H
    have hCoord : g ∘ c.symm =ᶠ[𝓝 (c x)] fun y => f p + (F ε ∘ c.symm) y :=
      he.comp_tendsto hCont
    have hd' := (fderiv_smooth_openChart_eq_zero_iff_mfderiv_eq_zero hg c hc hci hxC).mpr hd
    rw [hCoord.fderiv_eq, fderiv_const_add] at hd'
    exact hShell x ⟨hx, hInt⟩
      ((fderiv_smooth_openChart_eq_zero_iff_mfderiv_eq_zero (hFε ε) c hc hci hxC).mp hd')

end

end Uniruledness.AbelianCover
