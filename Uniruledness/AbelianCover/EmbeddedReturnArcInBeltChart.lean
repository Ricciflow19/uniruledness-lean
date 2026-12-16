import Uniruledness.AbelianCover.EmbeddedBeltReturnArc
import Uniruledness.AbelianCover.EmbeddedCircleCrossingBelt
import Uniruledness.AbelianCover.SmoothCircleCrossingBelt
import Uniruledness.AbelianCover.ImmersiveCircleFromPeriodicLift
import Uniruledness.AbelianCover.SmoothBeltCircleCertificate
import Uniruledness.AbelianCover.MorseSurgeryTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! In the handle chart, the belt-crossing loop can use
a smooth embedded return arc with linear end germs. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology
open scoped ContDiff Manifold unitInterval InnerProductSpace

noncomputable section

variable {E V F Y : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
  [T2Space Y] [CompactSpace Y] [Nonempty Y]
  {n : ℕ} [Fact (finrank ℝ V = n + 1)]

private abbrev Sphere (W : Type) [NormedAddCommGroup W] := sphere (0 : W) 1
private abbrev J (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] := 𝓘(ℝ, W)
private abbrev R := J ℝ

set_option maxHeartbeats 11500000 in
/-- In a compact smooth level, smooth the return of a
belt-crossing loop while preserving its end germs in the
handle chart and separating it from the central diameter. -/
theorem exists_smooth_belt_circle_with_embedded_return_arc
    (H : OpenPartialHomeomorph (E × Sphere V) Y)
    {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (hSource : H.source = ball (0 : E) s ×ˢ univ)
    (hH : ContMDiffOn ((J E).prod (𝓡 n)) (J F) ∞ H H.source)
    (hHi : ContMDiffOn (J F) ((J E).prod (𝓡 n)) ∞ H.symm H.target)
    (v : Sphere E) (w : Sphere V)
    (γ : Path (H (-r • v.val, w)) (H (-r • v.val, w)))
    (hLine : ∀ t : I, t.val ≤ 1 / 2 → γ t = H ((r * (4 * t.val - 1)) • v.val, w))
    (hBelt : ∀ t : I, γ t ∈ range (fun q : Sphere V => H (0, q)) ↔ t.val = 1 / 4)
    (hDim : 2 < finrank ℝ F) :
    let axis (t : ℝ) := H (t • v.val, w)
    let belt := range (fun q : Sphere V => H (0, q))
    let K := Icc (1 / 4 : ℝ) (7 / 8)
    ∃ g : ℝ → Y, ContMDiffOn R (J F) ∞ g K ∧ IsClosedEmbedding (fun t : K => g t.val) ∧
      (∀ t ∈ K, Injective (mfderiv R (J F) g t)) ∧ MapsTo g K beltᶜ ∧
      (∀ t ∈ Icc (1 / 4 : ℝ) (3 / 8), g t = axis (2 * r * t)) ∧
      (∀ t ∈ Icc (13 / 16 : ℝ) (7 / 8), g t = axis (4 * r * (t - 1))) ∧
      Disjoint (g '' Ioo (1 / 4 : ℝ) (7 / 8)) (axis '' Icc (-r / 2) (r / 2)) ∧
      (∃ loop : C(AddCircle (1 : ℝ), Y), IsClosedEmbedding loop ∧
        (∀ t : I, t.val ≤ 1 / 2 → loop (unitIntervalCircle t) = axis (r * (2 * t.val - 1 / 2))) ∧
        ∀ t : I, loop (unitIntervalCircle t) ∈ belt ↔ t.val = 1 / 4) ∧
      HasSmoothCircleCrossingBelt (F := F) axis belt := by
  let loc (t : ℝ) := (t • v.val, w)
  let axis := H ∘ loc
  let belt := range (fun q : Sphere V => H (0, q))
  have hv : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
  have hMap (t : ℝ) (ht : t ∈ Ioo (-s) s) : loc t ∈ H.source := by
    rw [hSource]
    refine ⟨mem_ball_zero_iff.mpr ?_, mem_univ _⟩
    change ‖t • v.val‖ < s
    rw [norm_smul, Real.norm_eq_abs, hv, mul_one]
    exact abs_lt.mpr ht
  have hSub : HandleAxis r ⊆ Ioo (-s) s := Icc_subset_Ioo (neg_lt_neg hrs) hrs
  have hMapR : MapsTo loc (HandleAxis r) H.source := fun _ ht => hMap _ (hSub ht)
  have hLoc : ContMDiff R ((J E).prod (𝓡 n)) ∞ loc :=
    (contMDiff_id.smul contMDiff_const).prodMk contMDiff_const
  have hSm : ContMDiffOn R (J F) ∞ axis (Ioo (-s) s) := hH.comp hLoc.contMDiffOn hMap
  have hAxisInj : InjOn axis (HandleAxis r) := by
    intro x hx y hy he
    have hVec : x • v.val = y • v.val := congrArg Prod.fst (H.injOn (hMapR hx) (hMapR hy) he)
    have hv₀ : v.val ≠ 0 := by
      intro h
      rw [h, norm_zero] at hv
      exact zero_ne_one hv
    exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, hVec, sub_self])).resolve_right hv₀)
  let coord (y : Y) := innerSL ℝ v.val (H.symm y).1
  have hCoord : ContMDiffOn (J F) R ∞ coord H.target :=
    ((innerSL ℝ v.val).contDiff.contMDiff.comp contMDiff_fst).comp_contMDiffOn hHi
  have hCoordAxis (t : ℝ) (ht : t ∈ Ioo (-s) s) : coord (axis t) = t := by
    change innerSL ℝ v.val (H.symm (H (loc t))).1 = t
    rw [H.left_inv (hMap t ht)]
    change ⟪v.val, t • v.val⟫_ℝ = t
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
    ring
  have hImm (t : ℝ) (ht : t ∈ Ioo (-s) s) : Injective (mfderiv R (J F) axis t) := by
    have he : coord ∘ axis =ᶠ[𝓝 t] id :=
      (isOpen_Ioo.eventually_mem ht).mono fun _ hz => hCoordAxis _ hz
    have hD : mfderiv R R (coord ∘ axis) t = mfderiv R R (id : ℝ → ℝ) t := he.mfderiv_eq
    rw [mfderiv_id, mfderiv_comp t
      ((hCoord.contMDiffAt (H.open_target.mem_nhds (H.map_source (hMap t ht)))).mdifferentiableAt (by simp))
      ((hSm.contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt (by simp))] at hD
    intro x y hxy
    have h := congrArg (mfderiv (J F) R coord (axis t)) hxy
    change ((mfderiv (J F) R coord (axis t)).comp (mfderiv R (J F) axis t)) x =
      ((mfderiv (J F) R coord (axis t)).comp (mfderiv R (J F) axis t)) y at h
    rw [hD] at h
    exact h
  have hBSource (q : Sphere V) : ((0 : E), q) ∈ H.source := by
    rw [hSource]
    exact ⟨mem_ball_zero_iff.mpr (by simpa using hr.trans hrs), mem_univ _⟩
  have hBClosed : IsClosed belt := (isCompact_range
    (H.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) hBSource)).isClosed
  have hAxisB (t : ℝ) (ht : t ∈ HandleAxis r) : axis t ∈ belt ↔ t = 0 := by
    constructor
    · rintro ⟨q, hq⟩
      have hVec := congrArg Prod.fst (H.injOn (hBSource q) (hMapR ht) hq)
      change 0 = t • v.val at hVec
      rcases smul_eq_zero.mp hVec.symm with he | he
      · exact he
      · rw [he, norm_zero] at hv
        exact (zero_ne_one hv).elim
    · rintro rfl
      exact ⟨w, by change H (0, w) = H (0 • v.val, w); rw [zero_smul]⟩
  let tail (t : I) : I := ⟨(1 + t.val) / 2, ⟨by linarith [t.property.1], by linarith [t.property.2]⟩⟩
  have hTail : Continuous tail :=
    ((continuous_const.add continuous_subtype_val).div_const 2).subtype_mk _
  have hFirst : γ (tail 0) = axis r := by
    rw [hLine _ (by norm_num [tail])]
    change H ((r * (4 * ((1 + 0) / 2) - 1)) • v.val, w) = H (r • v.val, w)
    rw [show r * (4 * ((1 + 0) / 2) - 1) = r by ring]
  have hLast : γ (tail 1) = axis (-r) := by
    have he : tail 1 = 1 := Subtype.ext (by norm_num [tail])
    rw [he]
    exact γ.target
  let back : Path (axis r) (axis (-r)) :=
    ⟨⟨fun t => γ (tail t), γ.continuous.comp hTail⟩, hFirst, hLast⟩
  have hBack (t : I) : back t ∉ belt := by
    intro h
    have he := (hBelt (tail t)).mp h
    change (1 + t.val) / 2 = 1 / 4 at he
    linarith [t.property.1]
  let k (t : ℝ) := axis (r * Real.sin t)
  have hSin (t : ℝ) : r * Real.sin t ∈ Ioo (-s) s := by
    have h : |r * Real.sin t| ≤ r := by
      rw [abs_mul, abs_of_pos hr]
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_sin t, Real.sin_le_one t⟩) hr.le).trans_eq
        (mul_one r)
    exact abs_lt.mp (h.trans_lt hrs)
  have hk : ContMDiff R (J F) ∞ k := contMDiffOn_univ.mp (hSm.comp
    (contDiff_const.mul Real.contDiff_sin).contMDiff.contMDiffOn (fun t _ => hSin t))
  have hObstacle : axis '' Icc (-r / 2) (r / 2) ⊆ range k := by
    rintro _ ⟨t, ht, rfl⟩
    have hlo : -1 ≤ t / r := (le_div_iff₀ hr).mpr (by linarith [ht.1])
    have hhi : t / r ≤ 1 := (div_le_iff₀ hr).mpr (by linarith [ht.2])
    refine ⟨Real.arcsin (t / r), ?_⟩
    change axis (r * Real.sin (Real.arcsin (t / r))) = axis t
    rw [Real.sin_arcsin hlo hhi, mul_div_cancel₀ _ hr.ne']
  obtain ⟨g, hg, hEmb, hGImm, hGB, hG₁, hG₂, hDisj⟩ :=
    exists_embedded_return_arc_avoiding_belt_and_diameter hr axis
    (hSm.continuousOn.mono hSub) hAxisInj
    (hSm.mono (Ioo_subset_Ioo (neg_le_neg hrs.le) hrs.le))
    (fun t ht => hImm t (hSub (Ioo_subset_Icc_self ht))) hBClosed hAxisB back hBack k hk hObstacle hDim
  have hSmall : Icc (-r / 2) (r / 2) ⊆ HandleAxis r := Icc_subset_Icc (by linarith) (by linarith)
  have hC : ContinuousOn axis (Icc (-r / 2) (r / 2)) := hSm.continuousOn.mono (hSmall.trans hSub)
  have hI : InjOn axis (Icc (-r / 2) (r / 2)) := hAxisInj.mono hSmall
  have hL : g (1 / 4) = axis (r / 2) := by
    rw [hG₁ _ (by norm_num : (1 / 4 : ℝ) ∈ Icc (1 / 4) (3 / 8))]
    congr 1
    ring
  have hR : g (7 / 8) = axis (-r / 2) := by
    rw [hG₂ _ (by norm_num : (7 / 8 : ℝ) ∈ Icc (13 / 16) (7 / 8))]
    congr 1
    ring
  have hReturnI : InjOn g (Icc (1 / 4 : ℝ) (7 / 8)) :=
    fun x hx y hy he => congrArg Subtype.val (hEmb.injective (show g (⟨x, hx⟩ : Icc (1 / 4 : ℝ) (7 / 8)).val =
      g (⟨y, hy⟩ : Icc (1 / 4 : ℝ) (7 / 8)).val from he))
  refine ⟨g, hg, hEmb, hGImm, hGB, hG₁, hG₂, hDisj, ?_, ?_⟩
  · exact exists_embedded_circle_crossing_belt_of_return_arc hr axis g belt hC hI
      (fun x hx => hAxisB x (hSmall hx)) hg.continuousOn hReturnI hGB hL hR hDisj
  · have hMidWide : Ioo (-r) r ⊆ Ioo (-s) s := Ioo_subset_Ioo (neg_le_neg hrs.le) hrs.le
    obtain ⟨circle, hCircle, ⟨lift, hLift, hPer, hLiftImm, hAgree, t₀, θ, hθ₀, hθSm, hθPos, hGerm⟩, z, hUnique⟩ :=
      exists_smooth_periodic_circle_crossing_belt_of_return_arc hr axis g belt (hSm.mono hMidWide)
        (fun x hx => hImm x (hMidWide hx)) hI (fun x hx => hAxisB x (hSmall hx))
        hg hGImm hReturnI hGB hG₁ hG₂ hDisj
    let E₀ := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
    let loop := circle.comp (⟨E₀.symm, E₀.symm.continuous⟩ : C(Circle, AddCircle (1 : ℝ)))
    obtain ⟨hLoop, hLoopSm, hLoopImm, hEval⟩ := immersive_circle_of_periodic_lift circle hCircle
      lift hLift hPer hLiftImm hAgree
    refine ⟨loop, hLoop, hLoopSm, hLoopImm, ⟨E₀ z, ?_⟩, t₀, θ, hθ₀, hθSm, hθPos, ?_⟩
    · intro a
      change circle (E₀.symm a) ∈ belt ↔ a = E₀ z
      rw [hUnique]
      exact E₀.symm_apply_eq
    · exact (Filter.EventuallyEq.of_eq (funext hEval)).trans hGerm

set_option maxHeartbeats 11500000 in
/-- In a compact smooth level, smooth the return of a
belt-crossing loop while preserving its end germs in the
handle chart and separating it from the central diameter. -/
theorem exists_embedded_belt_return_arc_in_smooth_handle_chart
    (H : OpenPartialHomeomorph (E × Sphere V) Y)
    {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (hSource : H.source = ball (0 : E) s ×ˢ univ)
    (hH : ContMDiffOn ((J E).prod (𝓡 n)) (J F) ∞ H H.source)
    (hHi : ContMDiffOn (J F) ((J E).prod (𝓡 n)) ∞ H.symm H.target)
    (v : Sphere E) (w : Sphere V)
    (γ : Path (H (-r • v.val, w)) (H (-r • v.val, w)))
    (hLine : ∀ t : I, t.val ≤ 1 / 2 → γ t = H ((r * (4 * t.val - 1)) • v.val, w))
    (hBelt : ∀ t : I, γ t ∈ range (fun q : Sphere V => H (0, q)) ↔ t.val = 1 / 4)
    (hDim : 2 < finrank ℝ F) :
    let axis (t : ℝ) := H (t • v.val, w)
    let belt := range (fun q : Sphere V => H (0, q))
    let K := Icc (1 / 4 : ℝ) (7 / 8)
    ∃ g : ℝ → Y, ContMDiffOn R (J F) ∞ g K ∧ IsClosedEmbedding (fun t : K => g t.val) ∧
      (∀ t ∈ K, Injective (mfderiv R (J F) g t)) ∧ MapsTo g K beltᶜ ∧
      (∀ t ∈ Icc (1 / 4 : ℝ) (3 / 8), g t = axis (2 * r * t)) ∧
      (∀ t ∈ Icc (13 / 16 : ℝ) (7 / 8), g t = axis (4 * r * (t - 1))) ∧
      Disjoint (g '' Ioo (1 / 4 : ℝ) (7 / 8)) (axis '' Icc (-r / 2) (r / 2)) ∧
      ∃ loop : C(AddCircle (1 : ℝ), Y), IsClosedEmbedding loop ∧
        (∀ t : I, t.val ≤ 1 / 2 → loop (unitIntervalCircle t) = axis (r * (2 * t.val - 1 / 2))) ∧
        ∀ t : I, loop (unitIntervalCircle t) ∈ belt ↔ t.val = 1 / 4 := by
  obtain ⟨g, hg, hEmb, hImm, hOff, hLeft, hRight, hDisj, hTopological, _⟩ :=
    exists_smooth_belt_circle_with_embedded_return_arc H hr hrs hSource hH hHi v w γ hLine hBelt hDim
  exact ⟨g, hg, hEmb, hImm, hOff, hLeft, hRight, hDisj, hTopological⟩

end

end Uniruledness.AbelianCover
