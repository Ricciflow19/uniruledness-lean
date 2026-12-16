import Uniruledness.AbelianCover.SmoothRegularLevelTransport

/-! Moving along a gradient trajectory does not change either
of its limiting critical points. Compact sections of such
orbits transport as closed embeddings into a regular level. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {M : Type*} [TopologicalSpace M]

/-- A finite shift of the starting point along a flow preserves
a forward limit. -/
theorem tendsto_atTop_orbit_of_time_shift (Φ : M × ℝ → M)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    {x p : M} (h : Tendsto (fun t => Φ (x, t)) atTop (𝓝 p)) (s : ℝ) :
    Tendsto (fun t => Φ (Φ (x, s), t)) atTop (𝓝 p) := by
  have hShift : Tendsto (fun t : ℝ => s + t) atTop atTop :=
    tendsto_atTop_add_const_left atTop s tendsto_id
  exact (h.comp hShift).congr (fun t => hAdd x s t)

/-- A finite shift of the starting point along a flow preserves
a backward limit. -/
theorem tendsto_atBot_orbit_of_time_shift (Φ : M × ℝ → M)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    {x p : M} (h : Tendsto (fun t => Φ (x, t)) atBot (𝓝 p)) (s : ℝ) :
    Tendsto (fun t => Φ (Φ (x, s), t)) atBot (𝓝 p) := by
  have hShift : Tendsto (fun t : ℝ => s + t) atBot atBot :=
    tendsto_atBot_add_const_left atBot s tendsto_id
  exact (h.comp hShift).congr (fun t => hAdd x s t)

variable [T2Space M]

/-- A compact section of a flow can be moved into a common
level along an open partial homeomorphism following its orbits.
Both limit relations are preserved pointwise. -/
theorem exists_closedEmbedding_in_level_of_orbit_transport
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : M → ℝ) (b : ℝ)
    (Φ : M × ℝ → M) (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (e : C(X, M)) (hEmb : IsClosedEmbedding e)
    (S : OpenPartialHomeomorph M M) (hSource : ∀ x, e x ∈ S.source)
    (hLevel : ∀ x, f (S (e x)) = b) (hOrb : ∀ x, ∃ t, S (e x) = Φ (e x, t)) :
    ∃ j : C(X, {y : M // f y = b}), IsClosedEmbedding j ∧
      (∀ x, (j x).val = S (e x)) ∧
      (∀ x p, Tendsto (fun t => Φ (e x, t)) atTop (𝓝 p) →
        Tendsto (fun t => Φ ((j x).val, t)) atTop (𝓝 p)) ∧
      ∀ x p, Tendsto (fun t => Φ (e x, t)) atBot (𝓝 p) →
        Tendsto (fun t => Φ ((j x).val, t)) atBot (𝓝 p) := by
  let j : C(X, {y : M // f y = b}) := ⟨fun x => ⟨S (e x), hLevel x⟩,
    (S.continuousOn.comp_continuous e.continuous hSource).subtype_mk hLevel⟩
  have hInj : Injective j := fun x y he =>
    hEmb.injective (S.injOn (hSource x) (hSource y) (congrArg Subtype.val he))
  refine ⟨j, j.continuous.isClosedEmbedding hInj, fun _ => rfl, ?_, ?_⟩
  · intro x p hp
    obtain ⟨t, ht⟩ := hOrb x
    change Tendsto (fun s => Φ (S (e x), s)) atTop (𝓝 p)
    rw [ht]
    exact tendsto_atTop_orbit_of_time_shift Φ hAdd hp t
  · intro x p hp
    obtain ⟨t, ht⟩ := hOrb x
    change Tendsto (fun s => Φ (S (e x), s)) atBot (𝓝 p)
    rw [ht]
    exact tendsto_atBot_orbit_of_time_shift Φ hAdd hp t

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := Model ℝ

/-- Every orbit of a globally nondecreasing height flow meets
a level of strictly positive height slope at most once. -/
theorem eq_orbit_times_of_same_regular_height
    (f : M → ℝ) (hf : ContMDiff (Model E) R ∞ f)
    (W : ∀ x : M, TangentSpace (Model E) x)
    (Φ : M × ℝ → M) (hFlow : ∀ x, IsMIntegralCurve (I := Model E) (fun t => Φ (x, t)) W)
    (hNonneg : ∀ x, (0 : ℝ) ≤ mfderiv (Model E) R f x (W x))
    {b : ℝ} (hPos : ∀ x, f x = b → (0 : ℝ) < mfderiv (Model E) R f x (W x))
    (x : M) {s t : ℝ} (hs : f (Φ (x, s)) = b) (ht : f (Φ (x, t)) = b) : s = t := by
  let g (w : ℝ) := f (Φ (x, w))
  have hDer (w : ℝ) : HasDerivAt g (mfderiv (Model E) R f (Φ (x, w)) (W (Φ (x, w)))) w :=
    hasDerivAt_height_along_integralCurve f (hf.mdifferentiable (by simp)) W (hFlow x) w
  have hG : Differentiable ℝ g := fun w => (hDer w).differentiableAt
  have hMono : Monotone g := monotone_of_deriv_nonneg hG (fun w => by
    rw [(hDer w).deriv]
    exact hNonneg _)
  have hStrict (a d : ℝ) (had : a < d) (ha : g a = b) (hd : g d = b) : False := by
    have hSlope (w : ℝ) (hw : w ∈ interior (Icc a d)) : 0 < deriv g w := by
      have hw' := interior_subset hw
      have he : g w = b := le_antisymm ((hMono hw'.2).trans_eq hd) (ha.symm.trans_le (hMono hw'.1))
      rw [(hDer w).deriv]
      exact hPos _ he
    have hInc := strictMonoOn_of_deriv_pos (convex_Icc a d) hG.continuous.continuousOn hSlope
    have hl := hInc (left_mem_Icc.mpr had.le) (right_mem_Icc.mpr had.le) had
    rw [ha, hd] at hl
    exact (lt_irrefl b) hl
  exact le_antisymm (le_of_not_gt (fun h => hStrict t s h ht hs))
    (le_of_not_gt (fun h => hStrict s t h hs ht))

/-- Transport an embedded compact section from one regular
level to another by the specified flow. The transport preserves
the forward and backward limits of each of its points. -/
theorem exists_closedEmbedding_transport_on_compact_regular_band
    (f : M → ℝ) (hf : ContMDiff (Model E) R ∞ f)
    (W : ∀ x : M, TangentSpace (Model E) x)
    (hW : ContMDiff (Model E) ((Model E).prod (Model E)) ∞
      (fun x => Bundle.TotalSpace.mk' E x (W x)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model E).prod R) (Model E) ∞ Φ)
    (hZero : ∀ x, Φ (x, 0) = x)
    (hFlow : ∀ x, IsMIntegralCurve (I := Model E) (fun t => Φ (x, t)) W)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (hNonneg : ∀ x, (0 : ℝ) ≤ mfderiv (Model E) R f x (W x))
    {l u a b : ℝ} (hK : IsCompact (f ⁻¹' Icc l u))
    (hPos : ∀ x, f x ∈ Icc l u → (0 : ℝ) < mfderiv (Model E) R f x (W x))
    (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u) (hab : a ≠ b)
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (e : C(X, M)) (hEmb : IsClosedEmbedding e) (hLevel : ∀ x, f (e x) = a) :
    ∃ j : C(X, {y : M // f y = b}), IsClosedEmbedding j ∧
      (∀ x, ∃ t, (j x).val = Φ (e x, t)) ∧
      (∀ x p, Tendsto (fun t => Φ (e x, t)) atTop (𝓝 p) →
        Tendsto (fun t => Φ ((j x).val, t)) atTop (𝓝 p)) ∧
      (∀ x p, Tendsto (fun t => Φ (e x, t)) atBot (𝓝 p) →
        Tendsto (fun t => Φ ((j x).val, t)) atBot (𝓝 p)) ∧
      ∃ S : OpenPartialHomeomorph M M,
        ContMDiffOn (Model E) (Model E) ∞ S S.source ∧
        ContMDiffOn (Model E) (Model E) ∞ S.symm S.target ∧
        ∀ x, e x ∈ S.source ∧ (j x).val = S (e x) := by
  have hShift : a + (b - a) = b := by ring
  obtain ⟨S, hSource, _, hS, hSi, hOrbit⟩ :=
    exists_flow_openPartialHomeomorph_on_compact_regular_band f hf W hW Φ hΦ hZero hFlow
      hAdd hNonneg hK hPos (sub_ne_zero.mpr hab.symm)
  have hIn (x : X) : e x ∈ S.source := by
    rw [hSource]
    change f (e x) ∈ Ioo l u ∧ f (e x) + (b - a) ∈ Ioo l u
    exact ⟨(hLevel x).symm ▸ ha, by rw [hLevel x, hShift]; exact hb⟩
  have hHeight (x : X) : f (S (e x)) = b := by
    rw [(hOrbit _ (hIn x)).1, hLevel x, hShift]
  have hOrb (x : X) : ∃ t, S (e x) = Φ (e x, t) := (hOrbit _ (hIn x)).2
  obtain ⟨j, hj, hJ, hTop, hBot⟩ :=
    exists_closedEmbedding_in_level_of_orbit_transport f b Φ hAdd e hEmb S hIn hHeight hOrb
  exact ⟨j, hj, fun x => (hJ x).symm ▸ hOrb x, hTop, hBot, S, hS, hSi, fun x => ⟨hIn x, hJ x⟩⟩

end

end Uniruledness.AbelianCover
