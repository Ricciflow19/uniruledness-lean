import Uniruledness.AbelianCover.ProperMorseIndexOneFlow
import Uniruledness.AbelianCover.TransportedFullNegativeMorseDisk
import Uniruledness.AbelianCover.DisjointMorseDiskThickenings
import Uniruledness.AbelianCover.DisjointSupportedMorseHeightReplacements
import Uniruledness.AbelianCover.MorseCriticalValueLoweringInDiskChart

/-! Move a finite family of equal positive-index critical points to
one prescribed common height by disjoint compact replacements. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := J ℝ

variable {I M ι : Type} [Fintype I] [DecidableEq I] [Finite ι]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

set_option maxHeartbeats 22000000 in
set_option synthInstance.maxHeartbeats 800000 in
/-- Coalesce a full finite band of critical points having the same
positive Morse index. Preserve their germs up to height translations,
all other critical values and the function outside the band. -/
theorem exists_coalesced_equal_positive_index_morse_critical_values
    (f : M → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    (hCompact : ∀ l u, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {x | mfderiv (J (I → ℝ)) R f x = 0}.Finite)
    (hDistinct : InjOn f {x | mfderiv (J (I → ℝ)) R f x = 0})
    (hMorse : ∀ x, mfderiv (J (I → ℝ)) R f x = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x) 0).det)
    {d k : ℕ} (hDim : Fintype.card I = d + 1)
    {l c a u : ℝ} (hlc : l < c) (hca : c < a)
    (p : ι → M) (hp : Injective p)
    (hVal : ∀ i, f (p i) ∈ Ioo a u)
    (hCrit : ∀ i, mfderiv (J (I → ℝ)) R f (p i) = 0)
    (hIndex : ∀ i, morseCriticalIndex (I := I) f (p i) = k + 1)
    (hOnly : ∀ x, f x ∈ Icc l u → mfderiv (J (I → ℝ)) R f x = 0 → x ∈ range p) :
    ∃ g : M → ℝ, ContMDiff (J (I → ℝ)) R ∞ g ∧ (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧
      {x | mfderiv (J (I → ℝ)) R g x = 0} = {x | mfderiv (J (I → ℝ)) R f x = 0} ∧
      (∀ i, g (p i) = a) ∧
      (∀ x, mfderiv (J (I → ℝ)) R f x = 0 → x ∉ range p → g x = f x) ∧
      (∀ x, mfderiv (J (I → ℝ)) R f x = 0 →
        morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g x) 0 =
          morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x) 0) ∧
      ∃ K : Set M, IsCompact K ∧ EqOn g f Kᶜ ∧ MapsTo f K (Ioo l u) ∧ MapsTo g K (Ioo l u) := by
  classical
  have hBand (i : ι) : f (p i) ∈ Ioo l u := ⟨hlc.trans (hca.trans (hVal i).1), (hVal i).2⟩
  by_cases hEmpty : IsEmpty ι
  · exact ⟨f, hf, hCompact, rfl, fun i => (hEmpty.false i).elim, fun _ _ _ => rfl, fun _ _ => rfl,
      ∅, isCompact_empty, fun _ _ => rfl, fun x hx => (notMem_empty x hx).elim,
      fun x hx => (notMem_empty x hx).elim⟩
  let : Nonempty ι := not_isEmpty_iff.mp hEmpty
  have hlu : l < u := ((hBand (Classical.choice inferInstance)).1).trans (hBand (Classical.choice inferInstance)).2
  have hRa' (x : M) (hx : f x = l) : mfderiv (J (I → ℝ)) R f x ≠ 0 := by
    intro hc
    obtain ⟨i, rfl⟩ := hOnly x (hx.symm ▸ ⟨le_rfl, hlu.le⟩) hc
    exact (hBand i).1.ne hx.symm
  have hRu (x : M) (hx : f x = u) : mfderiv (J (I → ℝ)) R f x ≠ 0 := by
    intro hc
    obtain ⟨i, rfl⟩ := hOnly x (hx.symm ▸ ⟨hlu.le, le_rfl⟩) hc
    exact (hBand i).2.ne hx
  obtain ⟨hH, C, U, A, hLocal, hPos, hNone⟩ :=
    exists_proper_morse_flow_without_equal_positive_index_connections_in_band (k := k)
      f hf hCompact hFinite hDistinct hMorse hRa' hRu hDim
  let Crit := {x : M // mfderiv (J (I → ℝ)) R f x = 0}
  let H (q : Crit) := morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f q.val) 0
  let D (q : Crit) := EuclideanSpace ℝ {i : I // morseNegativeEigenvalue (H q) (hH q) i}
  let E (q : Crit) := EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue (H q) (hH q) i}
  let q (i : ι) : Crit := ⟨p i, hCrit i⟩
  have hModel (j : Crit) (z : D j × E j) {b t : ℝ} (hStart : (0 : ℝ) ∈ Ioo b t)
      (hDom : ∀ s ∈ Ioo b t, quadraticMorseGradientFlow s z ∈ (C j).target ∧
        (C j).symm (quadraticMorseGradientFlow s z) ∈ U j) :
      ∀ s ∈ Ioo b t, A.flow ((C j).symm z, s) = (C j).symm (quadraticMorseGradientFlow s z) := by
    obtain ⟨_, _, _, _, _, hCi, _, hMatch⟩ := hLocal j
    exact morseGradientFlow_eq_quadratic_in_chart_interval (C j) hCi A.field A.smooth_field
      A.flow A.flow_zero A.integral_curve hMatch z hStart hDom
  have hFixed (x : M) (hx : mfderiv (J (I → ℝ)) R f x = 0) (t : ℝ) : A.flow (x, t) = x := by
    let j : Crit := ⟨x, hx⟩
    obtain ⟨_, hpU, hUS, h₀, _, _, _, _⟩ := hLocal j
    exact morseGradientFlow_fixes_chart_center (C j) A.flow hUS (hModel j) hpU h₀ t
  have hNoLower (i : ι) (y x : M) (hx : f x ∈ Ico c (f (p i)))
      (hc : mfderiv (J (I → ℝ)) R f x = 0)
      (hLim : Tendsto (fun t => A.flow (y, t)) atTop (𝓝 (p i))) :
      ¬ Tendsto (fun t => A.flow (y, t)) atBot (𝓝 x) := by
    obtain ⟨j, rfl⟩ := hOnly x ⟨hlc.le.trans hx.1, hx.2.le.trans (hBand i).2.le⟩ hc
    intro hBack
    exact hNone (q j) (q i) (Ioo_subset_Icc_self (hBand j)) (Ioo_subset_Icc_self (hBand i))
      hx.2 (hIndex j) (hIndex i) ⟨y, hBack, hLim⟩
  let B (i : ι) := closedBall (0 : D (q i)) (Real.sqrt (f (p i) - c))
  have hDisks (i : ι) : ∃ ρ > 0, ∃ T : OpenPartialHomeomorph (D (q i) × E (q i)) M,
      B i ×ˢ closedBall (0 : E (q i)) ρ ⊆ T.source ∧
      ContMDiffOn (J (D (q i) × E (q i))) (J (I → ℝ)) ∞ T T.source ∧
      ContMDiffOn (J (I → ℝ)) (J (D (q i) × E (q i))) ∞ T.symm T.target ∧
      T 0 = p i ∧ (∀ z ∈ T.source, f (T z) = quadraticMorseHeight (f (p i)) z) ∧
      ∀ z ∈ B i, Tendsto (fun t => A.flow (T (z, 0), t)) atTop (𝓝 (p i)) := by
    obtain ⟨hU, hpU, hUS, h₀, hC, hCi, hQ, hMatch⟩ := hLocal (q i)
    obtain ⟨ρ, hρ, T, hT, hTs, hTi, hT₀, hTH, _, _, hLim⟩ :=
      exists_transported_full_negative_morse_disk_avoiding_lower_critical_points f hf A hCompact hDistinct
        (p i) (hCrit i) (hca.trans (hVal i).1)
        (fun x hx hc => hPos x ⟨hlc.le.trans hx.1, hx.2.trans (hBand i).2.le⟩ hc)
        hFixed (hNoLower i) (C (q i)) h₀ hC hCi hQ hU hpU hUS hMatch
    exact ⟨ρ, hρ, T, hT, hTs, hTi, hT₀, hTH, hLim⟩
  choose ρ hρ T hSource hT hTi hT₀ hTH hLim using hDisks
  have hB (i : ι) : IsCompact (B i) := isCompact_closedBall _ _
  have hSrc (i : ι) : B i ×ˢ ({0} : Set (E (q i))) ⊆ (T i).source :=
    (prod_mono subset_rfl (singleton_subset_iff.mpr (mem_closedBall_self (hρ i).le))).trans (hSource i)
  have hDisj : Pairwise (fun i j => Disjoint (T i '' (B i ×ˢ ({0} : Set (E (q i)))))
      (T j '' (B j ×ˢ ({0} : Set (E (q j)))))) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
    have hz₂ : z.2 = 0 := hz.2
    have hw₂ : w.2 = 0 := hw.2
    have hzEq : z = (z.1, 0) := Prod.ext rfl hz₂
    have hwEq : w = (w.1, 0) := Prod.ext rfl hw₂
    rw [hzEq, hwEq] at he
    have hj := hLim j w.1 hw.1
    rw [he] at hj
    exact hij (hp (tendsto_nhds_unique (hLim i z.1 hz.1) hj))
  let η (i : ι) := Real.sqrt (u - f (p i)) / 2
  have hη (i : ι) : 0 < η i := half_pos (Real.sqrt_pos.mpr (sub_pos.mpr (hVal i).2))
  obtain ⟨r, hr, hR, hRDisj⟩ := exists_pairwise_disjoint_compact_disk_chart_thickenings T B hB hSrc hDisj η hη
  have hUpper (i : ι) : f (p i) + r i ^ 2 < u := by
    have hr' : r i < Real.sqrt (u - f (p i)) := (hr i).2.trans (half_lt_self (Real.sqrt_pos.mpr (sub_pos.mpr (hVal i).2)))
    have h := (sq_lt_sq₀ (hr i).1.le (Real.sqrt_nonneg _)).mpr hr'
    rw [Real.sq_sqrt (sub_nonneg.mpr (hVal i).2.le)] at h
    linarith
  have hReplace (i : ι) : ∃ (g : M → ℝ) (K : Set M),
      ContMDiff (J (I → ℝ)) R ∞ g ∧ g (p i) = a ∧ (∀ y, g y ≤ f y) ∧
      IsCompact K ∧ EqOn g f Kᶜ ∧ (∀ y ∈ K, c ≤ g y ∧ f y ≤ f (p i) + r i ^ 2) ∧
      (∀ y ∈ K, mfderiv (J (I → ℝ)) R f y = 0 → y = p i) ∧
      K = T i '' (B i ×ˢ closedBall (0 : E (q i)) (r i)) ∧
      {y | mfderiv (J (I → ℝ)) R g y = 0} = {y | mfderiv (J (I → ℝ)) R f y = 0} ∧
      (∀ y, mfderiv (J (I → ℝ)) R f y = 0 → ∃ a : ℝ, g =ᶠ[𝓝 y] fun x => f x + a) := by
    obtain ⟨g, hg, hValG, hBelow, ⟨K, _, hK, hOff, hBounds, hKCrit, hKImage⟩, hCritG, hGerm, _⟩ :=
      exists_lower_morse_critical_value_in_disk_chart_with_band_control f hf (p i)
        (T i) (hT i) (hTi i) (hT₀ i) (hTH i) hca (hVal i).1 (hr i).1 (hR i)
    exact ⟨g, K, hg, hValG, hBelow, hK, hOff, hBounds, hKCrit, hKImage, hCritG, hGerm⟩
  choose g K hg hValG hBelow hK hOff hBounds hKCrit hKImage hCritG hGerm using hReplace
  have hKDisj : Pairwise (Disjoint on K) := by
    intro i j hij
    change Disjoint (K i) (K j)

    rw [hKImage i, hKImage j]
    exact hRDisj hij
  obtain ⟨g', hg', hCompactG, hLocalG, hLocalOff, hCritG'⟩ :=
    exists_disjoint_supported_morse_height_replacements f hf hCompact g hg K hK hKDisj hOff hCritG
  have hpK (i : ι) : p i ∈ K i := by
    by_contra h
    exact (hVal i).1.ne ((hValG i).symm.trans (hOff i h))
  have hKcritOff (x : M) (hx : mfderiv (J (I → ℝ)) R f x = 0) (hne : x ∉ range p) : x ∉ ⋃ i, K i := by
    intro hxK
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxK
    exact hne ⟨i, (hKCrit i x hi hx).symm⟩
  refine ⟨g', hg', hCompactG, hCritG', fun i => (hLocalG i _ (hpK i)).eq_of_nhds.trans (hValG i),
    fun x hx hne => (hLocalOff x (hKcritOff x hx hne)).eq_of_nhds, ?_, ⋃ i, K i, isCompact_iUnion hK,
    fun x hx => (hLocalOff x hx).eq_of_nhds, ?_, ?_⟩
  · intro x hx
    by_cases h : x ∈ ⋃ i, K i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      obtain ⟨b, hG⟩ := hGerm i x hx
      exact centeredMorseHessian_eq_of_add_constant_germ ((hLocalG i x hi).trans hG)
    · exact centeredMorseHessian_eq_of_add_constant_germ (show g' =ᶠ[𝓝 x] fun y => f y + 0 from
        (hLocalOff x h).mono (fun _ he => he.trans (add_zero _).symm))
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨hlc.trans_le ((hBounds i x hi).1.trans (hBelow i x)), (hBounds i x hi).2.trans_lt (hUpper i)⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [(hLocalG i x hi).eq_of_nhds]
    exact ⟨hlc.trans_le (hBounds i x hi).1, (hBelow i x).trans_lt ((hBounds i x hi).2.trans_lt (hUpper i))⟩

end

end Uniruledness.AbelianCover
