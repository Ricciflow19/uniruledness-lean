import Uniruledness.AbelianCover.MorseNegativeExitNeighborhood
import Uniruledness.AbelianCover.BackwardEscapeFromMorseCriticalSheets

/-! An isolated Morse crossing can join two open parts of
the lower band only if its descending sphere meets both. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D E V M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

set_option maxHeartbeats 10500000 in
/-- If an isolated Morse crossing joins a separated lower
open band, the small descending sphere meets each of
the two lower open parts. -/
theorem negative_morse_sphere_meets_both_lower_parts_of_connected_crossing
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (Φ : M × ℝ → M) (hΦ : Continuous Φ)
    (hZero : ∀ x, Φ (x, 0) = x) (hFlow : ∀ x, IsMIntegralCurve (I := Model D) (fun t => Φ (x, t)) W)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (hNonneg : ∀ x, (0 : ℝ) ≤ mfderiv (Model D) R f x (W x))
    {a l b : ℝ} (hal : a < l) (hlb : l < b) (hK : IsCompact (f ⁻¹' Icc l b))
    (hConn : IsPreconnected (f ⁻¹' Ioo a b))
    (hDistinct : InjOn f {y | mfderiv (Model D) R f y = 0})
    (hPos : ∀ y, f y ∈ Icc l b → mfderiv (Model D) R f y ≠ 0 →
      (0 : ℝ) < mfderiv (Model D) R f y (W y))
    {p : M} (hp : f p ∈ Ioo l b)
    (hOnly : ∀ y, f y ∈ Icc l b → mfderiv (Model D) R f y = 0 → y = p)
    (c : OpenPartialHomeomorph M (E × V)) (h₀ : c p = 0)
    {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) (hUS : U ⊆ c.source)
    (hModel : ∀ z : E × V, ∀ {s t : ℝ}, (0 : ℝ) ∈ Ioo s t →
      (∀ w ∈ Ioo s t, quadraticMorseGradientFlow w z ∈ c.target ∧ c.symm (quadraticMorseGradientFlow w z) ∈ U) →
      ∀ w ∈ Ioo s t, Φ (c.symm z, w) = c.symm (quadraticMorseGradientFlow w z))
    {r R₀ : ℝ} (hr : 0 < r) (hrR : r < R₀)
    (hBall : ∀ z ∈ ball (0 : E × V) R₀, z ∈ c.target ∧ c.symm z ∈ U)
    (hSphere : ∀ u ∈ sphere (0 : E) r, f (c.symm (u, 0)) ∈ Ioo a l)
    {A B : Set M} (hA : IsOpen A) (hB : IsOpen B) (hDis : Disjoint A B)
    (hCover : A ∪ B = f ⁻¹' Ioo a l) (hAN : A.Nonempty) (hBN : B.Nonempty) :
    (∃ u ∈ sphere (0 : E) r, c.symm (u, 0) ∈ A) ∧
    (∃ u ∈ sphere (0 : E) r, c.symm (u, 0) ∈ B) := by
  let K := f ⁻¹' Ioo a b
  let sat (S : Set M) := {x | ∃ t, Φ (x, t) ∈ S}
  let P := {x | Tendsto (fun t => Φ (x, t)) atBot (𝓝 p)}
  have hMono (x : M) : Monotone (fun t => f (Φ (x, t))) :=
    monotone_height_of_gradientLikeFlow f (hf.mdifferentiable (by simp)) W Φ hFlow hNonneg x
  have hSub (S T : Set M) (h : S ∪ T = f ⁻¹' Ioo a l) : S ⊆ K := fun x hx =>
    have hxl : x ∈ f ⁻¹' Ioo a l := by rw [← h]; exact Or.inl hx
    ⟨hxl.1, hxl.2.trans hlb⟩
  have hOpen (S : Set M) (hS : IsOpen S) : IsOpen (sat S) := by
    rw [show sat S = ⋃ t : ℝ, (fun x => Φ (x, t)) ⁻¹' S from by ext x; simp [sat]]
    exact isOpen_iUnion fun _ => hS.preimage (hΦ.comp (continuous_id.prodMk continuous_const))
  have hCoverK : K ⊆ sat A ∪ sat B ∪ P := by
    intro x hx
    change f x ∈ Ioo a b at hx
    have hLower (t : ℝ) (ht : f (Φ (x, t)) ∈ Ioo a l) : x ∈ sat A ∪ sat B := by
      rcases (hCover.symm ▸ ht : Φ (x, t) ∈ A ∪ B) with h | h
      · exact Or.inl ⟨t, h⟩
      · exact Or.inr ⟨t, h⟩
    by_cases hxl : f x < l
    · exact Or.inl (hLower 0 (by rw [hZero]; exact ⟨hx.1, hxl⟩))
    · have hInc : f ⁻¹' Icc l (f x) ⊆ f ⁻¹' Icc l b :=
        preimage_mono (Icc_subset_Icc_right hx.2.le)
      have hK' := hK.of_isClosed_subset (isClosed_Icc.preimage hf.continuous) hInc
      rcases gradient_orbit_descends_past_or_converges_to_critical_point f hf W Φ hΦ hZero hFlow hAdd
          hNonneg hK' hDistinct (fun y hy => hPos y (hInc hy)) with
        ⟨t, ht, hlt⟩ | ⟨y, hy, hCrit, hLim⟩
      · let v := (max a (f (Φ (x, t))) + l) / 2
        have hv : v ∈ Ioo a l := by
          have h := max_lt hal hlt
          dsimp [v]
          exact ⟨by linarith [le_max_left a (f (Φ (x, t)))], by linarith⟩
        have hvlo : f (Φ (x, t)) ≤ v := by
          have h := max_lt hal hlt
          dsimp [v]
          linarith [le_max_right a (f (Φ (x, t)))]
        have hvhi : v ≤ f (Φ (x, 0)) := by rw [hZero]; exact hv.2.le.trans (le_of_not_gt hxl)
        have hCont : Continuous (fun s => f (Φ (x, s))) :=
          hf.continuous.comp (hΦ.comp (continuous_const.prodMk continuous_id))
        obtain ⟨w, _, hw⟩ := intermediate_value_Icc ht hCont.continuousOn ⟨hvlo, hvhi⟩
        change f (Φ (x, w)) = v at hw
        exact Or.inl (hLower w (by rw [hw]; exact hv))
      · right
        change Tendsto (fun t => Φ (x, t)) atBot (𝓝 p)
        rwa [← hOnly y (hInc hy) hCrit]
  have hSatDis : Disjoint (sat A) (sat B) := by
    apply disjoint_left.mpr
    rintro x ⟨s, hs⟩ ⟨t, ht⟩
    let γ (w : ℝ) := Φ (x, w)
    have hγ : Continuous γ := hΦ.comp (continuous_const.prodMk continuous_id)
    have hA' : γ s ∈ f ⁻¹' Ioo a l := by rw [← hCover]; exact Or.inl hs
    have hB' : γ t ∈ f ⁻¹' Ioo a l := by rw [← hCover]; exact Or.inr ht
    have hImage : γ '' uIcc s t ⊆ A ∪ B := by
      rintro _ ⟨w, hw, rfl⟩
      have hm := (hMono x).mapsTo_uIcc hw
      rw [hCover]
      exact (ordConnected_Ioo.uIcc_subset hA' hB') hm
    have hPc : IsPreconnected (γ '' uIcc s t) := isPreconnected_uIcc.image γ hγ.continuousOn
    have hh := hPc.subset_left_of_subset_union hA hB hDis hImage
      ⟨γ s, mem_image_of_mem _ left_mem_uIcc, hs⟩
    exact disjoint_left.mp hDis (hh (mem_image_of_mem _ right_mem_uIcc)) ht
  have hPB (S T : Set M) (h : S ∪ T = f ⁻¹' Ioo a l) : Disjoint P (sat T) := by
    apply disjoint_left.mpr
    rintro x hx ⟨t, ht⟩
    have hLim : f p ≤ f (Φ (x, t)) :=
      le_of_tendsto ((hf.continuous.tendsto p).comp hx)
        ((eventually_le_atBot t).mono fun _ hst => hMono x hst)
    have hy : Φ (x, t) ∈ f ⁻¹' Ioo a l := by rw [← h]; exact Or.inr ht
    exact hp.1.not_ge (hLim.trans hy.2.le)
  have hNoMonoSide (S T : Set M) (hS : IsOpen S) (hT : IsOpen T)
      (hST : S ∪ T = f ⁻¹' Ioo a l) (hSN : S.Nonempty) (hTN : T.Nonempty)
      (hSD : Disjoint (sat S) (sat T)) (hC : K ⊆ sat S ∪ sat T ∪ P) :
      ¬ (∀ u ∈ sphere (0 : E) r, c.symm (u, 0) ∈ S) := by
    intro hNeg
    have hSP : IsOpen (sat S ∪ P) :=
      isOpen_orbit_saturation_union_morse_backward_basin c Φ hΦ hAdd h₀ hU hpU hUS
        hModel hr hrR hBall hS hNeg
    have hD : Disjoint (sat S ∪ P) (sat T) := disjoint_union_left.mpr ⟨hSD, hPB S T hST⟩
    have hCover' : K ⊆ (sat S ∪ P) ∪ sat T := by
      intro x hx
      rcases hC hx with (hs | ht) | hp
      · exact Or.inl (Or.inl hs)
      · exact Or.inr ht
      · exact Or.inl (Or.inr hp)
    obtain ⟨x, hx⟩ := hSN
    have hxP : x ∈ sat S ∪ P := Or.inl ⟨0, (hZero x).symm ▸ hx⟩
    have hCon := hConn.subset_left_of_subset_union hSP (hOpen T hT) hD hCover' ⟨x, hSub S T hST hx, hxP⟩
    obtain ⟨y, hy⟩ := hTN
    have hyP : y ∈ sat T := ⟨0, (hZero y).symm ▸ hy⟩
    exact disjoint_left.mp hD (hCon (hSub T S ((union_comm T S).trans hST) hy)) hyP
  constructor
  · by_contra! h
    apply hNoMonoSide B A hB hA ((union_comm B A).trans hCover) hBN hAN hSatDis.symm
      (by simpa only [union_comm (sat B) (sat A)] using hCoverK)
    intro u hu
    exact ((show c.symm (u, 0) ∈ A ∪ B from hCover.symm ▸ hSphere u hu)).resolve_left (h u hu)
  · by_contra! h
    apply hNoMonoSide A B hA hB hCover hAN hBN hSatDis hCoverK
    intro u hu
    exact ((show c.symm (u, 0) ∈ A ∪ B from hCover.symm ▸ hSphere u hu)).resolve_right (h u hu)

end

end Uniruledness.AbelianCover
