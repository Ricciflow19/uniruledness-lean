import Uniruledness.AbelianCover.GradientBasinSeparation
import Uniruledness.AbelianCover.FlowSaturatedMorseBandParts
import Uniruledness.AbelianCover.MorseNegativeExitNeighborhood

/-! In a connected Morse band over a separated lower
region, some saddle must link the two regions if every
saddle has descending branches escaping the upper
critical basins. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D M Q : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

set_option maxHeartbeats 10500000 in
/-- Suppose the upper critical points in a connected band
have local descending spheres in that band, and those
spheres avoid all upper backward basins. Some descending
sphere then meets the orbit saturations of both sides
of any open separation below the upper critical points. -/
theorem exists_morse_descending_sphere_linking_both_lower_parts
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
    (p : Q → M) (hp : Injective p) (hpH : ∀ q, l ≤ f (p q))
    (hCrit : ∀ y, f y ∈ Icc l b → mfderiv (Model D) R f y = 0 → y ∈ range p)
    {E V : Q → Type}
    [∀ q, NormedAddCommGroup (E q)] [∀ q, InnerProductSpace ℝ (E q)] [∀ q, FiniteDimensional ℝ (E q)]
    [∀ q, NormedAddCommGroup (V q)] [∀ q, InnerProductSpace ℝ (V q)]
    (c : ∀ q, OpenPartialHomeomorph M (E q × V q)) (h₀ : ∀ q, c q (p q) = 0)
    (U : Q → Set M) (hU : ∀ q, IsOpen (U q)) (hpU : ∀ q, p q ∈ U q) (hUS : ∀ q, U q ⊆ (c q).source)
    (hModel : ∀ q (z : E q × V q) {s t : ℝ}, (0 : ℝ) ∈ Ioo s t →
      (∀ w ∈ Ioo s t, quadraticMorseGradientFlow w z ∈ (c q).target ∧ (c q).symm (quadraticMorseGradientFlow w z) ∈ U q) →
      ∀ w ∈ Ioo s t, Φ ((c q).symm z, w) = (c q).symm (quadraticMorseGradientFlow w z))
    (r R₀ : Q → ℝ) (hr : ∀ q, 0 < r q) (hrR : ∀ q, r q < R₀ q)
    (hBall : ∀ q z, z ∈ ball (0 : E q × V q) (R₀ q) → z ∈ (c q).target ∧ (c q).symm z ∈ U q)
    (hSphere : ∀ q, Nonempty (sphere (0 : E q) (r q)))
    (hSBand : ∀ q (v : sphere (0 : E q) (r q)), f ((c q).symm (v.val, 0)) ∈ Ioo a b)
    (hNoUpper : ∀ q (v : sphere (0 : E q) (r q)) j,
      ¬ Tendsto (fun t => Φ ((c q).symm (v.val, 0), t)) atBot (𝓝 (p j)))
    {A B : Set M} (hA : IsOpen A) (hB : IsOpen B) (hDis : Disjoint A B)
    (hCover : A ∪ B = f ⁻¹' Ioo a l) (hAN : A.Nonempty) (hBN : B.Nonempty) :
    ∃ (q : Q) (u v : sphere (0 : E q) (r q)),
      (c q).symm (u.val, 0) ∈ flowOrbitSaturation Φ A ∧
      (c q).symm (v.val, 0) ∈ flowOrbitSaturation Φ B := by
  let K := f ⁻¹' Ioo a b
  let S := flowOrbitSaturation Φ
  let P (q : Q) := {x | Tendsto (fun t => Φ (x, t)) atBot (𝓝 (p q))}
  let e (q : Q) (v : sphere (0 : E q) (r q)) := (c q).symm (v.val, 0)
  let E₀ (q : Q) := range (e q)
  have hMono (x : M) : Monotone (fun t => f (Φ (x, t))) :=
    monotone_height_of_gradientLikeFlow f (hf.mdifferentiable (by simp)) W Φ hFlow hNonneg x
  have hCov : K ⊆ S A ∪ S B ∪ ⋃ q, P q := by
    intro x hx
    rcases open_height_band_subset_flowOrbitSaturation_union_backward_basins f hf W Φ hΦ hZero hFlow
        hAdd hNonneg hal hK hDistinct hPos hCover hx with h | hh
    · exact Or.inl h
    · obtain ⟨y, hy⟩ := mem_iUnion.mp hh
      obtain ⟨q, hq⟩ := hCrit y.val y.property.1 y.property.2
      refine Or.inr (mem_iUnion.mpr ⟨q, ?_⟩)
      change Tendsto (fun t => Φ (x, t)) atBot (𝓝 (p q))
      rwa [hq]
  have hE (q : Q) : E₀ q ⊆ S A ∪ S B := by
    rintro _ ⟨v, rfl⟩
    rcases hCov (hSBand q v) with h | h
    · exact h
    · obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact (hNoUpper q v j hj).elim
  have hL (T : Set M) (hT : IsOpen T) (q : Q) (h : E₀ q ⊆ S T) : IsOpen (S T ∪ P q) := by
    have h' := isOpen_orbit_saturation_union_morse_backward_basin (c q) Φ hΦ hAdd (h₀ q)
      (hU q) (hpU q) (hUS q) (hModel q) (hr q) (hrR q) (hBall q)
      (isOpen_flowOrbitSaturation Φ hΦ hT) (fun u hu => h (mem_range_self (f := e q) ⟨u, hu⟩))
    change IsOpen (flowOrbitSaturation Φ (S T) ∪ P q) at h'
    rwa [show S T = flowOrbitSaturation Φ T from rfl, flowOrbitSaturation_idem Φ hZero hAdd] at h'
  have hMeet (T L : Set M) (hT : T.Nonempty) (he : T ∪ L = f ⁻¹' Ioo a l) : (K ∩ S T).Nonempty := by
    obtain ⟨x, hx⟩ := hT
    have hxl : x ∈ f ⁻¹' Ioo a l := by rw [← he]; exact Or.inl hx
    exact ⟨x, ⟨hxl.1, hxl.2.trans hlb⟩, ⟨0, (hZero x).symm ▸ hx⟩⟩
  have hD (T L : Set M) (he : T ∪ L = f ⁻¹' Ioo a l) (q : Q) : Disjoint (P q) (S T) := by
    apply disjoint_backward_basin_flowOrbitSaturation_below f hf.continuous Φ hMono (hpH q)
    intro x hx
    have hh : x ∈ f ⁻¹' Ioo a l := by rw [← he]; exact Or.inl hx
    exact hh.2
  have hPP : Pairwise (Disjoint on P) := by
    intro q j hqj
    apply disjoint_left.mpr
    intro x hx hy
    exact hqj (hp (tendsto_nhds_unique hx hy))
  have hSwap : B ∪ A = f ⁻¹' Ioo a l := (union_comm B A).trans hCover
  obtain ⟨q, ⟨_, ⟨u, rfl⟩, hu⟩, ⟨_, ⟨v, rfl⟩, hv⟩⟩ :=
    exists_basin_with_exits_in_both_open_parts hConn
      (isOpen_flowOrbitSaturation Φ hΦ hA) (isOpen_flowOrbitSaturation Φ hΦ hB)
      (disjoint_flowOrbitSaturation_of_open_height_split f Φ hΦ hMono hA hB hDis hCover)
      (hMeet A B hAN hCover) (hMeet B A hBN hSwap) P E₀ (hD A B hCover) (hD B A hSwap)
      hPP hCov (fun q => (hSphere q).elim (fun v => ⟨e q v, mem_range_self v⟩)) hE (hL A hA) (hL B hB)
  exact ⟨q, u, v, hu, hv⟩

end

end Uniruledness.AbelianCover
