import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UnitInterval

/-! A compact band across which every point has a descending
path cannot create an extra component of the sublevel. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped unitInterval

variable {M : Type*} [TopologicalSpace M] [LocallyPathConnectedSpace M]

private theorem exists_pos_mem_nhdsWithin_unitInterval_zero {T : Set I} (h : T ∈ 𝓝 (0 : I)) :
    ∃ t ∈ T, (0 : I) < t := by
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp h
  let t := min (ε / 2) (1 / 2)
  have ht : 0 < t := lt_min (half_pos hε) (by norm_num)
  have ht₁ : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let s : I := ⟨t, ht.le, ht₁⟩
  refine ⟨s, hBall ?_, ht⟩
  rw [mem_ball]
  change dist t (0 : ℝ) < ε
  rw [Real.dist_eq, sub_zero, abs_of_pos ht]
  exact (min_le_left _ _).trans_lt (by linarith)

set_option maxHeartbeats 6500000 in
/-- A path-connected sublevel stays path connected through a
compact band if each higher point can begin a strictly
descending path. -/
theorem isPathConnected_sublevel_of_compact_descending_band
    (f : M → ℝ) (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (hK : IsCompact (f ⁻¹' Icc a b)) (hLow : IsPathConnected (f ⁻¹' Iic a))
    (hDesc : ∀ x, f x ∈ Ioc a b → ∃ γ : C(I, M), γ 0 = x ∧
      ∀ t : I, 0 < t → f (γ t) < f x) :
    IsPathConnected (f ⁻¹' Iic b) := by
  let O := f ⁻¹' Iio b
  have hO : IsOpen O := isOpen_Iio.preimage hf
  have hFind (x : M) (hx : x ∈ O) : ∃ y ∈ f ⁻¹' Iic a, JoinedIn O x y := by
    by_contra! hNone
    let P := pathComponentIn O x
    have hxP : x ∈ P := mem_pathComponentIn_self hx
    have hPA : P ⊆ f ⁻¹' Icc a b := by
      intro y hy
      have hY : y ∈ O := pathComponentIn_subset hy
      have hyA : a < f y := lt_of_not_ge fun he => hNone y he hy
      exact ⟨hyA.le, (show f y < b from hY).le⟩
    have hTop : IsCompact (closure P) :=
      hK.of_isClosed_subset isClosed_closure (closure_minimal hPA (isClosed_Icc.preimage hf))
    obtain ⟨y, hy, hMin⟩ := hTop.exists_isMinOn ⟨x, subset_closure hxP⟩ hf.continuousOn
    have hyO : y ∈ O := show f y < b from (hMin (subset_closure hxP)).trans_lt hx
    let Q := pathComponentIn O y
    have hQ : IsOpen Q := hO.pathComponentIn y
    have hyQ : y ∈ Q := mem_pathComponentIn_self hyO
    obtain ⟨z, hzQ, hzP⟩ := mem_closure_iff.mp hy Q hQ hyQ
    have hyP : y ∈ P := (show JoinedIn O x z from hzP).trans (show JoinedIn O y z from hzQ).symm
    have hAy : a < f y := lt_of_not_ge fun he => hNone y he hyP
    obtain ⟨γ, hStart, hγ⟩ := hDesc y ⟨hAy, (show f y < b from hyO).le⟩
    have hNear : γ ⁻¹' P ∈ 𝓝 (0 : I) := by
      apply γ.continuous.continuousAt
      apply (hO.pathComponentIn x).mem_nhds
      rw [hStart]
      exact hyP
    obtain ⟨t, ht, ht₀⟩ := exists_pos_mem_nhdsWithin_unitInterval_zero hNear
    exact (hMin (subset_closure ht)).not_gt (hγ t ht₀)
  obtain ⟨o, ho⟩ := hLow.nonempty
  have hIn : f ⁻¹' Iic a ⊆ f ⁻¹' Iic b := preimage_mono (Iic_subset_Iic.mpr hab.le)
  refine ⟨o, hIn ho, fun x hx => ?_⟩
  have hOpen (y : M) (hy : y ∈ O) : JoinedIn (f ⁻¹' Iic b) o y := by
    obtain ⟨z, hz, hZ⟩ := hFind y hy
    exact ((hLow.joinedIn o ho z hz).mono hIn).trans
      (hZ.symm.mono (preimage_mono Iio_subset_Iic_self))
  rcases (show f x ≤ b from hx).lt_or_eq with he | he
  · exact hOpen x he
  · obtain ⟨γ, hStart, hγ⟩ := hDesc x ⟨he.symm ▸ hab, hx⟩
    have hE : γ 1 ∈ O := show f (γ 1) < b from (hγ 1 zero_lt_one).trans_eq he
    let P : Path x (γ 1) := ⟨γ, hStart, rfl⟩
    have hP : JoinedIn (f ⁻¹' Iic b) x (γ 1) := by
      refine ⟨P, fun t => ?_⟩
      rcases (show (0 : I) ≤ t from t.property.1).eq_or_lt with h | h
      · have ht : t = 0 := h.symm
        rw [ht]
        change f (γ 0) ≤ b
        rw [hStart, he]
      · exact ((hγ t h).trans_eq he).le
    exact (hOpen _ hE).trans hP.symm

end Uniruledness.AbelianCover
