import Uniruledness.AbelianCover.RegularBandFlow

/-! Preserve a radial cut while following the height flow in a compact band. -/

namespace Uniruledness.AbelianCover

open Filter Metric Set
open scoped Topology

private theorem preconnected_subset_of_locally_true {S T : Set ℝ}
    (hS : IsPreconnected S) (hT : IsClosed T) (hStart : (S ∩ T).Nonempty)
    (hLocal : ∀ x ∈ S ∩ T, x ∈ interior T) : S ⊆ T := by
  have hCover : S ⊆ interior T ∪ Tᶜ := by
    intro x hx
    by_cases ht : x ∈ T
    · exact Or.inl (hLocal x ⟨hx, ht⟩)
    · exact Or.inr ht
  obtain ⟨x, hx⟩ := hStart
  exact (hS.subset_left_of_subset_union isOpen_interior hT.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hCover ⟨x, hx.1, hLocal x hx⟩).trans interior_subset

private theorem eqOn_of_hasDerivAt_eq_on_ball {g G : ℝ → ℝ} {t δ D : ℝ} (hδ : 0 < δ)
    (hg : ∀ s ∈ ball t δ, HasDerivAt g D s) (hG : ∀ s ∈ ball t δ, HasDerivAt G D s)
    (h0 : g t = G t) : EqOn g G (ball t δ) :=
  isOpen_ball.eqOn_of_deriv_eq isPreconnected_ball
    (fun s hs => (hg s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hG s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hg s hs).deriv.trans (hG s hs).deriv.symm) (mem_ball_self hδ) h0

set_option maxHeartbeats 3300000 in
/-- A trajectory starting outside a radial cut follows a unit-height
lift while the predicted height stays in the band. It cannot hit the
cut from outside if the radial derivative vanishes on a collar. -/
theorem eqOn_affine_and_stays_outside_of_tangent_cut
    (g R : ℝ → ℝ) (hg : Continuous g) (hR : Continuous R)
    {a b t₀ l u c ε : ℝ} (ht₀ : t₀ ∈ Icc a b) (hε : 0 < ε) (hStart : c < R t₀)
    (hSafe : ∀ t ∈ Icc a b, g t₀ + (t - t₀) ∈ Ioo l u)
    (hDer : ∀ t, g t ∈ Ioo l u → c ≤ R t → HasDerivAt g 1 t)
    (hRad : ∀ t, g t ∈ Ioo l u → R t ∈ Ioo (c - ε) (c + ε) → HasDerivAt R 0 t) :
    ∀ t ∈ Icc a b, g t = g t₀ + (t - t₀) ∧ c < R t := by
  let G (t : ℝ) := g t₀ + (t - t₀)
  let T := {t | g t = G t} ∩ {t | c ≤ R t}
  have hT : IsClosed T :=
    (isClosed_eq hg (continuous_const.add (continuous_id.sub continuous_const))).inter (isClosed_le continuous_const hR)
  have hG (s : ℝ) : HasDerivAt G 1 s := ((hasDerivAt_id s).sub_const t₀).const_add _
  have hRadiusLocal (t : ℝ) (ht : g t ∈ Ioo l u) (hCut : R t = c) : ∀ᶠ s in 𝓝 t, R s = c := by
    have hIn : R t ∈ Ioo (c - ε) (c + ε) := by
      rw [hCut]
      exact ⟨sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩
    have hN := inter_mem (hg.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht))
      (hR.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hIn))
    obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp hN
    have hRad' : EqOn R (fun _ => c) (ball t r) :=
      eqOn_of_hasDerivAt_eq_on_ball hr (fun s hs => hRad s (hB hs).1 (hB hs).2)
        (fun s _ => hasDerivAt_const s c) hCut
    exact (isOpen_ball.eventually_mem (mem_ball_self hr)).mono hRad'
  have hLocal (t : ℝ) (ht : t ∈ Icc a b ∩ T) : t ∈ interior T := by
    have hEq : g t = G t := ht.2.1
    have hSafeT : g t ∈ Ioo l u := hEq.symm ▸ hSafe t ht.1
    have hRadius : ∀ᶠ s in 𝓝 t, c ≤ R s := by
      rcases lt_or_eq_of_le (show c ≤ R t from ht.2.2) with hLt | hEq'
      · exact hR.continuousAt.eventually (isOpen_Ioi.eventually_mem hLt) |>.mono fun _ h => h.le
      · exact (hRadiusLocal t hSafeT hEq'.symm).mono fun _ h => h.symm.le
    have hN := inter_mem (hg.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hSafeT)) hRadius
    obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp hN
    have hEq' : EqOn g G (ball t r) :=
      eqOn_of_hasDerivAt_eq_on_ball hr (fun s hs => hDer s (hB hs).1 (hB hs).2) (fun s _ => hG s) hEq
    apply mem_interior_iff_mem_nhds.mpr
    exact (isOpen_ball.eventually_mem (mem_ball_self hr)).mono fun s hs => ⟨hEq' hs, (hB hs).2⟩
  have hStartT : t₀ ∈ T := ⟨by simp [G], hStart.le⟩
  have hConnected : IsPreconnected (Icc a b) := (convex_Icc a b).isPreconnected
  have hSub : Icc a b ⊆ T := preconnected_subset_of_locally_true hConnected hT ⟨t₀, ht₀, hStartT⟩ hLocal
  have hNoHit (t : ℝ) (ht : t ∈ Icc a b) : R t ≠ c := by
    intro hHit
    let U := {s | R s = c}
    have hU : IsClosed U := isClosed_eq hR continuous_const
    have hLocalU (s : ℝ) (hs : s ∈ Icc a b ∩ U) : s ∈ interior U :=
      mem_interior_iff_mem_nhds.mpr
        (hRadiusLocal s ((hSub hs.1).1.symm ▸ hSafe s hs.1) hs.2)
    have hAll : Icc a b ⊆ U := preconnected_subset_of_locally_true hConnected hU ⟨t, ht, hHit⟩ hLocalU
    exact hStart.ne (hAll ht₀).symm
  exact fun t ht => ⟨(hSub ht).1, lt_of_le_of_ne (hSub ht).2 (fun h => hNoHit t ht h.symm)⟩

end Uniruledness.AbelianCover
