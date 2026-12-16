import Uniruledness.AbelianCover.TrivialMorseBirthRelator
import Uniruledness.AbelianCover.TracedMorseRelationsAfterPrefix

/-! Place the auxiliary pair just above the common handle level.
The later attaching relations still normally generate there, without
using either of the new critical points. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [LocallyPathConnectedSpace M]

private abbrev J (I : Type) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

set_option maxHeartbeats 12200000 in
/-- Insert the auxiliary pair between the common handle level and
a prescribed upper cut. Its lower attaching relation is trivial.
All normally generating relations can be traced to later crossings,
and both heights have the same sublevels outside the birth window. -/
theorem exists_auxiliary_birth_before_traced_morse_relations
    (f : M → ℝ) (hf : ContMDiff (J I) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFin : {x | mfderiv (J I) R f x = 0}.Finite)
    (hInj : InjOn f {x | mfderiv (J I) R f x = 0})
    (hMorse : ∀ x, mfderiv (J I) R f x = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x) 0).det)
    {d : ℕ} (hd : Fintype.card I = d + 1) (hDim : 2 ≤ d)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hRa : ∀ x, f x = a → mfderiv (J I) R f x ≠ 0)
    (hRb : ∀ x, f x = b → mfderiv (J I) R f x ≠ 0)
    (hIdx : ∀ x, f x ∈ Icc a b → mfderiv (J I) R f x = 0 → 2 ≤ morseCriticalIndex (I := I) f x)
    (hPath : IsPathConnected (f ⁻¹' Iic a)) (hSC : SimplyConnectedSpace (f ⁻¹' Iic b))
    (hHit : b ∈ range f) :
    ∃ (g : M → ℝ) (K : Set M) (x y : M) (t : ℝ),
      ContMDiff (J I) R ∞ g ∧ (∀ l u : ℝ, IsCompact (g ⁻¹' Icc l u)) ∧
      IsCompact K ∧ EqOn g f Kᶜ ∧ MapsTo f K (Ioo a t) ∧ MapsTo g K (Ioo a t) ∧
      a < g x ∧ g x < g y ∧ g y < t ∧ t < c ∧
      mfderiv (J I) R g x = 0 ∧ mfderiv (J I) R g y = 0 ∧
      morseCriticalIndex (I := I) g x = 2 ∧ morseCriticalIndex (I := I) g y = 3 ∧
      (∀ z, g z ∈ Icc a t → mfderiv (J I) R g z = 0 → z = x ∨ z = y) ∧
      {z | mfderiv (J I) R g z = 0}.Finite ∧ InjOn g {z | mfderiv (J I) R g z = 0} ∧
      (∀ z, mfderiv (J I) R g z = 0 →
        IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g z) 0).det) ∧
      (∀ s ∉ Ioo a t, f ⁻¹' Iic s = g ⁻¹' Iic s) ∧
      ∀ o : g ⁻¹' Iic a,
        IsLiftedMorseAttachingCircleClass (I := I) g o x 1 ∧
        ∃ S : Set (FundamentalGroup (g ⁻¹' Iic a) o), S.Finite ∧ Subgroup.normalClosure S = ⊤ ∧
          S.ncard ≤ {z | g z ∈ Icc t b ∧ mfderiv (J I) R g z = 0 ∧ morseCriticalIndex (I := I) g z = 2}.ncard ∧
          (∀ z, g z ∈ Icc t b → mfderiv (J I) R g z = 0 → morseCriticalIndex (I := I) g z = 2 →
            ∃ w ∈ S, IsLiftedMorseAttachingCircleClass (I := I) g o z w) ∧
          (∀ w ∈ S, ∃ z, g z ∈ Icc t b ∧ mfderiv (J I) R g z = 0 ∧ morseCriticalIndex (I := I) g z = 2 ∧
            IsLiftedMorseAttachingCircleClass (I := I) g o z w) ∧
          ∀ w : FundamentalGroup (g ⁻¹' Iic a) o, Relation.ReflTransGen (RelatorSlide S) 1 w := by
  obtain ⟨ε, hε, hSame⟩ := exists_larger_interval_with_same_finite_points (hFin.image f) (le_rfl : a ≤ a)
  let t := a + min (ε / 2) ((c - a) / 2)
  have hat : a < t := lt_add_of_pos_right _ (lt_min (half_pos hε) (half_pos (sub_pos.mpr hac)))
  have htc : t < c := by
    have h := min_le_right (ε / 2) ((c - a) / 2)
    dsimp [t]
    linarith
  have htb := htc.trans hcb
  have hReg (z : M) (hz : f z ∈ Icc a t) : mfderiv (J I) R f z ≠ 0 := by
    intro hZ
    have hEdge := min_le_left (ε / 2) ((c - a) / 2)
    have hWide : f z ∈ Icc (a - ε) (a + ε) := by
      exact ⟨by linarith [hz.1], hz.2.trans (by dsimp [t]; linarith)⟩
    have he := hSame ⟨⟨z, hZ, rfl⟩, hWide⟩
    exact hRa z (he.2.antisymm he.1) hZ
  let U := f ⁻¹' Iic b
  let : SimplyConnectedSpace U := hSC
  obtain ⟨y₀, hy₀⟩ := hPath.nonempty
  obtain ⟨y₁, hy₁⟩ := hHit
  let q₀ : U := ⟨y₀, hy₀.trans (hat.trans htb).le⟩
  let q₁ : U := ⟨y₁, hy₁.le⟩
  have hRange := isPreconnected_range (hf.continuous.comp (continuous_subtype_val : Continuous (Subtype.val : U → M)))
  have hMid : (a + t) / 2 ∈ Icc (f q₀.val) (f q₁.val) :=
    ⟨hy₀.trans (by linarith), by change _ ≤ f y₁; rw [hy₁]; linarith⟩
  obtain ⟨p₀, hp₀⟩ := hRange.Icc_subset (mem_range_self q₀) (mem_range_self q₁) hMid
  have hp : f p₀.val ∈ Ioo a t := by
    change f p₀.val = (a + t) / 2 at hp₀
    rw [hp₀]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨g, K, x, y, hg, hCg, hK, _, hEq, hFK, hGK, hax, hxy, hyt, hxC, hyC, hIx, hIy,
    hFinG, hInjG, hMorseG, hA, hT, hOnly, hBirth⟩ := exists_index_two_birth_with_trivial_traced_attaching_relation
      f hf hCompact hFin hInj hMorse hd hDim hReg hPath hp isOpen_univ (mem_univ _)
  have hOutside (z : M) (hz : t ≤ g z) : g =ᶠ[𝓝 z] f :=
    (hK.isClosed.isOpen_compl.eventually_mem (fun hk => (hGK hk).2.not_ge hz)).mono hEq
  have hSub (s : ℝ) (hs : s ∉ Ioo a t) : f ⁻¹' Iic s = g ⁻¹' Iic s := by
    ext z
    by_cases hz : z ∈ K
    · by_cases h : s ≤ a
      · exact iff_of_false (not_le_of_gt (h.trans_lt (hFK hz).1)) (not_le_of_gt (h.trans_lt (hGK hz).1))
      · have ht : t ≤ s := le_of_not_gt fun h' => hs ⟨lt_of_not_ge h, h'⟩
        exact iff_of_true ((hFK hz).2.le.trans ht) ((hGK hz).2.le.trans ht)
    · change f z ≤ s ↔ g z ≤ s
      rw [hEq hz]
  have hSCg : SimplyConnectedSpace (g ⁻¹' Iic b) := hSub b (fun h => htb.not_ge h.2.le) ▸ hSC
  have hPathT : IsPathConnected (f ⁻¹' Iic t) := isPathConnected_morse_sublevel_of_no_minima
    f hf hat (hCompact a t) hPath hd (fun z hz h => (hReg z ⟨hz.1.le, hz.2⟩ h).elim)
  have hGerm (z : M) (hz : t ≤ g z) : mfderiv (J I) R g z = mfderiv (J I) R f z :=
    mfderiv_toModel_eq_of_eventuallyEq (hOutside z hz)
  have hLater (z : M) (hz : g z ∈ Icc t b) (hzC : mfderiv (J I) R g z = 0) :
      2 ≤ morseCriticalIndex (I := I) g z := by
    have h₁ := (hOutside z hz.1).eq_of_nhds
    have h₂ := hGerm z hz.1
    have hEq' : g =ᶠ[𝓝 z] fun q => f q + 0 :=
      (hOutside z hz.1).mono fun q he => he.trans (add_zero (f q)).symm
    rw [morseCriticalIndex_eq_of_hessian_eq (centeredMorseHessian_eq_of_add_constant_germ (I := I) hEq')]
    exact hIdx z (h₁ ▸ (show g z ∈ Icc a b from ⟨hat.le.trans hz.1, hz.2⟩)) (h₂ ▸ hzC)
  have hRegularT (z : M) (hz : g z = t) : mfderiv (J I) R g z ≠ 0 := by
    have h₁ := (hOutside z hz.ge).eq_of_nhds
    rw [hGerm z hz.ge]
    exact hReg z ((h₁.symm.trans hz).symm ▸ ⟨hat.le, le_rfl⟩)
  have hRegularB (z : M) (hz : g z = b) : mfderiv (J I) R g z ≠ 0 := by
    have h₁ := (hOutside z (htb.le.trans hz.ge)).eq_of_nhds
    rw [hGerm z (htb.le.trans hz.ge)]
    exact hRb z (h₁.symm.trans hz)
  refine ⟨g, K, x, y, t, hg, hCg, hK, hEq, hFK, hGK, hax, hxy, hyt, htc, hxC, hyC, hIx, hIy,
    hOnly, hFinG, hInjG, hMorseG, hSub, fun o => ?_⟩
  obtain ⟨hIso, hAux⟩ := hBirth hat.le o
  exact ⟨hAux, exists_traced_normal_relations_from_later_morse_band g hg hCg hFinG hInjG hMorseG hd
    hat.le htb hRegularT hRegularB hLater (hT ▸ hPathT) hSCg o hIso⟩

end

end Uniruledness.AbelianCover
