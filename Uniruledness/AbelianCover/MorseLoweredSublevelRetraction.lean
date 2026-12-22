import Uniruledness.AbelianCover.MorseChartLowering

/-! The lowered sublevel retracts onto the original lower
sublevel together with the negative disk of the Morse chart. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped unitInterval

noncomputable section

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {M : Type} [TopologicalSpace M] [T2Space M]

/-- The negative disk at an offset from the original
critical height, embedded by the inverse coordinate chart. -/
def morseChartNegativeDisk (c : OpenPartialHomeomorph M (E × V)) (a : ℝ) : Set M :=
  c.symm '' {z | ‖z.1‖ ^ 2 ≤ a ∧ z.2 = 0}

set_option maxHeartbeats 9500000 in
/-- In the modified lower sublevel, contract positive chart
coordinates without changing the original lower sublevel or
the negative disk. Outside the chart, the homotopy is fixed. -/
theorem exists_morseLoweredSublevel_deformation_retraction
    (f : M → ℝ) (c : OpenPartialHomeomorph M (E × V)) (h : ℝ)
    (hQ : ∀ x ∈ c.source, f x = h + quadraticMorseFunction (c x))
    {r a : ℝ} (ha : a ≤ r) (hr : {z | morseSublevelRadiusSq z ≤ r} ⊆ c.target)
    {μ : ℝ → ℝ} (hμ : Differentiable ℝ μ) (hμ₀ : ∀ s, 0 ≤ μ s)
    (hSupp : ∀ s, r ≤ s → μ s = 0) (hμ' : ∀ s, -1 < deriv μ s ∧ deriv μ s ≤ 0)
    (hLower : a ≤ μ 0) :
    let g := morseChartLoweredHeight f c μ
    let G := g ⁻¹' Iic (h - a)
    let K := f ⁻¹' Iic (h - a) ∪ morseChartNegativeDisk c a
    ∃ hKG : K ⊆ G,
      let j : C(K, G) := ⟨fun x => ⟨x.val, hKG x.property⟩, continuous_subtype_val.subtype_mk _⟩
      ∃ s : C(G, K), (ContinuousMap.id G).HomotopicRel (j.comp s) (Subtype.val ⁻¹' K) := by
  classical
  let g := morseChartLoweredHeight f c μ
  let G := g ⁻¹' Iic (h - a)
  let L := f ⁻¹' Iic (h - a)
  let K := L ∪ morseChartNegativeDisk c a
  let D := morseChartLoweringDisk c r
  have hD : IsClosed D := (isCompact_morseChartLoweringDisk c hr).isClosed
  have hDst : D ⊆ c.source := morseChartLoweringDisk_subset_source c hr
  have hAntitone : Antitone μ := antitone_of_deriv_nonpos hμ fun s => (hμ' s).2
  have hg (x : M) (hx : x ∈ c.source) : g x = h + loweredQuadraticMorse μ (c x) := by
    simp only [g, morseChartLoweredHeight, ite_eq_left hx, hQ x hx, loweredQuadraticMorse]
    ring
  have hGle (x : M) : g x ≤ f x := by
    by_cases hx : x ∈ c.source
    · simp only [g, morseChartLoweredHeight, ite_eq_left hx]
      exact sub_le_self _ (hμ₀ _)
    · simp [g, morseChartLoweredHeight, hx]
  have hOutside (x : M) (hx : x ∉ D) : g x = f x := by
    by_cases hs : x ∈ c.source
    · have hr' : r ≤ morseSublevelRadiusSq (c x) :=
        le_of_not_ge fun he => hx ⟨c x, he, c.left_inv hs⟩
      simp [g, morseChartLoweredHeight, hs, hSupp _ hr']
    · simp [g, morseChartLoweredHeight, hs]
  have hOutsideLower (x : G) (hx : x.val ∉ D) : x.val ∈ L := by
    change f x.val ≤ h - a
    rw [← hOutside x.val hx]
    exact x.property
  have hDiskTarget (z : E × V) (hz : ‖z.1‖ ^ 2 ≤ a ∧ z.2 = 0) : z ∈ c.target := by
    apply hr
    change morseSublevelRadiusSq z ≤ r
    simpa [morseSublevelRadiusSq, hz.2] using hz.1.trans ha
  have hKG : K ⊆ G := by
    rintro x (hx | ⟨z, hz, rfl⟩)
    · exact (hGle x).trans hx
    · have hT := hDiskTarget z hz
      change g (c.symm z) ≤ h - a
      rw [hg _ (c.map_target hT), c.right_inv hT]
      have he : loweredQuadraticMorse μ z ≤ -a := by
        rw [← Prod.mk.eta (p := z), hz.2]
        exact loweredQuadraticMorse_negative_axis_le hμ (fun s => (hμ' s).1) hLower z.1
      linarith
  obtain ⟨H, hH₀, hH₁, hFix, hNeg, hPos⟩ := exists_quadraticMorseLowerCore_homotopy
    (E := E) (V := V) a
  have hLowerChart (x : M) (hx : x ∈ c.source) (hL : x ∈ L) :
      c x ∈ quadraticMorseLowerCore a := by
    left
    change f x ≤ h - a at hL
    rw [hQ x hx] at hL
    change quadraticMorseFunction (c x) ≤ -a
    linarith
  have hKChart (x : M) (hx : x ∈ c.source) (hK : x ∈ K) :
      c x ∈ quadraticMorseLowerCore a := by
    rcases hK with hL | ⟨z, hz, rfl⟩
    · exact hLowerChart x hx hL
    · rw [c.right_inv (hDiskTarget z hz)]
      exact Or.inr hz
  have hStay (t : I) (x : G) (hx : x.val ∈ c.source) : H (t, c x.val) ∈ c.target := by
    by_cases hR : morseSublevelRadiusSq (c x.val) ≤ r
    · apply hr
      have hSq := pow_le_pow_left₀ (norm_nonneg _) (hPos t (c x.val)) 2
      change morseSublevelRadiusSq (H (t, c x.val)) ≤ r
      unfold morseSublevelRadiusSq at hR ⊢
      rw [hNeg t (c x.val)]
      linarith
    · have hOut : x.val ∉ D := by
        rintro ⟨z, hz, he⟩
        have hT := hr hz
        rw [← he, c.right_inv hT] at hR
        exact hR hz
      have hL : x.val ∈ L := hOutsideLower x hOut
      rw [hFix t _ (hLowerChart x.val hx hL)]
      exact c.map_source hx
  let W (q : I × G) : M :=
    if q.2.val ∈ c.source then c.symm (H (q.1, c q.2.val)) else q.2.val
  have hFixed (t : I) (x : G) (hx : x.val ∈ K) : W (t, x) = x.val := by
    by_cases hs : x.val ∈ c.source
    · rw [show W (t, x) = c.symm (H (t, c x.val)) from ite_eq_left hs,
        hFix t _ (hKChart x.val hs hx), c.left_inv hs]
    · exact ite_eq_right hs
  let U : Set (I × G) := (Subtype.val ∘ Prod.snd) ⁻¹' c.source
  let V' : Set (I × G) := (Subtype.val ∘ Prod.snd) ⁻¹' Dᶜ
  have hU : IsOpen U := c.open_source.preimage (continuous_subtype_val.comp continuous_snd)
  have hV' : IsOpen V' := hD.isOpen_compl.preimage (continuous_subtype_val.comp continuous_snd)
  have hWU : ContinuousOn W U := by
    have hCoord : ContinuousOn (fun q : I × G => c q.2.val) U :=
      c.continuousOn.comp (continuous_subtype_val.comp continuous_snd).continuousOn (fun _ hx => hx)
    have hLocal : ContinuousOn (fun q : I × G => H (q.1, c q.2.val)) U :=
      H.continuous.comp_continuousOn (continuous_fst.continuousOn.prodMk hCoord)
    exact (c.continuousOn_symm.comp hLocal (fun q hq => hStay q.1 q.2 hq)).congr
      (fun q hq => (show W q = c.symm (H (q.1, c q.2.val)) from ite_eq_left hq))
  have hWV : ContinuousOn W V' :=
    (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun q hq =>
      hFixed q.1 q.2 (Or.inl (hOutsideLower q.2 hq))
  have hUV : U ∪ V' = univ := by
    apply eq_univ_of_forall
    intro q
    by_cases hq : q.2.val ∈ D
    · exact Or.inl (hDst hq)
    · exact Or.inr hq
  have hW : Continuous W := continuousOn_univ.mp (hUV ▸ hWU.union_of_isOpen hWV hU hV')
  have hIn (t : I) (x : G) : W (t, x) ∈ G := by
    by_cases hx : x.val ∈ c.source
    · have hT := hStay t x hx
      change g (W (t, x)) ≤ h - a
      rw [show W (t, x) = c.symm (H (t, c x.val)) from ite_eq_left hx,
        hg _ (c.map_target hT), c.right_inv hT]
      have hLe := loweredQuadraticMorse_le_of_positive_norm_le hAntitone
        (hNeg t (c x.val)) (hPos t (c x.val))
      have hX : g x.val ≤ h - a := x.property
      rw [hg _ hx] at hX
      linarith
    · rw [show W (t, x) = x.val from ite_eq_right hx]
      exact x.property
  have hEnd (x : G) : W (1, x) ∈ K := by
    by_cases hx : x.val ∈ c.source
    · have hT := hStay 1 x hx
      rw [show W (1, x) = c.symm (H (1, c x.val)) from ite_eq_left hx]
      rcases hH₁ (c x.val) with hl | hDisk
      · left
        change f (c.symm (H (1, c x.val))) ≤ h - a
        rw [hQ _ (c.map_target hT), c.right_inv hT]
        change quadraticMorseFunction (H (1, c x.val)) ≤ -a at hl
        linarith
      · exact Or.inr ⟨_, hDisk, rfl⟩
    · rw [show W (1, x) = x.val from ite_eq_right hx]
      exact Or.inl (hOutsideLower x (fun h => hx (hDst h)))
  let s : C(G, K) := ⟨fun x => ⟨W (1, x), hEnd x⟩,
    (hW.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let T : C(I × G, G) := ⟨fun q => ⟨W q, hIn q.1 q.2⟩, hW.subtype_mk _⟩
  refine ⟨hKG, s, ⟨{ toHomotopy := ⟨T, ?_, fun _ => rfl⟩,
                        prop' := fun t x hx => Subtype.ext (hFixed t x hx) }⟩⟩
  intro x
  apply Subtype.ext
  by_cases hx : x.val ∈ c.source
  · change W (0, x) = x.val
    rw [show W (0, x) = c.symm (H (0, c x.val)) from ite_eq_left hx, hH₀, c.left_inv hx]
  · exact ite_eq_right hx

end

end Uniruledness.AbelianCover
