import Uniruledness.AbelianCover.MorseCrossingNormalGenerators
import Uniruledness.AbelianCover.MorseSublevelPathConnected
import Uniruledness.AbelianCover.SuccessiveNormalGeneration
import Uniruledness.AbelianCover.UpperIndexOrderedMorseBandPSC

/-! Compose the attaching relations of a finite Morse
band after all index-zero and index-one crossings. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [LocallyPathConnectedSpace M]

private abbrev J (I : Type) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

omit [DecidableEq I] [LocallyPathConnectedSpace M] in

/-- A regular interval in a proper height with finitely many
critical points induces a bijection on sublevel fundamental groups. -/
theorem bijective_sublevel_map_of_finite_critical_set
    (f : M → ℝ) (hf : ContMDiff (J I) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFin : {x | mfderiv (J I) R f x = 0}.Finite)
    {a b : ℝ} (hab : a ≤ b) (hReg : ∀ x, f x ∈ Icc a b → mfderiv (J I) R f x ≠ 0)
    (o : f ⁻¹' Iic a) :
    Bijective (FundamentalGroup.map (heightSublevelInclusion f hab) o) := by
  obtain ⟨ε, hε, hSep⟩ := exists_larger_interval_with_same_finite_points (hFin.image f) hab
  have hWide (x : M) (hx : f x ∈ Icc (a - ε) (b + ε)) : mfderiv (J I) R f x ≠ 0 :=
    fun h => hReg x (hSep ⟨⟨x, h, rfl⟩, hx⟩) h
  exact fundamentalGroup_sublevelInclusion_bijective_of_regular_band f hf
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hab
    (hCompact (a - ε) (b + ε)) hWide o

/-- At the level just before its crossing, the image of
a lifted relation is the based attaching-circle class. -/
def IsLiftedMorseAttachingCircleClass (f : M → ℝ) {a : ℝ}
    (o : ↥(f ⁻¹' Iic a)) (p : M) (g : FundamentalGroup (f ⁻¹' Iic a) o) : Prop :=
  ∃ δ > 0, ∃ h : a ≤ f p - δ,
    IsMorseAttachingCircleClass (I := I) f p δ (heightSublevelInclusion f h o)
      (FundamentalGroup.map (heightSublevelInclusion f h) o g)

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 2500 in
set_option backward.isDefEq.respectTransparency false in
/-- In a compact Morse band with regular ends and no
critical index below two, the sublevel inclusion is
surjective on fundamental groups. Its kernel admits
at most one normal generator per index-two critical point,
with each relation traced to its attaching circle. -/
theorem morseBand_sublevel_inclusion_traced_normalGenerators
    (f : M → ℝ) (hf : ContMDiff (J I) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFin : {x | mfderiv (J I) R f x = 0}.Finite)
    (hInj : InjOn f {x | mfderiv (J I) R f x = 0})
    (hMorse : ∀ x, mfderiv (J I) R f x = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x) 0).det)
    {d : ℕ} (hDim : Fintype.card I = d + 1) {a b : ℝ} (hab : a < b)
    (hRa : ∀ x, f x = a → mfderiv (J I) R f x ≠ 0)
    (hRb : ∀ x, f x = b → mfderiv (J I) R f x ≠ 0)
    (hIdx : ∀ x, f x ∈ Icc a b → mfderiv (J I) R f x = 0 → 2 ≤ morseCriticalIndex (I := I) f x)
    (hPath : IsPathConnected (f ⁻¹' Iic a)) (o : f ⁻¹' Iic a) :
    let F := FundamentalGroup.map (heightSublevelInclusion f hab.le) o
    ∃ S : Set (FundamentalGroup (f ⁻¹' Iic a) o), S.Finite ∧ Surjective F ∧
      F.ker = Subgroup.normalClosure S ∧ S.ncard ≤
      {x | f x ∈ Icc a b ∧ mfderiv (J I) R f x = 0 ∧ morseCriticalIndex (I := I) f x = 2}.ncard ∧
      (∀ p, f p ∈ Icc a b → mfderiv (J I) R f p = 0 → morseCriticalIndex (I := I) f p = 2 →
        ∃ g ∈ S, IsLiftedMorseAttachingCircleClass (I := I) f o p g) ∧
      ∀ g ∈ S, ∃ p, f p ∈ Icc a b ∧ mfderiv (J I) R f p = 0 ∧ morseCriticalIndex (I := I) f p = 2 ∧
        IsLiftedMorseAttachingCircleClass (I := I) f o p g := by
  classical
  let C (a b : ℝ) := {x | f x ∈ Icc a b ∧ mfderiv (J I) R f x = 0}
  let T (a b : ℝ) := {x ∈ C a b | morseCriticalIndex (I := I) f x = 2}
  have hFC (a b : ℝ) : (C a b).Finite := hFin.subset fun _ hx => hx.2
  have hFT (a b : ℝ) : (T a b).Finite := (hFC a b).subset fun _ hx => hx.1
  have hInd (n : ℕ) : ∀ {a b : ℝ} (hab : a < b), (C a b).ncard = n →
      (∀ x, f x = a → mfderiv (J I) R f x ≠ 0) →
      (∀ x, f x = b → mfderiv (J I) R f x ≠ 0) →
      (∀ x, f x ∈ Icc a b → mfderiv (J I) R f x = 0 → 2 ≤ morseCriticalIndex (I := I) f x) →
      IsPathConnected (f ⁻¹' Iic a) →
      ∀ o : f ⁻¹' Iic a,
      let F := FundamentalGroup.map (heightSublevelInclusion f hab.le) o
      ∃ S : Set (FundamentalGroup (f ⁻¹' Iic a) o), S.Finite ∧ Surjective F ∧
        F.ker = Subgroup.normalClosure S ∧ S.ncard ≤ (T a b).ncard ∧
        (∀ p ∈ T a b, ∃ g ∈ S, IsLiftedMorseAttachingCircleClass (I := I) f o p g) ∧
        ∀ g ∈ S, ∃ p ∈ T a b, IsLiftedMorseAttachingCircleClass (I := I) f o p g := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b hab hn hRa hRb hIdx hPath o
      by_cases hEmpty : C a b = ∅
      · have hReg (x : M) (hx : f x ∈ Icc a b) : mfderiv (J I) R f x ≠ 0 :=
          fun he => notMem_empty x (hEmpty ▸ (show x ∈ C a b from ⟨hx, he⟩))
        have hMap := bijective_sublevel_map_of_finite_critical_set f hf hCompact hFin hab.le hReg o
        refine ⟨∅, finite_empty, hMap.2, ?_, by simp, ?_, by simp⟩
        · rw [Subgroup.normalClosure_empty]
          exact (MonoidHom.ker_eq_bot_iff _).mpr hMap.1
        · intro p hp
          exact (notMem_empty p (hEmpty ▸ hp.1)).elim
      have hNonempty := nonempty_iff_ne_empty.mpr hEmpty
      obtain ⟨p, hp, hMax⟩ := (hFC a b).isCompact.exists_isMaxOn hNonempty hf.continuous.continuousOn
      have hap : a < f p := hp.1.1.lt_of_ne (fun h => hRa p h.symm hp.2)
      have hpb : f p < b := hp.1.2.lt_of_ne (fun h => hRb p h hp.2)
      obtain ⟨δ, hδ, hIso⟩ := exists_closed_height_interval_isolating_morse_critical_point f p hp.2 hFin hInj
      let ε := min δ (min ((f p - a) / 2) ((b - f p) / 2))
      have hε : 0 < ε := lt_min hδ (lt_min (half_pos (sub_pos.mpr hap)) (half_pos (sub_pos.mpr hpb)))
      have hεδ : ε ≤ δ := min_le_left _ _
      have haε : a < f p - ε := by
        have he := (min_le_right δ _).trans (min_le_left ((f p - a) / 2) ((b - f p) / 2))
        change ε ≤ (f p - a) / 2 at he
        linarith
      have hεb : f p + ε < b := by
        have he := (min_le_right δ _).trans (min_le_right ((f p - a) / 2) ((b - f p) / 2))
        change ε ≤ (b - f p) / 2 at he
        linarith
      have hIso' (x : M) (hx : f x ∈ Icc (f p - ε) (f p + ε))
          (hCrit : mfderiv (J I) R f x = 0) : x = p :=
        hIso x (Icc_subset_Icc (by linarith) (by linarith) hx) hCrit
      have hPath' (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) ε) : IsPathConnected (f ⁻¹' Iic (f p - t)) := by
        have hAlt : a < f p - t := by linarith [ht.2]
        exact isPathConnected_morse_sublevel_of_no_minima f hf hAlt (hCompact a (f p - t)) hPath hDim
          (fun x hx hCrit => ⟨hMorse x hCrit, zero_lt_two.trans_le
            (hIdx x ⟨hx.1.le, hx.2.trans (by linarith [ht.1])⟩ hCrit)⟩)
      let q : f ⁻¹' Iic (f p - ε) := ⟨o.val, o.property.trans haε.le⟩
      obtain ⟨x, hx, y, hy, hxy, o', ho', S, hSurj, hKer, hTwo, hThree⟩ :=
        exists_morse_critical_crossing_normalGenerators_with_attaching_circle f hf hp.2 (hMorse p hp.2) (hIdx p hp.1 hp.2)
          hε (hCompact (f p - ε) (f p + ε)) hIso' hPath' q
      let l := f p - x
      let u := f p + y
      have hal : a < l := by dsimp [l]; linarith [hx.2]
      have hlu : l < u := by dsimp [l, u]; linarith [hx.1, hy.1]
      have hub : u < b := by dsimp [u]; linarith [hy.2]
      have hlp : l < f p := by dsimp [l]; linarith [hx.1]
      have hpu : f p < u := by dsimp [u]; linarith [hy.1]
      have hRegLeft (x₀ : M) (h : f x₀ = l) : mfderiv (J I) R f x₀ ≠ 0 := by
        intro he
        have hBand : f x₀ ∈ Icc (f p - ε) (f p + ε) := h.symm ▸
          ⟨by dsimp [l]; linarith [hx.2], by dsimp [l]; linarith [hx.1]⟩
        have hEq := hIso' x₀ hBand he
        exact hlp.ne (h.symm.trans (congrArg f hEq))
      have hRegRight (x₀ : M) (hBand : f x₀ ∈ Icc u b) : mfderiv (J I) R f x₀ ≠ 0 := by
        intro he
        have hP := hMax (show x₀ ∈ C a b from ⟨⟨(hal.trans hlu).le.trans hBand.1, hBand.2⟩, he⟩)
        exact (hpu.trans_le hBand.1).not_ge hP
      have hLess : (C a l).ncard < n := by
        rw [← hn]
        apply ncard_lt_ncard _ (hFC a b)
        have hSub : C a l ⊆ C a b :=
          fun w hw => ⟨⟨hw.1.1, hw.1.2.trans (hlu.trans hub).le⟩, hw.2⟩
        exact ssubset_iff_subset_ne.mpr ⟨hSub, fun he =>
          hlp.not_ge (show f p ≤ l from (show p ∈ C a l from he.symm ▸ hp).1.2)⟩
      have hIdxLeft (x₀ : M) (h : f x₀ ∈ Icc a l) (he : mfderiv (J I) R f x₀ = 0) :
          2 ≤ morseCriticalIndex (I := I) f x₀ := hIdx x₀ ⟨h.1, h.2.trans (hlu.trans hub).le⟩ he
      obtain ⟨S₀, hS₀, hs₀, hk₀, hc₀, hBefore, hOrigins⟩ := ih _ hLess hal rfl hRa hRegLeft hIdxLeft hPath o
      let j₀ := heightSublevelInclusion f hal.le
      let j₁ := heightSublevelInclusion f hlu.le
      let j₂ := heightSublevelInclusion f hub.le
      let F₀ := FundamentalGroup.map j₀ o
      let F₁ := FundamentalGroup.map j₁ (j₀ o)
      let F₂ := FundamentalGroup.map j₂ (j₁ (j₀ o))
      have hBase : o' = j₀ o := Subtype.ext ho'
      have hF₁ : Surjective F₁ ∧ F₁.ker = Subgroup.normalClosure (hBase ▸ S) := by
        have hxy' : hxy = hlu.le := Subsingleton.elim _ _
        subst hxy
        cases hBase
        exact ⟨hSurj, hKer⟩
      let S₁ := (hBase ▸ S : Set (FundamentalGroup (f ⁻¹' Iic l) (j₀ o)))
      have hLift (hIdxP : morseCriticalIndex (I := I) f p = 2) :
          ∃ q : FundamentalGroup (f ⁻¹' Iic a) o, F₀ '' {q} = S₁ ∧
            IsLiftedMorseAttachingCircleClass (I := I) f o p q := by
        have he : ∃ r, S₁ = {r} ∧ IsMorseAttachingCircleClass (I := I) f p x (j₀ o) r := by
          cases hBase
          exact hTwo hIdxP
        obtain ⟨r, hSet, hTrace⟩ := he
        obtain ⟨q, hq⟩ := hs₀ r
        refine ⟨q, by rw [image_singleton, hq, hSet], x, hx.1, hal.le, ?_⟩
        change IsMorseAttachingCircleClass (I := I) f p x (j₀ o) (F₀ q)
        rwa [hq]
      have hLift₀ (hIdxP : 3 ≤ morseCriticalIndex (I := I) f p) : S₁ = ∅ := by
        cases hBase
        exact hThree hIdxP
      have hF₂ : Bijective F₂ := bijective_sublevel_map_of_finite_critical_set f hf hCompact hFin hub.le hRegRight (j₁ (j₀ o))
      have hComp₀ : F₁.comp F₀ = FundamentalGroup.map (heightSublevelInclusion f (hal.le.trans hlu.le)) o :=
        fundamentalGroup_sublevelInclusion_comp f hal.le hlu.le o
      have hComp₁ : F₂.comp (FundamentalGroup.map (heightSublevelInclusion f (hal.le.trans hlu.le)) o) =
          FundamentalGroup.map (heightSublevelInclusion f hab.le) o :=
        fundamentalGroup_sublevelInclusion_comp f (hal.le.trans hlu.le) hub.le o
      have hComp : (F₂.comp (F₁.comp F₀)) = FundamentalGroup.map (heightSublevelInclusion f hab.le) o :=
        (congrArg (fun q => F₂.comp q) hComp₀).trans hComp₁
      have hMake (Q : Set (FundamentalGroup (f ⁻¹' Iic a) o)) (he : F₀ '' Q = S₁) :
          Surjective (FundamentalGroup.map (heightSublevelInclusion f hab.le) o) ∧
          (FundamentalGroup.map (heightSublevelInclusion f hab.le) o).ker = Subgroup.normalClosure (S₀ ∪ Q) := by
        constructor
        · rw [← hComp]
          exact hF₂.2.comp (hF₁.1.comp hs₀)
        · rw [← hComp]
          refine (MonoidHom.ker_comp_of_injective (F₁.comp F₀) F₂ hF₂.1).trans ?_
          apply ker_comp_eq_normalClosure_union_of_surjective _ _ hs₀ _ _ hk₀
          rw [he]
          exact hF₁.2
      have hSubT : T a l ⊆ T a b := fun w hw =>
        ⟨⟨⟨hw.1.1.1, hw.1.1.2.trans (hlu.trans hub).le⟩, hw.1.2⟩, hw.2⟩
      have hEarlier (z : M) (hz : z ∈ T a b) : z ∈ T a l ∨ z = p := by
        by_cases he : f z ≤ l
        · exact Or.inl ⟨⟨⟨hz.1.1.1, he⟩, hz.1.2⟩, hz.2⟩
        · apply Or.inr
          have hUpper : f z ≤ f p := hMax hz.1
          apply hIso' z ⟨?_, hUpper.trans (le_add_of_nonneg_right hε.le)⟩ hz.1.2
          have hl : f p - ε ≤ l := by dsimp [l]; linarith [hx.2]
          exact hl.trans (le_of_not_ge he)
      by_cases hTwoP : morseCriticalIndex (I := I) f p = 2
      · obtain ⟨q, heQ, hQ⟩ := hLift hTwoP
        have hPNot : p ∉ T a l := fun hp₀ => hlp.not_ge hp₀.1.1.2
        have hInc : insert p (T a l) ⊆ T a b :=
          insert_subset_iff.mpr ⟨⟨hp, hTwoP⟩, hSubT⟩
        have hCount := ncard_le_ncard hInc (hFT a b)
        rw [ncard_insert_of_notMem hPNot (hFT a l)] at hCount
        have hBound : (S₀ ∪ {q}).ncard ≤ (T a b).ncard :=
          (ncard_union_le _ _).trans ((Nat.add_le_add hc₀ (by simp)).trans hCount)
        have hMaps := hMake {q} heQ
        refine ⟨S₀ ∪ {q}, hS₀.union (finite_singleton q), hMaps.1, hMaps.2, hBound, ?_, ?_⟩
        · intro z hz
          rcases hEarlier z hz with he | he
          · obtain ⟨g, hg, hTrace⟩ := hBefore z he
            exact ⟨g, Or.inl hg, hTrace⟩
          · rw [he]
            exact ⟨q, Or.inr (mem_singleton q), hQ⟩
        · rintro g (hg | hg)
          · obtain ⟨z, hz, hTrace⟩ := hOrigins g hg
            exact ⟨z, hSubT hz, hTrace⟩
          · have hgq : g = q := mem_singleton_iff.mp hg
            exact ⟨p, ⟨hp, hTwoP⟩, hgq.symm ▸ hQ⟩
      · have he : F₀ '' (∅ : Set (FundamentalGroup (f ⁻¹' Iic a) o)) = S₁ := by
          rw [image_empty, hLift₀ (by have ht := hIdx p hp.1 hp.2; omega)]
        have hMaps := hMake ∅ he
        rw [union_empty] at hMaps
        refine ⟨S₀, hS₀, hMaps.1, hMaps.2, hc₀.trans (ncard_le_ncard hSubT (hFT a b)), ?_, ?_⟩
        · intro z hz
          rcases hEarlier z hz with h | rfl
          · exact hBefore z h
          · exact (hTwoP hz.2).elim
        · intro g hg
          obtain ⟨z, hz, hTrace⟩ := hOrigins g hg
          exact ⟨z, hSubT hz, hTrace⟩
  obtain ⟨S, hS, hSurj, hKer, hCount, hTrace, hOrigins⟩ := hInd _ hab rfl hRa hRb hIdx hPath o
  exact ⟨S, hS, hSurj, hKer, by simpa only [T, C, mem_ofPred_eq, and_assoc] using hCount,
    fun p hp hCrit hTwo => hTrace p ⟨⟨hp, hCrit⟩, hTwo⟩,
    fun g hg => let ⟨p, hp, he⟩ := hOrigins g hg; ⟨p, hp.1.1, hp.1.2, hp.2, he⟩⟩

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 2500 in
set_option backward.isDefEq.respectTransparency false in
/-- In a compact Morse band with regular ends and no
critical index below two, the sublevel inclusion is
surjective on fundamental groups. Its kernel admits
at most one normal generator per index-two critical point. -/
theorem morseBand_sublevel_inclusion_normalGenerators
    (f : M → ℝ) (hf : ContMDiff (J I) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFin : {x | mfderiv (J I) R f x = 0}.Finite)
    (hInj : InjOn f {x | mfderiv (J I) R f x = 0})
    (hMorse : ∀ x, mfderiv (J I) R f x = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x) 0).det)
    {d : ℕ} (hDim : Fintype.card I = d + 1) {a b : ℝ} (hab : a < b)
    (hRa : ∀ x, f x = a → mfderiv (J I) R f x ≠ 0)
    (hRb : ∀ x, f x = b → mfderiv (J I) R f x ≠ 0)
    (hIdx : ∀ x, f x ∈ Icc a b → mfderiv (J I) R f x = 0 → 2 ≤ morseCriticalIndex (I := I) f x)
    (hPath : IsPathConnected (f ⁻¹' Iic a)) (o : f ⁻¹' Iic a) :
    let F := FundamentalGroup.map (heightSublevelInclusion f hab.le) o
    ∃ S : Set (FundamentalGroup (f ⁻¹' Iic a) o), S.Finite ∧ Surjective F ∧
      F.ker = Subgroup.normalClosure S ∧ S.ncard ≤
      {x | f x ∈ Icc a b ∧ mfderiv (J I) R f x = 0 ∧ morseCriticalIndex (I := I) f x = 2}.ncard := by
  obtain ⟨S, hS, hSurj, hKer, hCount, _, _⟩ :=
    morseBand_sublevel_inclusion_traced_normalGenerators f hf hCompact hFin hInj hMorse hDim
      hab hRa hRb hIdx hPath o
  exact ⟨S, hS, hSurj, hKer, hCount⟩

end

end Uniruledness.AbelianCover
