import Uniruledness.AbelianCover.MorseBandNormalGenerators
import Uniruledness.AbelianCover.MorseBirthWithPrescribedIndices

/-! A birth of indices two and three inside a regular band gives
the trivial attaching relation on the original lower sublevel. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [LocallyPathConnectedSpace M]

private abbrev J (I : Type) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

omit [Fintype I] [DecidableEq I] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [LocallyPathConnectedSpace M] in
private theorem fundamentalGroup_subtype_inclusions_injective_congr
    {A B A' B' : Set M} (hA : A = A') (hB : B = B')
    (f : C(A, B)) (g : C(A', B')) (hF : ∀ x, (f x).val = x.val) (hG : ∀ x, (g x).val = x.val)
    (hf : ∀ x, Injective (FundamentalGroup.map f x)) (x : A') :
    Injective (FundamentalGroup.map g x) := by
  subst A'
  subst B'
  have he : g = f := ContinuousMap.ext fun y => Subtype.ext ((hG y).trans (hF y).symm)
  exact he.symm ▸ hf x

set_option maxHeartbeats 10000000 in
/-- When both endpoint sublevels agree with those of a regular
band, the actual lifted relation at each index-two crossing is one. -/
theorem exists_trivial_traced_attaching_relation_of_unchanged_sublevels
    (f g : M → ℝ) (hf : ContMDiff (J I) R ∞ f) (hg : ContMDiff (J I) R ∞ g)
    (hCf : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u)) (hCg : ∀ l u : ℝ, IsCompact (g ⁻¹' Icc l u))
    (hFf : {x | mfderiv (J I) R f x = 0}.Finite)
    (hFg : {x | mfderiv (J I) R g x = 0}.Finite)
    (hInj : InjOn g {x | mfderiv (J I) R g x = 0})
    (hMorse : ∀ x, mfderiv (J I) R g x = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g x) 0).det)
    {d : ℕ} (hDim : Fintype.card I = d + 1) {a b : ℝ} (hab : a < b)
    (hReg : ∀ x, f x ∈ Icc a b → mfderiv (J I) R f x ≠ 0)
    (hRa : ∀ x, g x = a → mfderiv (J I) R g x ≠ 0)
    (hRb : ∀ x, g x = b → mfderiv (J I) R g x ≠ 0)
    (hIdx : ∀ x, g x ∈ Icc a b → mfderiv (J I) R g x = 0 → 2 ≤ morseCriticalIndex (I := I) g x)
    (hA : f ⁻¹' Iic a = g ⁻¹' Iic a) (hB : f ⁻¹' Iic b = g ⁻¹' Iic b)
    (hPath : IsPathConnected (g ⁻¹' Iic a)) (o : g ⁻¹' Iic a)
    (x : M) (hx : g x ∈ Icc a b) (hxCrit : mfderiv (J I) R g x = 0)
    (hxIndex : morseCriticalIndex (I := I) g x = 2) :
    IsLiftedMorseAttachingCircleClass (I := I) g o x 1 := by
  let F := FundamentalGroup.map (heightSublevelInclusion g hab.le) o
  have hF : Injective F := fundamentalGroup_subtype_inclusions_injective_congr hA hB
    (heightSublevelInclusion f hab.le) (heightSublevelInclusion g hab.le) (fun _ => rfl) (fun _ => rfl)
    (fun p => (bijective_sublevel_map_of_finite_critical_set f hf hCf hFf hab.le hReg p).1) o
  obtain ⟨S, _, _, hKer, _, hEach, _⟩ := morseBand_sublevel_inclusion_traced_normalGenerators
    g hg hCg hFg hInj hMorse hDim hab hRa hRb hIdx hPath o
  obtain ⟨z, hz, hZ⟩ := hEach x hx hxCrit hxIndex
  have hMem : z ∈ F.ker := hKer.symm ▸ Subgroup.subset_normalClosure hz
  have hOne : z = 1 := hF ((MonoidHom.mem_ker.mp hMem).trans (map_one F).symm)
  exact hOne ▸ hZ

set_option maxHeartbeats 10000000 in
/-- Insert an auxiliary index-two and index-three pair in a compact
regular band. The lower critical point has a traced trivial attaching
class at every basepoint of the lower sublevel. -/
theorem exists_index_two_birth_with_trivial_traced_attaching_relation
    (f : M → ℝ) (hf : ContMDiff (J I) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFin : {x | mfderiv (J I) R f x = 0}.Finite)
    (hInj : InjOn f {x | mfderiv (J I) R f x = 0})
    (hMorse : ∀ x, mfderiv (J I) R f x = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x) 0).det)
    {d : ℕ} (hd : Fintype.card I = d + 1) (hDim : 2 ≤ d)
    {a b : ℝ} (hReg : ∀ x, f x ∈ Icc a b → mfderiv (J I) R f x ≠ 0)
    (hPath : IsPathConnected (f ⁻¹' Iic a))
    {p : M} (hp : f p ∈ Ioo a b) {O : Set M} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ (g : M → ℝ) (K : Set M) (x y : M),
      ContMDiff (J I) R ∞ g ∧ (∀ l u : ℝ, IsCompact (g ⁻¹' Icc l u)) ∧
      IsCompact K ∧ K ⊆ O ∧ EqOn g f Kᶜ ∧ MapsTo f K (Ioo a b) ∧ MapsTo g K (Ioo a b) ∧
      a < g x ∧ g x < g y ∧ g y < b ∧
      mfderiv (J I) R g x = 0 ∧ mfderiv (J I) R g y = 0 ∧
      morseCriticalIndex (I := I) g x = 2 ∧ morseCriticalIndex (I := I) g y = 3 ∧
      {z | mfderiv (J I) R g z = 0}.Finite ∧ InjOn g {z | mfderiv (J I) R g z = 0} ∧
      (∀ z, mfderiv (J I) R g z = 0 →
        IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g z) 0).det) ∧
      (f ⁻¹' Iic a = g ⁻¹' Iic a) ∧ (f ⁻¹' Iic b = g ⁻¹' Iic b) ∧
      (∀ z, g z ∈ Icc a b → mfderiv (J I) R g z = 0 → z = x ∨ z = y) ∧
      ∀ (h : a ≤ b) (o : g ⁻¹' Iic a),
        Bijective (FundamentalGroup.map (heightSublevelInclusion g h) o) ∧
        IsLiftedMorseAttachingCircleClass (I := I) g o x 1 := by
  have hDim' : Fintype.card I = (2 + (d - 2)) + 1 := by omega
  obtain ⟨g, K, x, y, hg, hCg, hK, hKO, hEq, hFK, hGK, hax, hxy, hyb, hCrit,
    hMx, hMy, hIx, hIy⟩ := exists_morse_birth_of_prescribed_index_at_regular_point
      f hf hCompact (hReg p (Ioo_subset_Icc_self hp)) hO hpO hp hDim'
  have hab := hp.1.trans hp.2
  have hCases (z : M) (hz : mfderiv (J I) R g z = 0) : mfderiv (J I) R f z = 0 ∨ z = x ∨ z = y := by
    have he : z ∈ {z | mfderiv (J I) R g z = 0} := hz
    rw [hCrit] at he
    exact he
  have hF (z : M) (hz : mfderiv (J I) R f z = 0) : g =ᶠ[𝓝 z] f := by
    have hzK : z ∉ K := fun h => hReg z (Ioo_subset_Icc_self (hFK h)) hz
    exact (hK.isClosed.isOpen_compl.eventually_mem hzK).mono hEq
  have hOut (z : M) (hz : mfderiv (J I) R f z = 0) : g z ∉ Icc a b :=
    fun h => hReg z ((hF z hz).eq_of_nhds ▸ h) hz
  have hxC : mfderiv (J I) R g x = 0 := by
    change x ∈ {z | mfderiv (J I) R g z = 0}
    rw [hCrit]
    exact Or.inr (Or.inl rfl)
  have hyC : mfderiv (J I) R g y = 0 := by
    change y ∈ {z | mfderiv (J I) R g z = 0}
    rw [hCrit]
    exact Or.inr (Or.inr rfl)
  have hFin' : {z | mfderiv (J I) R g z = 0}.Finite := by
    rw [hCrit]
    exact hFin.union (finite_singleton y |>.insert x)
  have hxBand : g x ∈ Icc a b := ⟨hax.le, hxy.le.trans hyb.le⟩
  have hyBand : g y ∈ Icc a b := ⟨hax.le.trans hxy.le, hyb.le⟩
  have hInj' : InjOn g {z | mfderiv (J I) R g z = 0} := by
    intro z hz w hw he
    rcases hCases z hz with hz | rfl | rfl <;> rcases hCases w hw with hw | rfl | rfl
    · exact hInj hz hw ((hF z hz).eq_of_nhds.symm.trans (he.trans (hF w hw).eq_of_nhds))
    · exact (hOut z hz (he.symm ▸ hxBand)).elim
    · exact (hOut z hz (he.symm ▸ hyBand)).elim
    · exact (hOut w hw (he ▸ hxBand)).elim
    · rfl
    · exact (hxy.ne he).elim
    · exact (hOut w hw (he ▸ hyBand)).elim
    · exact (hxy.ne he.symm).elim
    · rfl
  have hMorse' (z : M) (hz : mfderiv (J I) R g z = 0) :
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g z) 0).det := by
    rcases hCases z hz with hOld | rfl | rfl
    · have hGerm : g =ᶠ[𝓝 z] fun q => f q + 0 :=
        (hF z hOld).mono fun q hq => hq.trans (add_zero (f q)).symm
      rw [centeredMorseHessian_eq_of_add_constant_germ (I := I) hGerm]
      exact hMorse z hOld
    · exact hMx
    · exact hMy
  have hA : f ⁻¹' Iic a = g ⁻¹' Iic a := by
    ext z
    by_cases hz : z ∈ K
    · exact iff_of_false (not_le_of_gt (hFK hz).1) (not_le_of_gt (hGK hz).1)
    · change f z ≤ a ↔ g z ≤ a
      rw [hEq hz]
  have hB : f ⁻¹' Iic b = g ⁻¹' Iic b := by
    ext z
    by_cases hz : z ∈ K
    · exact iff_of_true (hFK hz).2.le (hGK hz).2.le
    · change f z ≤ b ↔ g z ≤ b
      rw [hEq hz]
  have hRa (z : M) (hz : g z = a) : mfderiv (J I) R g z ≠ 0 := by
    intro hzC
    rcases hCases z hzC with hOld | rfl | rfl
    · exact hOut z hOld (hz.symm ▸ ⟨le_rfl, hab.le⟩)
    · exact hax.ne hz.symm
    · exact (hax.trans hxy).ne hz.symm
  have hRb (z : M) (hz : g z = b) : mfderiv (J I) R g z ≠ 0 := by
    intro hzC
    rcases hCases z hzC with hOld | rfl | rfl
    · exact hOut z hOld (hz.symm ▸ ⟨hab.le, le_rfl⟩)
    · exact (hxy.trans hyb).ne hz
    · exact hyb.ne hz
  have hIdx (z : M) (hz : g z ∈ Icc a b) (hzC : mfderiv (J I) R g z = 0) :
      2 ≤ morseCriticalIndex (I := I) g z := by
    rcases hCases z hzC with hOld | rfl | rfl
    · exact (hOut z hOld hz).elim
    · rw [hIx]
    · rw [hIy]; decide
  refine ⟨g, K, x, y, hg, hCg, hK, hKO, hEq, hFK, hGK, hax, hxy, hyb, hxC, hyC, hIx, hIy,
    hFin', hInj', hMorse', hA, hB, ?_, fun h o => ⟨?_, ?_⟩⟩
  · intro z hz hzC
    exact (hCases z hzC).resolve_left (fun hOld => hOut z hOld hz)
  · obtain ⟨_, _, hSurj, _, _, _, _⟩ := morseBand_sublevel_inclusion_traced_normalGenerators
      g hg hCg hFin' hInj' hMorse' hd hab hRa hRb hIdx (hA ▸ hPath) o
    have hMap := fundamentalGroup_subtype_inclusions_injective_congr hA hB
      (heightSublevelInclusion f hab.le) (heightSublevelInclusion g h) (fun _ => rfl) (fun _ => rfl)
      (fun p => (bijective_sublevel_map_of_finite_critical_set f hf hCompact hFin hab.le hReg p).1) o
    exact ⟨hMap, hSurj⟩
  · exact exists_trivial_traced_attaching_relation_of_unchanged_sublevels f g hf hg hCompact hCg
      hFin hFin' hInj' hMorse' hd hab hReg hRa hRb hIdx hA hB (hA ▸ hPath) o x hxBand hxC hIx

end

end Uniruledness.AbelianCover
