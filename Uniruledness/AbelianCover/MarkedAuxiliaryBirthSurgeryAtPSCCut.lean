import Uniruledness.AbelianCover.MorseBirthAtPSCCut
import Uniruledness.AbelianCover.FiniteIndexTwoMarkedLevelSurgery
import Uniruledness.AbelianCover.HeightChangeAtRegularLevels

/-! The auxiliary index-two/index-three birth at a PSC level
has an exact marked first framed circle surgery. Its intermediate
mark inherits PSC from the upper band. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := J ℝ

variable {I M : Type} [Fintype I] [DecidableEq I] [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M]
  [T2Space M] [NormalSpace M] [SigmaCompactSpace M]

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Insert the auxiliary pair in a regular height window and identify
its isolated index-two crossing with an exact framed circle surgery
on the marked original lower level. The marked middle level is PSC,
and the upper part of the birth contains only the index-three point. -/
theorem exists_marked_auxiliary_birth_surgery_at_psc_cut
    (f : M → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFin : {x | mfderiv (J (I → ℝ)) R f x = 0}.Finite)
    (hInj : InjOn f {x | mfderiv (J (I → ℝ)) R f x = 0})
    (hMorse : ∀ x, mfderiv (J (I → ℝ)) R f x = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x) 0).det)
    {l u c : ℝ} (hc : c ∈ Ioo l u)
    (hRegular : ∀ x, f x ∈ Icc l u → mfderiv (J (I → ℝ)) R f x ≠ 0)
    {p : M} (hp : f p = c) {O : Set M} (hO : IsOpen O) (hpO : p ∈ O)
    (hDim : Fintype.card I = 7)
    (A : RegularLevelAtlas (I := I) (-f) (-c) 6) (hPSC : A.HasPositiveScalarCurvature) :
    ∃ (g : M → ℝ) (K : Set M) (x y : M) (c' : ℝ)
      (B : RegularLevelAtlas (I := I) g c' 6),
      ContMDiff (J (I → ℝ)) R ∞ g ∧ (∀ a b, IsCompact (g ⁻¹' Icc a b)) ∧
      IsCompact K ∧ K ⊆ O ∧ EqOn g f Kᶜ ∧ MapsTo f K (Ioo l u) ∧ MapsTo g K (Ioo l u) ∧
      l < g x ∧ g x < c' ∧ c' < g y ∧ g y < u ∧
      mfderiv (J (I → ℝ)) R g x = 0 ∧ mfderiv (J (I → ℝ)) R g y = 0 ∧
      morseCriticalIndex (I := I) g x = 2 ∧ morseCriticalIndex (I := I) g y = 3 ∧
      {z | mfderiv (J (I → ℝ)) R g z = 0}.Finite ∧ InjOn g {z | mfderiv (J (I → ℝ)) R g z = 0} ∧
      (∀ z, mfderiv (J (I → ℝ)) R g z = 0 →
        IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g z) 0).det) ∧
      (∀ z, g z ∈ Icc l u → mfderiv (J (I → ℝ)) R g z = 0 → z = x ∨ z = y) ∧
      (∀ z, g z = c' → mfderiv (J (I → ℝ)) R g z ≠ 0) ∧
      (∀ z, f z = l ↔ g z = l) ∧ (∀ z, f z = u ↔ g z = u) ∧
      B.HasPositiveScalarCurvature ∧
      ∀ A₀ : RegularLevelAtlas (I := I) g l 6,
        HasFramedCircleFamilySurgeryBetweenMarkedLevels (ι := Unit) g l c' A₀ B := by
  obtain ⟨g, K, x, y, c', Bneg, hg, hCg, hK, hKO, hEq, hFK, hGK, hc',
    hlx, hxc, hcy, hyu, hRC, hPSC', hCrit, hGerm, hMx, hMy, hIx, hIy⟩ :=
    exists_psc_cut_between_new_index_two_and_three f hf hCompact hc hRegular hp hO hpO
      (by decide : 3 ≤ 6) hDim A hPSC
  have hCases (z : M) (hz : mfderiv (J (I → ℝ)) R g z = 0) :
      mfderiv (J (I → ℝ)) R f z = 0 ∨ z = x ∨ z = y := by
    have he : z ∈ {z | mfderiv (J (I → ℝ)) R g z = 0} := hz
    rw [hCrit] at he
    exact he
  have hOut (z : M) (hz : mfderiv (J (I → ℝ)) R f z = 0) : g z ∉ Icc l u :=
    fun h => hRegular z ((hGerm z hz).eq_of_nhds ▸ h) hz
  have hxCrit : mfderiv (J (I → ℝ)) R g x = 0 := by
    change x ∈ {z | mfderiv (J (I → ℝ)) R g z = 0}
    rw [hCrit]
    exact Or.inr (Or.inl rfl)
  have hyCrit : mfderiv (J (I → ℝ)) R g y = 0 := by
    change y ∈ {z | mfderiv (J (I → ℝ)) R g z = 0}
    rw [hCrit]
    exact Or.inr (Or.inr rfl)
  have hOnly (z : M) (hz : g z ∈ Icc l u) (hzc : mfderiv (J (I → ℝ)) R g z = 0) :
      z = x ∨ z = y := (hCases z hzc).resolve_left (fun h => hOut z h hz)
  have hFin' : {z | mfderiv (J (I → ℝ)) R g z = 0}.Finite := by
    rw [hCrit]
    exact hFin.union (finite_singleton y |>.insert x)
  have hxB : g x ∈ Icc l u := ⟨hlx.le, (hxc.trans (hcy.trans hyu)).le⟩
  have hyB : g y ∈ Icc l u := ⟨(hlx.trans (hxc.trans hcy)).le, hyu.le⟩
  have hInj' : InjOn g {z | mfderiv (J (I → ℝ)) R g z = 0} := by
    intro v hv w hw he
    rcases hCases v hv with hF | rfl | rfl <;> rcases hCases w hw with hG | rfl | rfl
    · exact hInj hF hG (((hGerm v hF).eq_of_nhds).symm.trans (he.trans (hGerm w hG).eq_of_nhds))
    · exact (hOut v hF (he.symm ▸ hxB)).elim
    · exact (hOut v hF (he.symm ▸ hyB)).elim
    · exact (hOut w hG (he ▸ hxB)).elim
    · rfl
    · exact ((hxc.trans hcy).ne he).elim
    · exact (hOut w hG (he ▸ hyB)).elim
    · exact ((hxc.trans hcy).ne he.symm).elim
    · rfl
  have hMorse' (z : M) (hz : mfderiv (J (I → ℝ)) R g z = 0) :
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g z) 0).det := by
    rcases hCases z hz with hF | rfl | rfl
    · have he : g =ᶠ[𝓝 z] fun q => f q + 0 :=
        (hGerm z hF).mono fun q hq => hq.trans (add_zero _).symm
      rw [centeredMorseHessian_eq_of_add_constant_germ (I := I) he]
      exact hMorse z hF
    · exact hMx
    · exact hMy
  have hEqL (z : M) : f z = l ↔ g z = l := by
    by_cases hz : z ∈ K
    · exact iff_of_false (hFK hz).1.ne' (hGK hz).1.ne'
    · rw [hEq hz]
  have hEqU (z : M) : f z = u ↔ g z = u := by
    by_cases hz : z ∈ K
    · exact iff_of_false (hFK hz).2.ne (hGK hz).2.ne
    · rw [hEq hz]
  obtain ⟨B⟩ := exists_regularLevelAtlas g c' 6 hDim hg hRC
  have hPB : B.HasPositiveScalarCurvature := Bneg.psc_of_same_level B
    (fun z => by change -g z = -c' ↔ _; rw [neg_inj]) hPSC'
  refine ⟨g, K, x, y, c', B, hg, hCg, hK, hKO, hEq, hFK, hGK, hlx, hxc, hcy, hyu, hxCrit, hyCrit,
    hIx, hIy, hFin', hInj', hMorse', hOnly, hRC, hEqL, hEqU, hPB, fun A₀ => ?_⟩
  let v := (2 * l + g x) / 3
  let a := (l + 2 * g x) / 3
  have hlv : l < v := by dsimp [v]; linarith
  have hva : v < a := by dsimp [v, a]; linarith
  have hax : a < g x := by dsimp [a]; linarith
  let P (_ : Unit) := x
  refine exists_framed_circle_family_surgery_between_marked_index_two_levels g hg hCg hFin' hInj'
    hMorse' hDim hlv hva P (fun _ _ _ => Subsingleton.elim _ _) (fun _ => ⟨hax, hxc⟩)
    (fun _ => hxCrit) (fun _ => hIx) ?_ A₀ B
  intro z hz hzc
  rcases hOnly z ⟨hz.1, hz.2.trans hc'.2.le⟩ hzc with rfl | rfl
  · exact mem_range_self ()
  · exact (hcy.not_ge hz.2).elim

end

end Uniruledness.AbelianCover
