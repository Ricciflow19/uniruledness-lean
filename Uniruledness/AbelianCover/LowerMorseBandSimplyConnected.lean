import Uniruledness.AbelianCover.MorseBandCubicalFillings
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Passing below handles of index at least three preserves
simple connectedness of a regular-ended Morse band. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

variable {ι M : Type} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace M] [ChartedSpace (ι → ℝ) M] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev J (ι : Type*) [Fintype ι] := 𝓘(ℝ, ι → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

set_option maxHeartbeats 11000000 in
/-- If a compact proper Morse band is simply connected and
every critical point above a regular cut has index at
least three, its nonempty lower band is simply connected. -/
theorem simplyConnectedSpace_lower_morse_band_of_high_indices
    (f : M → ℝ) (hf : ContMDiff (J ι) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (J ι) R f p = 0}.Finite)
    (hDistinct : InjOn f {p | mfderiv (J ι) R f p = 0})
    (hMorse : ∀ p, mfderiv (J ι) R f p = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction («I» := ι) f p) 0).det)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hRegA : ∀ y, f y = a → mfderiv (J ι) R f y ≠ 0)
    (hRegB : ∀ y, f y = b → mfderiv (J ι) R f y ≠ 0)
    (hRegC : ∀ y, f y = c → mfderiv (J ι) R f y ≠ 0)
    (hIndex : ∀ y, f y ∈ Icc c b → mfderiv (J ι) R f y = 0 →
      3 ≤ morseCriticalIndex («I» := ι) f y)
    (hNonempty : (f ⁻¹' Icc a c).Nonempty)
    (hSC : SimplyConnectedSpace (f ⁻¹' Icc a b)) :
    SimplyConnectedSpace (f ⁻¹' Icc a c) := by
  let K := f ⁻¹' Icc a b
  let L := f ⁻¹' Icc a c
  let i : C(L, K) := heightBandLowerInclusion f hcb.le
  let : SimplyConnectedSpace K := hSC
  let Crit := f '' {p | mfderiv (J ι) R f p = 0}
  have hCrit : IsClosed Crit := (hFinite.image f).isClosed
  have hWindow (r : ℝ) (hr : ∀ y, f y = r → mfderiv (J ι) R f y ≠ 0) :
      ∃ δ > 0, ∀ y, f y ∈ Icc (r - δ) (r + δ) → mfderiv (J ι) R f y ≠ 0 := by
    have hR : r ∈ Critᶜ := by
      rintro ⟨y, hy, heq⟩
      exact hr y heq hy
    obtain ⟨δ, hδ, hSub⟩ := Metric.mem_nhds_iff.mp (hCrit.isOpen_compl.mem_nhds hR)
    refine ⟨δ / 2, half_pos hδ, fun y hy h => ?_⟩
    have hBall : f y ∈ ball r δ := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact (hSub hBall) ⟨y, h, rfl⟩
  obtain ⟨δa, hδa, hWa⟩ := hWindow a hRegA
  obtain ⟨δb, hδb, hWb⟩ := hWindow b hRegB
  obtain ⟨δc, hδc, hWc⟩ := hWindow c hRegC
  let η := min (min δa δb) (min δc (min ((c - a) / 2) ((b - c) / 2)))
  have hη : 0 < η := lt_min (lt_min hδa hδb)
    (lt_min hδc (lt_min (half_pos (sub_pos.mpr hac)) (half_pos (sub_pos.mpr hcb))))
  have hηa : η ≤ δa := (min_le_left _ _).trans (min_le_left _ _)
  have hηb : η ≤ δb := (min_le_left _ _).trans (min_le_right _ _)
  have hηc : η ≤ δc := (min_le_right _ _).trans (min_le_left _ _)
  have hSep₁ : a + η ≤ c - η := by
    have h := (min_le_right (min δa δb) _).trans
      ((min_le_right δc _).trans (min_le_left ((c - a) / 2) ((b - c) / 2)))
    dsimp [η]
    linarith
  have hSep₂ : c + η ≤ b - η := by
    have h := (min_le_right (min δa δb) _).trans
      ((min_le_right δc _).trans (min_le_right ((c - a) / 2) ((b - c) / 2)))
    dsimp [η]
    linarith
  have hFill {d : ℕ} (hd : d ≤ 2) (F : C(I^(Fin d), K))
      (hF : ∀ x ∈ Cube.boundary (Fin d), f (F x).val ≤ c) :
      ∃ G : C(I^(Fin d), L), ∀ x ∈ Cube.boundary (Fin d), (G x).val = (F x).val :=
    exists_cubical_filling_in_lower_morse_band f hf hCompact hFinite hDistinct hMorse
      hη hSep₁ hSep₂
      (fun y hy => hWa y ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      (fun y hy => hWb y ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      (fun y hy => hWc y ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      (fun y hy h => (show d < 3 by omega).trans_le (hIndex y hy h)) F hF
  apply simply_connected_iff_paths_homotopic'.mpr
  constructor
  · refine ⟨hNonempty.to_subtype, fun x y => ?_⟩
    let p := PathConnectedSpace.somePath (i x) (i y)
    let F : C(I^(Fin 1), K) :=
      ⟨fun t => p (t 0), p.continuous.comp (continuous_apply _)⟩
    have hF (t : I^(Fin 1)) (ht : t ∈ Cube.boundary (Fin 1)) : f (F t).val ≤ c := by
      obtain ⟨k, hk⟩ := ht
      have h0 : k = 0 := Subsingleton.elim _ _
      subst k
      rcases hk with h | h
      · change f (p (t 0)).val ≤ c
        rw [h, p.source]
        exact x.property.2
      · change f (p (t 0)).val ≤ c
        rw [h, p.target]
        exact y.property.2
    obtain ⟨G, hG⟩ := hFill (by decide : (1 : ℕ) ≤ 2) F hF
    let q : C(I, L) := ⟨fun t => G (fun _ => t), G.continuous.comp (continuous_pi fun _ => continuous_id)⟩
    refine ⟨{ toContinuousMap := q, source' := ?_, target' := ?_ }⟩
    · apply Subtype.ext
      exact (hG (fun _ => 0) ⟨0, Or.inl rfl⟩).trans (congrArg Subtype.val p.source)
    · apply Subtype.ext
      exact (hG (fun _ => 1) ⟨0, Or.inr rfl⟩).trans (congrArg Subtype.val p.target)
  · intro x y p q
    obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (p.map i.continuous) (q.map i.continuous)
    let F : C(I^(Fin 2), K) :=
      ⟨fun z => H (z 0, z 1), H.continuous.comp ((continuous_apply _).prodMk (continuous_apply _))⟩
    have hF (z : I^(Fin 2)) (hz : z ∈ Cube.boundary (Fin 2)) : f (F z).val ≤ c := by
      obtain ⟨k, hk⟩ := hz
      fin_cases k
      · change z 0 = 0 ∨ z 0 = 1 at hk
        change f (H (z 0, z 1)).val ≤ c
        rcases hk with h | h
        · rw [h, H.apply_zero]
          exact (p (z 1)).property.2
        · rw [h, H.apply_one]
          exact (q (z 1)).property.2
      · change z 1 = 0 ∨ z 1 = 1 at hk
        change f (H (z 0, z 1)).val ≤ c
        rcases hk with h | h
        · rw [h, H.source]
          exact x.property.2
        · rw [h, H.target]
          exact y.property.2
    obtain ⟨G, hG⟩ := hFill (by decide : (2 : ℕ) ≤ 2) F hF
    let e : (I^(Fin 2)) ≃ₜ I × I := Homeomorph.finTwoArrow
    let P : C(I × I, L) := G.comp ⟨e.symm, e.symm.continuous⟩
    have he₀ (z : I × I) : e.symm z 0 = z.1 := congrArg Prod.fst (e.apply_symm_apply z)
    have he₁ (z : I × I) : e.symm z 1 = z.2 := congrArg Prod.snd (e.apply_symm_apply z)
    have hP (t s : I) (h : e.symm (t, s) ∈ Cube.boundary (Fin 2)) :
        (P (t, s)).val = (H (t, s)).val := by
      exact (hG _ h).trans (congrArg (fun z => (H z).val) (e.apply_symm_apply (t, s)))
    refine ⟨{
      toHomotopy := {
        toFun := P
        continuous_toFun := P.continuous
        map_zero_left := fun s => Subtype.ext ?_
        map_one_left := fun s => Subtype.ext ?_ }
      prop' := fun t s hs => Subtype.ext ?_ }⟩
    · exact (hP 0 s ⟨0, Or.inl (he₀ (0, s))⟩).trans (congrArg Subtype.val (H.apply_zero s))
    · exact (hP 1 s ⟨0, Or.inr (he₀ (1, s))⟩).trans (congrArg Subtype.val (H.apply_one s))
    · rcases hs with hs | hs
      · have h : s = 0 := hs
        subst s
        exact (hP t 0 ⟨1, Or.inl (he₁ (t, 0))⟩).trans
          (congrArg Subtype.val ((H.source t).trans (congrArg i p.source.symm)))
      · have h : s = 1 := hs
        subst s
        exact (hP t 1 ⟨1, Or.inr (he₁ (t, 1))⟩).trans
          (congrArg Subtype.val ((H.target t).trans (congrArg i p.target.symm)))

end

end Uniruledness.AbelianCover
