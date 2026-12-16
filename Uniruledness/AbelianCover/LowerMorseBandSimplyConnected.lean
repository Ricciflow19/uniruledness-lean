import Uniruledness.AbelianCover.LowerMorseBandPathConnected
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
  have hFill (F : C(I^(Fin 2), K))
      (hF : ∀ x ∈ Cube.boundary (Fin 2), f (F x).val ≤ c) :
      ∃ G : C(I^(Fin 2), L), ∀ x ∈ Cube.boundary (Fin 2), (G x).val = (F x).val :=
    exists_cubical_filling_below_regular_morse_cut f hf hCompact hFinite hDistinct hMorse hac hcb
      hRegA hRegB hRegC (fun y hy h => (by decide : (2 : ℕ) < 3).trans_le (hIndex y hy h)) F hF
  apply simply_connected_iff_paths_homotopic'.mpr
  constructor
  · exact pathConnectedSpace_lower_morse_band_of_indices_ge_two f hf hCompact hFinite hDistinct hMorse
      hac hcb hRegA hRegB hRegC (fun y hy h => (by decide : (2 : ℕ) ≤ 3).trans (hIndex y hy h))
      hNonempty inferInstance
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
    obtain ⟨G, hG⟩ := hFill F hF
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
