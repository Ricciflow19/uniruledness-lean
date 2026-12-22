import Uniruledness.AbelianCover.LowerMorseBandFundamentalGroupInjection
import Uniruledness.AbelianCover.LoopHomotopyWithEndpointTracks

/-! Loop classes in a high-index Morse band are represented
in its lower part. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology Path.Homotopic.Quotient
open scoped ContDiff Manifold unitInterval

noncomputable section

variable {ι M : Type} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace M] [ChartedSpace (ι → ℝ) M] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev J (ι : Type*) [Fintype ι] := 𝓘(ℝ, ι → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

set_option maxHeartbeats 11000000 in
/-- If the handles above a regular cut have index at
least two, inclusion from the lower band surjects on
the fundamental group at any lower-band basepoint. -/
theorem fundamentalGroup_heightBandLowerInclusion_surjective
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
      2 ≤ morseCriticalIndex («I» := ι) f y)
    (o : ↥(f ⁻¹' Icc a c)) :
    Surjective (FundamentalGroup.map (heightBandLowerInclusion f hcb.le) o) := by
  obtain ⟨η, hη, hSep₁, hSep₂, hWa, hWb, hWc⟩ :=
    exists_separated_regular_height_windows f hFinite hac hcb hRegA hRegB hRegC
  let ε := η / 2
  have hε : 0 < ε := half_pos hη
  have hεη : ε < η := half_lt_self hη
  let K := f ⁻¹' Icc a b
  let L := f ⁻¹' Icc a c
  let W := f ⁻¹' Icc (a - ε) (b + ε)
  let V := f ⁻¹' Icc (a - ε) (c + ε)
  let j : C(L, K) := heightBandLowerInclusion f hcb.le
  let j' : C(V, W) := heightBandLowerInclusion f (by linarith)
  have hKW : K ⊆ W := preimage_mono
    (Icc_subset_Icc (sub_le_self _ hε.le) (le_add_of_nonneg_right hε.le))
  have hLV : L ⊆ V := preimage_mono
    (Icc_subset_Icc (sub_le_self _ hε.le) (le_add_of_nonneg_right hε.le))
  let k : C(K, W) := ⟨Set.inclusion hKW, continuous_inclusion hKW⟩
  let l : C(L, V) := ⟨Set.inclusion hLV, continuous_inclusion hLV⟩
  obtain ⟨HK, hHK, _⟩ := exists_height_band_homotopyEquiv_of_regular_end_windows f hf
    (hac.trans hcb).le hε hεη (hCompact _ _)
    (fun x hx => hx.elim (hWa x) (hWb x)) (by linarith)
  obtain ⟨HL, hHL, _⟩ := exists_height_band_homotopyEquiv_of_regular_end_windows f hf
    hac.le hε hεη (hCompact _ _) (fun x hx => hx.elim (hWa x) (hWc x)) hSep₁
  have hk : HK.invFun = k := ContinuousMap.ext fun x => Subtype.ext (hHK x)
  have hl : HL.invFun = l := ContinuousMap.ext fun x => Subtype.ext (hHL x)
  have hkInj : Injective (FundamentalGroup.map k (j o)) := by
    rw [← hk]
    exact (fundamentalGroup_map_bijective_of_homotopyEquiv HK.symm (j o)).1
  have hlSurj : Surjective (FundamentalGroup.map l o) := by
    rw [← hl]
    exact (fundamentalGroup_map_bijective_of_homotopyEquiv HL.symm o).2
  intro w
  obtain ⟨p, hp⟩ := mk_surjective (FundamentalGroup.toPath w)
  have hw : w = FundamentalGroup.fromPath (mk p) := (congrArg FundamentalGroup.fromPath hp).symm
  subst w
  let F : C(ℝ, K) := ⟨fun t => p (projIcc 0 1 zero_le_one t), p.continuous.comp continuous_projIcc⟩
  let E : Set ℝ := {0, 1}
  have hE : E ⊆ unitInterval := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 from by simpa [E, Set.mem_insert_iff] using ht) with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hF (t : I) : F t.val = p t := congrArg p (projIcc_val zero_le_one t)
  have hFL (t : ℝ) (ht : t ∈ E) : f (F t).val ≤ c := by
    rcases (show t = 0 ∨ t = 1 from by simpa [E, Set.mem_insert_iff] using ht) with rfl | rfl
    · change f (F (0 : I).val).val ≤ c
      rw [hF, p.source]
      exact o.property.2
    · change f (F (1 : I).val).val ≤ c
      rw [hF, p.target]
      exact o.property.2
  have hDim (y : M) (hy : f y ∈ Icc c b) (hc : mfderiv (J ι) R f y = 0) :
      Module.finrank ℝ ℝ < morseCriticalIndex («I» := ι) f y := by
    rw [Module.finrank_self]
    exact hIndex y hy hc
  obtain ⟨G, H, hH⟩ := exists_low_dimensional_map_homotopy_into_padded_lower_morse_band
    f hf hCompact hFinite hDistinct hMorse hη hSep₁ hSep₂ hWa hWb hWc hDim F
    isCompact_Icc (isCompact_singleton.union isCompact_singleton) hE hFL
  let p' := p.map k.continuous
  let F₀ : C(I, W) := ⟨fun x => ⟨(F x.val).val,
    ⟨(sub_le_self a hε.le).trans (F x.val).property.1,
      (F x.val).property.2.trans (le_add_of_nonneg_right hε.le)⟩⟩,
    (continuous_subtype_val.comp (F.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  have hp' : p'.toContinuousMap = F₀ := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun z : K => z.val) (hF x).symm
  let H' : p'.toContinuousMap.Homotopy (j'.comp G) :=
    ⟨H.toContinuousMap, fun x => (H.apply_zero x).trans (congrArg (fun m : C(I, W) => m x) hp').symm,
      H.apply_one⟩
  have hLift (x : I) (hx : x.val ∈ E) (he : p x = j o) :
      ∃ r : Path (l o) (G x), ∀ t, j' (r t) = H' (t, x) := by
    let Hx : C(I, V) :=
      ⟨fun t => ⟨(H (t, x)).val, (H (t, x)).property.1, hH t x hx⟩,
        (continuous_subtype_val.comp (H.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _⟩
    refine ⟨⟨Hx, Subtype.ext ?_, Subtype.ext ?_⟩, fun _ => rfl⟩
    · have h := congrArg (fun z : W => z.val) (H'.apply_zero x)
      exact h.trans (congrArg Subtype.val he)
    · exact congrArg (fun z : W => z.val) (H'.apply_one x)
  obtain ⟨r₀, hr₀⟩ := hLift 0 (by simp [E]) p.source
  obtain ⟨r₁, hr₁⟩ := hLift 1 (by simp [E]) p.target
  obtain ⟨v, hv⟩ := loop_class_in_range_of_lifted_endpoint_tracks j' (l o) p' G H' r₀ r₁ hr₀ hr₁
  obtain ⟨u, hu⟩ := hlSurj v
  refine ⟨u, hkInj ?_⟩
  change FundamentalGroup.map k (j o) (FundamentalGroup.map j o u) =
    FundamentalGroup.fromPath (mk p')
  rw [← MonoidHom.comp_apply, ← fundamentalGroup_map_comp']
  change (FundamentalGroup.map (j'.comp l) o) u = FundamentalGroup.fromPath (mk p')
  rw [fundamentalGroup_map_comp', MonoidHom.comp_apply, hu]
  exact hv

end

end Uniruledness.AbelianCover
