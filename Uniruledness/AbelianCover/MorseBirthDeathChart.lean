import Uniruledness.AbelianCover.MorseBirthDeathModel
import Uniruledness.AbelianCover.MorseRegularityParameterStability
import Uniruledness.AbelianCover.MorseHessianChangeCoordinates

/-! Unfold a cubic birth-death chart by a compactly supported
parameter change. Its surrounding compact shell stays regular. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private abbrev V := Option ι → ℝ
private abbrev J (β : Type*) [Fintype β] := 𝓘(ℝ, V (ι := β))
private abbrev R := 𝓘(ℝ, ℝ)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (V (ι := ι)) M]
  [IsManifold (J ι) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 1750 in
/-- In a cubic birth-death chart one can perturb along the cubic
direction while retaining the height outside a prescribed open
region. For small positive parameters the compact chart region
contains exactly the two model critical points, and for small
negative parameters it contains none. -/
theorem exists_local_birthDeath_unfolding
    {f : M → ℝ} (hf : ContMDiff (J ι) R ∞ f)
    (c : OpenPartialHomeomorph M (V (ι := ι)))
    (hc : ContMDiffOn (J ι) (J ι) ∞ c c.source) (hci : ContMDiffOn (J ι) (J ι) ∞ c.symm c.target)
    {p : M} (hp : p ∈ c.source) (hp₀ : c p = 0)
    (s : ι → ℝ) (hs : ∀ i, s i ≠ 0)
    (hModel : ∀ x ∈ c.source, f x = f p + birthDeathHeight s 0 (c x))
    {G : Set M} (hG : IsOpen G) (hpG : p ∈ G) :
    ∃ (K : Set M) (F : ℝ → M → ℝ), IsCompact K ∧ p ∈ interior K ∧ K ⊆ G ∩ c.source ∧
      ContMDiff (R.prod (J ι)) R ∞ (uncurry F) ∧ F 0 = f ∧ (∀ t, EqOn (F t) f Gᶜ) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ),
        (t < 0 → ∀ x ∈ K, mfderiv (J ι) R (F t) x ≠ 0) ∧
        (0 < t →
          {x ∈ K | mfderiv (J ι) R (F t) x = 0} =
            {c.symm (Pi.single none (Real.sqrt t)), c.symm (Pi.single none (-Real.sqrt t))} ∧
          ∀ x ∈ K, mfderiv (J ι) R (F t) x = 0 →
            IsUnit (morseHessianMatrix (F t ∘ c.symm) (c x)).det) := by
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (V (ι := ι)) M
  obtain ⟨K, hK, hpK, hKG⟩ := exists_compact_subset (hG.inter c.open_source) ⟨hpG, hp⟩
  obtain ⟨K₀, hK₀, hpK₀, hK₀K⟩ := exists_compact_subset isOpen_interior hpK
  have hK₀G : K₀ ⊆ interior K ∩ c.source :=
    fun x hx => ⟨hK₀K hx, (hKG (interior_subset (hK₀K hx))).2⟩
  obtain ⟨u, U, hu, hU, hKU, hUChart, hEq, hZero⟩ :=
    exists_smooth_cutoff_coordinate_map_of_chart c hc hK₀ isOpen_interior hK₀G
  let F (t : ℝ) (x : M) := f x - t * u x none
  let P : V (ι := ι) →L[ℝ] ℝ := ContinuousLinearMap.proj none
  have hF : ContMDiff (R.prod (J ι)) R ∞ (uncurry F) :=
    (hf.comp contMDiff_snd).sub
      (contMDiff_fst.mul (P.contDiff.contMDiff.comp (hu.comp contMDiff_snd)))
  have hF₀ : F 0 = f := by ext x; simp [F]
  have hFixed (t : ℝ) : EqOn (F t) f Gᶜ := by
    intro x hx
    have h : x ∉ interior K := fun h => hx (hKG (interior_subset h)).1
    simp [F, hZero x h]
  let A := c '' U
  have hA : IsOpen A := c.isOpen_image_of_subset_source hU (fun _ hx => (hUChart hx).2)
  have hGerm (t : ℝ) (x : M) (hx : x ∈ U) :
      F t ∘ c.symm =ᶠ[𝓝 (c x)] fun y => f p + birthDeathHeight s t y := by
    filter_upwards [hA.eventually_mem (mem_image_of_mem c hx)] with y hy
    obtain ⟨z, hz, rfl⟩ := hy
    change f (c.symm (c z)) - t * u (c.symm (c z)) none =
      f p + birthDeathHeight s t (c z)
    rw [c.left_inv (hUChart hz).2, hEq hz, hModel z (hUChart hz).2]
    simp only [birthDeathHeight, zero_mul, sub_zero]
    ring
  have hDeriv (t : ℝ) (x : M) (hx : x ∈ U) :
      mfderiv (J ι) R (F t) x = 0 ↔ fderiv ℝ (birthDeathHeight s t) (c x) = 0 := by
    have hFt : ContMDiff (J ι) R ∞ (F t) := hF.comp (contMDiff_const.prodMk contMDiff_id)
    rw [← fderiv_smooth_openChart_eq_zero_iff_mfderiv_eq_zero hFt c hc hci (hUChart hx).2]
    rw [(hGerm t x hx).fderiv_eq, fderiv_const_add]
  let S := K \ interior K₀
  have hS : IsCompact S := hK.diff isOpen_interior
  have hRegular (x : M) (hx : x ∈ S) : mfderiv (J ι) R (F 0) x ≠ 0 := by
    intro h
    have hxC := (hKG hx.1).2
    have hDer := (fderiv_smooth_openChart_eq_zero_iff_mfderiv_eq_zero
      (hF.comp (contMDiff_const.prodMk contMDiff_id)) c hc hci hxC).mpr h
    change fderiv ℝ (F 0 ∘ c.symm) (c x) = 0 at hDer
    rw [hF₀] at hDer
    have he : f ∘ c.symm =ᶠ[𝓝 (c x)] fun y => f p + birthDeathHeight s 0 y := by
      filter_upwards [c.open_target.eventually_mem (c.map_source hxC)] with y hy
      change f (c.symm y) = f p + birthDeathHeight s 0 y
      exact (hModel _ (c.map_target hy)).trans (congrArg (fun z => f p + birthDeathHeight s 0 z) (c.right_inv hy))
    rw [he.fderiv_eq, fderiv_const_add] at hDer
    obtain ⟨h₁, h₂⟩ := (fderiv_birthDeathHeight_eq_zero_iff s hs 0 (c x)).mp hDer
    have hAxis : c x = 0 := by
      funext i
      cases i with
      | none => exact not_ne_iff.mp (fun hn => pow_ne_zero 2 hn h₁)
      | some i => exact h₂ i
    exact hx.2 ((c.injOn hxC hp (hAxis.trans hp₀.symm)).symm ▸ hpK₀)
  have hReg := eventually_mfderiv_ne_zero_on_compact_parameter_family hF hS hRegular
  let A₀ := c '' interior K₀
  have hA₀ : IsOpen A₀ := c.isOpen_image_of_subset_source isOpen_interior
    (fun _ hx => (hUChart (hKU (interior_subset hx))).2)
  have h0A : 0 ∈ A₀ := hp₀ ▸ mem_image_of_mem c hpK₀
  let axis (r : ℝ) : V (ι := ι) := Pi.single none r
  have hAxis : Continuous axis := continuous_pi fun i => by
    cases i with
    | none =>
      change Continuous (fun x : ℝ => x)
      exact continuous_id
    | some i => simpa [axis] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  have hPlus : ∀ᶠ t in 𝓝 (0 : ℝ), axis (Real.sqrt t) ∈ A₀ := by
    apply (hAxis.comp Real.continuous_sqrt).continuousAt
    simpa [axis] using hA₀.mem_nhds h0A
  have hMinus : ∀ᶠ t in 𝓝 (0 : ℝ), axis (-Real.sqrt t) ∈ A₀ := by
    apply (hAxis.comp Real.continuous_sqrt.neg).continuousAt
    simpa [axis] using hA₀.mem_nhds h0A
  refine ⟨K, F, hK, hpK, hKG, hF, hF₀, hFixed, ?_⟩
  filter_upwards [hReg, hPlus, hMinus] with t ht h₀ h₁
  constructor
  · intro hn x hx hc'
    have hInt : x ∈ interior K₀ := by by_contra h; exact ht x ⟨hx, h⟩ hc'
    exact birthDeathHeight_regular_of_neg_parameter s hs hn (c x)
      ((hDeriv t x (hKU (interior_subset hInt))).mp hc')
  · intro hp'
    have hCritical (x : M) (hx : x ∈ K) (hc' : mfderiv (J ι) R (F t) x = 0) : x ∈ U := by
      by_cases h : x ∈ interior K₀
      · exact hKU (interior_subset h)
      · exact (ht x ⟨hx, h⟩ hc').elim
    have hCrit := birthDeathHeight_critical_points_of_pos_parameter s hs hp'
    refine ⟨?_, ?_⟩
    · ext x
      constructor
      · rintro ⟨hx, hx'⟩
        have hU' := hCritical x hx hx'
        have he : c x ∈ {axis (Real.sqrt t), axis (-Real.sqrt t)} :=
          hCrit ▸ (show c x ∈ {y | fderiv ℝ (birthDeathHeight s t) y = 0} from (hDeriv t x hU').mp hx')
        rw [← c.left_inv (hUChart hU').2]
        rcases he with h | h
        · exact Or.inl (congrArg c.symm (show c x = axis (Real.sqrt t) from h))
        · exact Or.inr (congrArg c.symm (show c x = axis (-Real.sqrt t) from h))
      · rintro (rfl | rfl)
        · obtain ⟨x, hx, he⟩ := h₀
          change c.symm (axis (Real.sqrt t)) ∈ {x ∈ K | mfderiv (J ι) R (F t) x = 0}
          rw [← he, c.left_inv (hUChart (hKU (interior_subset hx))).2]
          have hCoord : c x ∈ {axis (Real.sqrt t), axis (-Real.sqrt t)} := mem_insert_iff.mpr (Or.inl he)
          have hdx : c x ∈ {y | fderiv ℝ (birthDeathHeight s t) y = 0} := hCrit.symm ▸ hCoord
          exact ⟨interior_subset (hK₀K (interior_subset hx)),
            (hDeriv t x (hKU (interior_subset hx))).mpr hdx⟩
        · obtain ⟨x, hx, he⟩ := h₁
          change c.symm (axis (-Real.sqrt t)) ∈ {x ∈ K | mfderiv (J ι) R (F t) x = 0}
          rw [← he, c.left_inv (hUChart (hKU (interior_subset hx))).2]
          have hCoord : c x ∈ {axis (Real.sqrt t), axis (-Real.sqrt t)} := mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr he))
          have hdx : c x ∈ {y | fderiv ℝ (birthDeathHeight s t) y = 0} := hCrit.symm ▸ hCoord
          exact ⟨interior_subset (hK₀K (interior_subset hx)),
            (hDeriv t x (hKU (interior_subset hx))).mpr hdx⟩
    · intro x hx hx'
      have hU' := hCritical x hx hx'
      rw [morseHessianMatrix_congr_of_eventuallyEq (hGerm t x hU')]
      have hConst : fderiv ℝ (fun y => f p + birthDeathHeight s t y) =
          fderiv ℝ (birthDeathHeight s t) := funext fun _ => fderiv_const_add _
      unfold morseHessianMatrix
      rw [hConst]
      exact isUnit_birthDeathHeight_hessian_of_pos_parameter s hs hp' (c x) ((hDeriv t x hU').mp hx')

end

end Uniruledness.AbelianCover
