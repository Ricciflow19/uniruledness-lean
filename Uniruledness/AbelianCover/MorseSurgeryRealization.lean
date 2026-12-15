import Uniruledness.AbelianCover.MorseSurgeryGluing
import Uniruledness.AbelianCover.FramedSurgeryCompactGluing
import Uniruledness.AbelianCover.FramedSurgeryExteriorCover

/-! Construct the standard framed surgery of a Morse lower level and recognize the upper level. -/

namespace Uniruledness.AbelianCover

open Function Metric Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {I M E V : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m n : ℕ} [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]
  {f : M → ℝ} {a b t r₁ r₂ r₃ : ℝ} {d : ℕ}

private abbrev Sphere (F : Type) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Model (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev LevelModel (d : ℕ) := Model (Fin d → ℝ)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [T2Space M] in
/-- The intrinsic radial exterior of the lower Morse chart equals the
complement of the closed normal disk cut out of that chart. -/
theorem morseSurgeryExterior_eq_compl_closedDisk
    (T : OpenPartialHomeomorph (Sphere E × V) {x // f x = a}) (ρ : M → ℝ)
    (hr₁ : 0 < r₁) (h13 : r₁ < r₃)
    (hTS : T.source = univ ×ˢ ball (0 : V) r₃)
    (hTT : T.target = {x | ρ x.1 < morseSurgeryRadius t r₃})
    (hRad : ∀ z ∈ T.source, ρ (T z).1 = morseSurgeryRadius t ‖z.2‖) :
    {x | morseSurgeryRadius t r₁ < ρ x.1} = (T '' (univ ×ˢ closedBall (0 : V) r₁))ᶜ := by
  have hMono := morseSurgeryRadius_strictMonoOn t
  ext x
  change morseSurgeryRadius t r₁ < ρ x.1 ↔ x ∉ T '' (univ ×ˢ closedBall (0 : V) r₁)
  suffices h : ρ x.1 ≤ morseSurgeryRadius t r₁ ↔ x ∈ T '' (univ ×ˢ closedBall (0 : V) r₁) by
    simpa only [not_le] using not_congr h
  constructor
  · intro hx
    have hPeak := hMono hr₁.le (hr₁.trans h13).le h13
    have hxT : x ∈ T.target := hTT.symm ▸ (show x ∈ {x | ρ x.1 < morseSurgeryRadius t r₃} from hx.trans_lt hPeak)
    have hRadial := hRad (T.symm x) (T.map_target hxT)
    rw [T.right_inv hxT] at hRadial
    rw [hRadial] at hx
    have hNorm : ‖(T.symm x).2‖ ≤ r₁ := by
      by_contra! h
      exact hx.not_gt (hMono hr₁.le (norm_nonneg _) h)
    exact ⟨T.symm x, ⟨mem_univ _, by simpa only [mem_closedBall, dist_zero_right] using hNorm⟩,
      T.right_inv hxT⟩
  · rintro ⟨z, hz, rfl⟩
    have hNorm : ‖z.2‖ ≤ r₁ := by simpa only [mem_closedBall, dist_zero_right] using hz.2
    have hzT : z ∈ T.source := by
      rw [hTS]
      exact ⟨mem_univ _, mem_ball_zero_iff.mpr (hNorm.trans_lt h13)⟩
    rw [hRad z hzT]
    exact hMono.monotoneOn (norm_nonneg _) hr₁.le hNorm

set_option maxHeartbeats 7500000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The standard annulus attachment formed from the lower Morse tube
is smoothly realized by the actual upper level. This uses the same
framed disk and sphere exchange as the compact surgery construction. -/
theorem exists_framedSurgery_realizes_morseTransition
    (A : RegularLevelAtlas (I := I) f a d) (B : RegularLevelAtlas (I := I) f b d)
    [CompactSpace {x : M // f x = a}]
    (ρ : M → ℝ) (hρ : Continuous ρ) (hr₁ : 0 < r₁) (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (D : M ≃ₘ^∞⟮Model (I → ℝ), Model (I → ℝ)⟯ M)
    (hExt : ∀ x, f x = a ∧ morseSurgeryRadius t r₁ < ρ x ↔ f (D x) = b ∧ morseSurgeryRadius t r₁ < ρ (D x))
    (L : (E × Euc n) ≃L[ℝ] (Fin d → ℝ))
    (p₀ : Sphere E) (q₀ : Sphere V)
    (T : OpenPartialHomeomorph (Sphere E × V) {x // f x = a})
    (H : OpenPartialHomeomorph (E × Sphere V) {x // f x = b})
    (hTS : T.source = univ ×ˢ ball (0 : V) r₃)
    (hTT : T.target = {x | ρ x.1 < morseSurgeryRadius t r₃})
    (hHS : H.source = ball (0 : E) r₂ ×ˢ univ)
    (hHT : H.target = {x | ρ x.1 < morseSurgeryRadius t r₂})
    (hRadT : ∀ z ∈ T.source, ρ (T z).1 = morseSurgeryRadius t ‖z.2‖)
    (hRadH : ∀ z ∈ H.source, ρ (H z).1 = morseSurgeryRadius t ‖z.1‖)
    (hMatch : ∀ r ∈ Ioo r₁ r₂, ∀ (p : Sphere E) (q : Sphere V),
      D (T (p, r • (q : V))).1 = (H (r • (p : E), q)).1) :
    letI := A.chartedSpace
    letI := B.chartedSpace
    ∀ (_ : ContMDiffOn ((𝓡 m).prod (Model V)) (LevelModel d) ∞ T T.source)
      (_ : ContMDiffOn (LevelModel d) ((𝓡 m).prod (Model V)) ∞ T.symm T.target)
      (_ : ContMDiffOn ((Model E).prod (𝓡 n)) (LevelModel d) ∞ H H.source)
      (_ : ContMDiffOn (LevelModel d) ((Model E).prod (𝓡 n)) ∞ H.symm H.target),
      ∃ (τ : {x // f x = a} → ℝ) (hτ : Continuous τ),
        {x | r₁ < τ x} = (T '' (univ ×ˢ closedBall (0 : V) r₁))ᶜ ∧
        let U : Opens {x // f x = a} := ⟨{x | r₁ < τ x}, isOpen_lt continuous_const hτ⟩
        let K : Opens (E × Sphere V) := ⟨{z | ‖z.1‖ < r₂}, isOpen_lt continuous_fst.norm continuous_const⟩
        letI : ChartedSpace (E × Euc n) (E × Sphere V) := productSelfChartedSpace
        letI : ChartedSpace (Fin d → ℝ) K := realLinearChartedSpace (E := E × Euc n) (M := K) L
        ∃ (e : OpenPartialHomeomorph U K)
          (_ : ContMDiffOn (LevelModel d) (LevelModel d) ∞ e e.source)
          (_ : ContMDiffOn (LevelModel d) (LevelModel d) ∞ e.symm e.target),
          e.source = {x | τ x.1 < r₂} ∧
          (∀ x ∈ e.source, ∃ (r : ℝ) (p : Sphere E) (q : Sphere V),
            r ∈ Ioo r₁ r₂ ∧ x.1 = T (p, r • (q : V)) ∧ (e x).1 = (r • (p : E), q)) ∧
          letI := openOverlapChartedSpace (E := Fin d → ℝ) e
          ∃ Q : OpenOverlapGlue e ≃ₘ^∞⟮LevelModel d, LevelModel d⟯ {x // f x = b},
            (∀ x : U, (Q (openOverlapGlueInl e x)).1 = D x.1.1) ∧
            ∀ y : K, Q (openOverlapGlueInr e y) = H y.1 := by
  let := A.chartedSpace
  let := B.chartedSpace
  intro hT hTi hH hHi
  let c := (r₁ + r₂) / 2
  have h1c : r₁ < c := by dsimp [c]; linarith
  have hc2 : c < r₂ := by dsimp [c]; linarith
  obtain ⟨τ, hτ, e, hRadius, hES, hET, _, _, hPolar, he, hei, _, _, hBelow⟩ :=
    exists_framedSurgery_compactHausdorff_with_cutoff (LevelModel d) (m := m) (n := n) p₀ q₀ T hT hTi
      hr₁ h1c hc2 h23 hTS
  let U : Opens {x // f x = a} := ⟨{x | r₁ < τ x}, isOpen_lt continuous_const hτ⟩
  let K : Opens (E × Sphere V) := ⟨{z | ‖z.1‖ < r₂}, isOpen_lt continuous_fst.norm continuous_const⟩
  change OpenPartialHomeomorph U K at e
  let : ChartedSpace (E × Euc n) (E × Sphere V) := productSelfChartedSpace
  let : IsManifold (Model (E × Euc n)) ω (E × Sphere V) := productSelf_isManifold
  let : ChartedSpace (Fin d → ℝ) K := realLinearChartedSpace (E := E × Euc n) (M := K) L
  have hτEx := framedTube_radialExterior_eq_compl_closedDisk T τ h12 hRadius hBelow
  have hρEx := morseSurgeryExterior_eq_compl_closedDisk T ρ hr₁ (h12.trans h23) hTS hTT hRadT
  have hU (x : {x // f x = a}) : x ∈ U ↔ morseSurgeryRadius t r₁ < ρ x.1 := by
    change x ∈ {x | r₁ < τ x} ↔ x ∈ {x | morseSurgeryRadius t r₁ < ρ x.1}
    rw [hτEx, hρEx]
  have hj : ContMDiff (Model (E × Euc n)) (LevelModel d) ∞ (id : K → K) :=
    contMDiff_id_to_realLinearChartedSpace (E := E × Euc n) (M := K) L
  have hji : ContMDiff (LevelModel d) (Model (E × Euc n)) ∞ (id : K → K) :=
    contMDiff_id_from_realLinearChartedSpace (E := E × Euc n) (M := K) L
  have hE : ContMDiffOn (LevelModel d) (LevelModel d) ∞ e e.source := by
    have hE₀ : ContMDiffOn (LevelModel d) (Model (E × Euc n)) ∞ e e.source := by
      rw [show Model (E × Euc n) = (Model E).prod (𝓡 n) from modelWithCornersSelf_prod]
      exact he
    exact hj.comp_contMDiffOn hE₀
  have hEi : ContMDiffOn (LevelModel d) (LevelModel d) ∞ e.symm e.target := by
    have hEi₀ : ContMDiffOn (Model (E × Euc n)) (LevelModel d) ∞ e.symm e.target := by
      rw [show Model (E × Euc n) = (Model E).prod (𝓡 n) from modelWithCornersSelf_prod]
      exact hei
    exact hEi₀.comp hji.contMDiffOn (fun _ h => h)
  have hAnn (x : U) (hx : x ∈ e.source) : ∃ (r : ℝ) (p : Sphere E) (q : Sphere V),
      r ∈ Ioo r₁ r₂ ∧ x.1 = T (p, r • (q : V)) ∧ (e x).1 = (r • (p : E), q) := by
    obtain ⟨s, p, q, hs, hxT, hy⟩ := hPolar x hx
    refine ⟨Real.exp s, p, q, ?_, hxT, hy⟩
    exact ⟨(Real.log_lt_iff_lt_exp hr₁).mp hs.1, (Real.lt_log_iff_exp_lt (hr₁.trans h12)).mp hs.2⟩
  refine ⟨τ, hτ, hτEx, e, hE, hEi, hES, hAnn, ?_⟩
  exact exists_morseSurgeryGlue_diffeomorph A B ρ hρ hr₁ h12 D hExt L T H hHS hHT hRadH hMatch
    U hU e hET hAnn hH hHi hE hEi

end

end Uniruledness.AbelianCover
