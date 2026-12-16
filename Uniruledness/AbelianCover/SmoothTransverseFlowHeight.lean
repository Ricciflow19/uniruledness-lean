import Uniruledness.AbelianCover.SmoothTransverseLevelHitting
import Uniruledness.AbelianCover.GradientFlowAgreementOnHeightIntervals
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! A gradient-like flow has a smooth height transport
where the indicated orbit reaches the height transversely. -/

namespace Uniruledness.AbelianCover

open Bundle Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev R := Model ℝ

/-- Starting points and heights linked by a positive-slope
hit on the specified flow. -/
def transverseFlowHeightDomain (f : M → ℝ) (W : ∀ y : M, TangentSpace (Model D) y)
    (Φ : M × ℝ → M) : Set (M × ℝ) :=
  {z | ∃ t : ℝ, f (Φ (z.1, t)) = z.2 ∧
    (0 : ℝ) < mfderiv (Model D) R f (Φ (z.1, t)) (W (Φ (z.1, t)))}

omit [FiniteDimensional ℝ D] [T2Space M] in
/-- The height slope of a smooth vector field is a
continuous scalar function. -/
theorem continuous_morse_height_slope
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hW : ContMDiff (Model D) ((Model D).prod (Model D)) ∞
      (fun y => TotalSpace.mk' D y (W y))) :
    Continuous (fun y => mfderiv (Model D) R f y (W y)) := by
  have h := (hf.continuous_tangentMap (by simp)).comp hW.continuous
  have h' := (continuous_snd : Continuous (Prod.snd : ModelProd ℝ ℝ → ℝ)).comp
    ((tangentBundleModelSpaceHomeomorph R).continuous.comp h)
  exact h'


set_option maxHeartbeats 4000000 in
/-- Each transverse hit is unique, its hitting time varies
smoothly, and the reverse hit recovers the starting point
when the starting height is transverse too. -/
theorem exists_smooth_transverse_flow_height_time
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hW : ContMDiff (Model D) ((Model D).prod (Model D)) ∞
      (fun y => TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y)) :
    let A := transverseFlowHeightDomain f W Φ
    IsOpen A ∧ ∃ τ : M × ℝ → ℝ, ContMDiffOn ((Model D).prod R) R ∞ τ A ∧
      let K (z : M × ℝ) := Φ (z.1, τ z)
      (∀ z ∈ A, f (K z) = z.2 ∧
        (0 : ℝ) < mfderiv (Model D) R f (K z) (W (K z)) ∧
        ∀ t, f (Φ (z.1, t)) = z.2 → t = τ z) ∧
      ∀ z ∈ A, (0 : ℝ) < mfderiv (Model D) R f z.1 (W z.1) →
        (K z, f z.1) ∈ A ∧ K (K z, f z.1) = z.1 := by
  dsimp only
  let G (p : (M × ℝ) × ℝ) := f (Φ (p.1.1, p.2)) - p.1.2
  let S (p : (M × ℝ) × ℝ) := mfderiv (Model D) R f (Φ (p.1.1, p.2)) (W (Φ (p.1.1, p.2)))
  have hPair : ContMDiff (((Model D).prod R).prod R) ((Model D).prod R) ∞
      (fun p : (M × ℝ) × ℝ => (p.1.1, p.2)) :=
    (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd
  have hG : ContMDiff (((Model D).prod R).prod R) R ∞ G :=
    (hf.comp (hΦ.comp hPair)).sub (contMDiff_snd.comp contMDiff_fst)
  have hS : Continuous S :=
    (continuous_morse_height_slope f hf W hW).comp (hΦ.continuous.comp hPair.continuous)
  have hMono (z : M × ℝ) : Monotone (fun t => G (z, t)) :=
    fun _ _ h => sub_le_sub_right
      (monotone_height_of_gradientLikeFlow f (hf.mdifferentiable (by simp)) W Φ hFlow hNonneg z.1 h) z.2
  have hDer (z : M × ℝ) (t : ℝ) : HasDerivAt (fun u => G (z, u)) (S (z, t)) t :=
    (hasDerivAt_height_along_integralCurve f (hf.mdifferentiable (by simp)) W (hFlow z.1) t).sub_const z.2
  let : ChartedSpace (D × ℝ) (M × ℝ) :=
    inferInstanceAs (ChartedSpace (ModelProd D ℝ) (M × ℝ))
  let : IsManifold (Model (D × ℝ)) ∞ (M × ℝ) := by
    rw [show Model (D × ℝ) = (Model D).prod R from modelWithCornersSelf_prod]
    exact IsManifold.prod M ℝ
  have hG' : ContMDiff ((Model (D × ℝ)).prod R) R ∞ G := by
    rw [show Model (D × ℝ) = (Model D).prod R from modelWithCornersSelf_prod]
    exact hG
  obtain ⟨hA, τ, hτ, hHit⟩ := exists_smooth_hitting_time_on_transverseLevelHitSet G S hG' hS hMono hDer 0
  have hτ' : ContMDiffOn ((Model D).prod R) R ∞ τ (transverseLevelHitSet G S 0) := by
    rw [← show Model (D × ℝ) = (Model D).prod R from modelWithCornersSelf_prod]
    exact hτ
  have hDom : transverseLevelHitSet G S 0 = transverseFlowHeightDomain f W Φ := by
    ext z
    simp only [transverseLevelHitSet, transverseFlowHeightDomain, mem_ofPred_eq, G, S, sub_eq_zero]
  rw [hDom] at hA hτ'
  let K (z : M × ℝ) := Φ (z.1, τ z)
  have hF (z : M × ℝ) (hz : z ∈ transverseFlowHeightDomain f W Φ) :
      f (K z) = z.2 ∧ (0 : ℝ) < mfderiv (Model D) R f (K z) (W (K z)) ∧
        ∀ t, f (Φ (z.1, t)) = z.2 → t = τ z := by
    obtain ⟨h₁, h₂, h₃⟩ := hHit z (hDom.symm ▸ hz)
    exact ⟨sub_eq_zero.mp h₁, h₂, fun t ht => h₃ t (sub_eq_zero.mpr ht)⟩
  refine ⟨hA, τ, hτ', hF, ?_⟩
  intro z _ hSlope
  have hBack : Φ (K z, -τ z) = z.1 := by
    change Φ (Φ (z.1, τ z), -τ z) = z.1
    rw [← hAdd, add_neg_cancel, hZero]
  have hzBack : (K z, f z.1) ∈ transverseFlowHeightDomain f W Φ :=
    ⟨-τ z, by rw [hBack], by rw [hBack]; exact hSlope⟩
  have hTime := (hF _ hzBack).2.2 (-τ z) (congrArg f hBack)
  refine ⟨hzBack, ?_⟩
  change Φ (K z, τ (K z, f z.1)) = z.1
  rw [← hTime, hBack]

end

end Uniruledness.AbelianCover
