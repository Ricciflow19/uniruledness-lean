import Uniruledness.AbelianCover.CutoffAffineRelativeCollision
import Uniruledness.AbelianCover.LinearFeatureRelativeImmersion

/-! Relative affine perturbations of a compact coordinate
domain are immersed embeddings for dense parameters. -/

namespace Uniruledness.AbelianCover

open Function Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {V E D D' F Y M : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Y] [ChartedSpace D' Y] [IsManifold 𝓘(ℝ, D') ∞ Y] [SecondCountableTopology Y]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M]

local notation "Par" => (V × ℝ) →L[ℝ] E

set_option maxHeartbeats 9000000 in
/-- A cutoff affine perturbation of a compact coordinate domain
gives an immersed embedding, avoiding a smooth obstacle on
the active region. It
preserves the value and differential on the region where the
cutoff vanishes to first order. -/
theorem exists_dense_cutoffAffine_relative_immersed_embeddings
    {U : Set E} (hU : IsOpen U) {h : D → E} {s : D → V} {χ : D → ℝ}
    {k : Y → E} {r : E → M}
    (hh : ContDiff ℝ ∞ h) (hs : ContDiff ℝ ∞ s) (hInj : Injective s)
    (hImm : ∀ x, Injective (fderiv ℝ s x)) (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : ∀ x, χ x = 0 → fderiv ℝ χ x = 0)
    (hk : ContMDiff 𝓘(ℝ, D') 𝓘(ℝ, E) ∞ k) (hkU : MapsTo k univ U)
    (hr : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ r U)
    (hSub : ∀ y ∈ U, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) r y))
    (hSelfDim : 2 * finrank ℝ D < finrank ℝ F)
    (hObstacleDim : finrank ℝ D + finrank ℝ D' < finrank ℝ F) (hPar : 0 < finrank ℝ Par)
    {K : Set D} (hK : IsCompact K)
    (hBaseInj : InjOn (r ∘ h) (K ∩ {x | χ x = 0}))
    (hBaseImm : ∀ x ∈ K, χ x = 0 → Injective (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) (r ∘ h) x)) :
    ∃ G : Set Par, Dense G ∧
      ∀ A ∈ G, MapsTo (linearFeaturePerturbedValue h (cutoffAffineFeature χ s) A) K U →
        let g := r ∘ linearFeaturePerturbedValue h (cutoffAffineFeature χ s) A
        ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, F) ∞ g K ∧
        IsClosedEmbedding (fun x : K => g x.val) ∧
        (∀ x ∈ K, Injective (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) g x)) ∧
        Disjoint (g '' (K ∩ {x | χ x ≠ 0})) (range (r ∘ k)) ∧
        ∀ x ∈ K, χ x = 0 → g x = r (h x) ∧
          mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) g x = mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) (r ∘ h) x := by
  let v := cutoffAffineFeature χ s
  let T : Set D := {x | χ x ≠ 0}
  have hv := contDiff_cutoffAffineFeature hχ hs
  obtain ⟨G, _, hRankG, hG⟩ := exists_dense_cutoffAffine_relative_collision_avoidance hU
    hh.contMDiff hs.contMDiff hInj hχ.contMDiff hk hkU hr hSub hSelfDim hObstacleDim hPar hBaseInj
  let B := linearFeatureRelativeDegeneracyParameters (F := F) U h v r T
  have hSep (x : D) (hx : x ∈ T) (u : D) (hu : u ≠ 0) (w : E) :
      ∃ A : Par, A (v x) = 0 ∧ A (fderiv ℝ v x u) = w :=
    exists_cutoffAffineFeature_value_direction (hχ.differentiable (by simp) x)
      (hs.differentiable (by simp) x) hx (fun he => hu (hImm x (he.trans (map_zero _).symm))) w
  have hDim : finrank ℝ (Par × (D × D)) - finrank ℝ F < finrank ℝ Par := by
    rw [Module.finrank_prod, Module.finrank_prod]
    omega
  have hB : dimH B < (finrank ℝ Par : ENNReal) :=
    (dimH_linearFeatureRelativeDegeneracyParameters_le hU hh hv hSep hr hSub).trans_lt (Nat.cast_lt.mpr hDim)
  let AGood := G ∩ Bᶜ
  have hRank : dimH (AGoodᶜ) < (finrank ℝ Par : ENNReal) := by
    simp only [AGood, compl_inter, compl_compl, dimH_union]
    exact max_lt hRankG hB
  have hDense : Dense AGood := by
    have h := dense_compl_of_dimH_lt_finrank (E := Par) (s := AGoodᶜ) hRank
    rwa [compl_compl] at h
  refine ⟨AGood, hDense, ?_⟩
  intro A hA hAU
  obtain ⟨hInjG, hDisj, hFix⟩ := hG A hA.1 hAU
  let Q := linearFeaturePerturbedValue h v A
  let g := r ∘ Q
  have hQ : ContDiff ℝ ∞ Q := hh.add (A.contDiff.comp hv)
  have hg : ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, F) ∞ g K :=
    hr.comp hQ.contMDiff.contMDiffOn hAU
  have hFixD (x : D) (hx : x ∈ K) (hZero : χ x = 0) :
      mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) g x = mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) (r ∘ h) x := by
    obtain ⟨hxQ, hxD⟩ := linearFeaturePerturbation_eq_and_fderiv_eq_at_inactive_cutoff
      (hχ.differentiable (by simp) x) (hs.differentiable (by simp) x) (hh.differentiable (by simp) x)
      hZero (hχ₀ x hZero) A
    have hxQ' : Q x = h x := hxQ
    have hrA := ((hr _ (hAU hx)).contMDiffAt (hU.mem_nhds (hAU hx))).mdifferentiableAt (by simp)
    have hrH : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) r (h x) := hxQ' ▸ hrA
    change mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) (r ∘ Q) x = mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) (r ∘ h) x
    rw [mfderiv_comp x hrA (hQ.contMDiff.mdifferentiable (by simp) x),
      mfderiv_comp x hrH (hh.contMDiff.mdifferentiable (by simp) x),
      mfderiv_eq_fderiv, mfderiv_eq_fderiv, show fderiv ℝ Q x = fderiv ℝ h x from hxD]
    let Rder (y : E) : E →L[ℝ] F := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) r y
    apply ContinuousLinearMap.ext
    intro u
    change Rder (Q x) (fderiv ℝ h x u) = Rder (h x) (fderiv ℝ h x u)
    exact congrArg (fun y => Rder y (fderiv ℝ h x u)) hxQ'
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hEmb : IsClosedEmbedding (fun x : K => g x.val) :=
    ((continuousOn_iff_continuous_domRestrict.mp hg.continuousOn)).isClosedEmbedding
      (fun x y he => Subtype.ext (hInjG x.property y.property he))
  refine ⟨hg, hEmb, ?_, hDisj, fun x hx hZero => ⟨hFix x hx hZero, hFixD x hx hZero⟩⟩
  intro x hx
  by_cases hZero : χ x = 0
  · rw [show mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) g x = _ from hFixD x hx hZero]
    exact hBaseImm x hx hZero
  · apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    by_contra hne
    exact hA.2 ⟨(A, x, u), ⟨hZero, hne, hAU hx, hu⟩, rfl⟩

end

end Uniruledness.AbelianCover
