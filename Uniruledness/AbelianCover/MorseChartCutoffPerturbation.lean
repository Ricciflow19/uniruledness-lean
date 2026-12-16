import Uniruledness.AbelianCover.MorseLocalLinearPerturbation
import Uniruledness.AbelianCover.MorseCompactChartStability
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A chart perturbation is a globally smooth parameter family
that becomes linear in the chosen chart near a compact set. -/

namespace Uniruledness.AbelianCover

open Filter Function Matrix Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

section ChartCutoff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]

/-- A cutoff coordinate map equals the chart on an open
neighborhood of the compact set and vanishes outside the prescribed
open region. -/
theorem exists_smooth_cutoff_coordinate_map_of_chart
    [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
    (c : OpenPartialHomeomorph M F) (hc : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ c c.source)
    {K G : Set M} (hK : IsCompact K) (hG : IsOpen G)
    (hKG : K ⊆ G ∩ c.source) :
    ∃ (P : M → F) (U : Set M), ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ P ∧
      IsOpen U ∧ K ⊆ U ∧ U ⊆ G ∩ c.source ∧
      EqOn P c U ∧ ∀ x ∉ G, P x = 0 := by
  let O := G ∩ c.source
  have hO : IsOpen O := hG.inter c.open_source
  obtain ⟨b, h0, h1, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, F)
    hO.isClosed_compl hK.isClosed (Set.disjoint_left.mpr (fun x hx hk => hx (hKG hk))) (n := ⊤)
  have h0' : {x | b x = 0} ∈ 𝓝ˢ Oᶜ := h0
  obtain ⟨O₀, hO₀, hcover, hzero⟩ := mem_nhdsSet_iff_exists.mp h0'
  have hSupport : tsupport b ⊆ O := by
    have hz : support b ⊆ O₀ᶜ := fun x hx h => hx (hzero h)
    exact (closure_minimal hz hO₀.isClosed_compl).trans (compl_subset_comm.mp hcover)
  have h1' : {x | b x = 1} ∈ 𝓝ˢ K := h1
  obtain ⟨U₀, hU₀, hKU₀, hOne⟩ := mem_nhdsSet_iff_exists.mp h1'
  let P (x : M) := b x • c x
  refine ⟨P, U₀ ∩ O, ?_, hU₀.inter hO, fun _ hx => ⟨hKU₀ hx, hKG hx⟩,
    inter_subset_right, ?_, ?_⟩
  · apply contMDiff_of_tsupport
    intro x hx
    have hx' := (hSupport (tsupport_smul_subset_left b c hx)).2
    exact (b.contMDiff.contMDiffAt).smul (hc.contMDiffAt (c.open_source.mem_nhds hx'))
  · intro x hx
    change b x • c x = c x
    rw [show b x = 1 from hOne hx.1, one_smul]
  · intro x hx
    change b x • c x = 0
    have hx' : x ∈ Oᶜ := fun h => hx h.1
    rw [show b x = 0 from hzero (hcover hx'), zero_smul]

end ChartCutoff

private abbrev V (n : ℕ) := Fin n → ℝ
private abbrev J (n : ℕ) := 𝓘(ℝ, V n)

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (V n) M] [IsManifold (J n) ∞ M]

private theorem contDiff_dotProduct_pair :
    ContDiff ℝ ∞ (fun p : V n × V n => p.1 ⬝ᵥ p.2) := by
  simp only [dotProduct]
  apply ContDiff.sum
  intro i _
  let L : V n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact (L.contDiff.comp contDiff_fst).mul (L.contDiff.comp contDiff_snd)

/-- A cutoff coordinate map for a preferred chart. -/
theorem exists_smooth_cutoff_coordinate_map
    [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
    (p : M) {K G : Set M} (hK : IsCompact K) (hG : IsOpen G)
    (hKG : K ⊆ G ∩ (chartAt (V n) p).source) :
    ∃ (P : M → V n) (U : Set M), ContMDiff (J n) (J n) ∞ P ∧
      IsOpen U ∧ K ⊆ U ∧ U ⊆ G ∩ (chartAt (V n) p).source ∧
      EqOn P (chartAt (V n) p) U ∧ ∀ x ∉ G, P x = 0 :=
  exists_smooth_cutoff_coordinate_map_of_chart (chartAt (V n) p) contMDiffOn_chart hK hG hKG

/-- Smoothness of subtracting a linear combination of a smooth
coordinate map, with the coefficients included as variables. -/
theorem contMDiff_parameterized_cutoff_perturbation
    {f : M → ℝ} (hf : ContMDiff (J n) 𝓘(ℝ, ℝ) ∞ f)
    {P : M → V n} (hP : ContMDiff (J n) (J n) ∞ P) :
    ContMDiff ((J n).prod (J n)) 𝓘(ℝ, ℝ) ∞ (fun q : V n × M => f q.2 - q.1 ⬝ᵥ P q.2) := by
  have hdot : ContMDiff ((J n).prod (J n)) 𝓘(ℝ, ℝ) ∞ (fun p : V n × V n => p.1 ⬝ᵥ p.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contDiff_dotProduct_pair.contMDiff
  exact (hf.comp contMDiff_snd).sub (hdot.comp (contMDiff_fst.prodMk (hP.comp contMDiff_snd)))

/-- Near any coefficient, smooth cutoff perturbations preserve
nondegeneracy of all existing critical points on a compact
subset expressed in any one chart. -/
theorem eventually_cutoff_perturbation_nondegenerate_in_chart
    {f : M → ℝ} (hf : ContMDiff (J n) 𝓘(ℝ, ℝ) ∞ f)
    {P : M → V n} (hP : ContMDiff (J n) (J n) ∞ P)
    (q : M) {K : Set M} (hK : IsCompact K) (hKq : K ⊆ (chartAt (V n) q).source)
    (hMorse : ∀ x ∈ K, fderiv ℝ (f ∘ (chartAt (V n) q).symm) (chartAt (V n) q x) = 0 →
      IsUnit (morseHessianMatrix (f ∘ (chartAt (V n) q).symm) (chartAt (V n) q x)).det) :
    ∀ᶠ a : V n in 𝓝 (0 : V n), ∀ x ∈ K,
      let g := (fun y => f y - a ⬝ᵥ P y) ∘ (chartAt (V n) q).symm
      fderiv ℝ g (chartAt (V n) q x) = 0 → IsUnit (morseHessianMatrix g (chartAt (V n) q x)).det := by
  let c := chartAt (V n) q
  let F (a : V n) (y : V n) := f (c.symm y) - a ⬝ᵥ P (c.symm y)
  have hPre : ContMDiffOn ((J n).prod (J n)) ((J n).prod (J n)) ∞
      (fun z : V n × V n => (z.1, c.symm z.2)) (univ ×ˢ c.target) :=
    contMDiff_fst.contMDiffOn.prodMk
      (contMDiffOn_chart_symm.comp contMDiff_snd.contMDiffOn (fun _ h => h.2))
  have hF := (contMDiff_parameterized_cutoff_perturbation hf hP).comp_contMDiffOn hPre
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hF
  have hF' : ContDiffOn ℝ 2 (uncurry F) (univ ×ˢ c.target) :=
    (contMDiffOn_iff_contDiffOn.mp hF).of_le (by simp)
  have hZero : F 0 = f ∘ c.symm := by
    ext y
    simp [F]
  have hC : c '' K ⊆ c.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact c.map_source (hKq hx)
  have h := eventually_nondegenerate_critical_points_on_compact_chart isOpen_univ c.open_target
    (hK.image_of_continuousOn (c.continuousOn.mono hKq)) hC hF' (mem_univ (0 : V n))
    (by
      rw [hZero]
      rintro _ ⟨x, hx, rfl⟩
      exact hMorse x hx)
  filter_upwards [h] with a ha x hx
  exact ha (c x) (mem_image_of_mem c hx)

end

end Uniruledness.AbelianCover
