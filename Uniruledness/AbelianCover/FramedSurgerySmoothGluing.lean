import Uniruledness.AbelianCover.FramedSurgeryCompactGluing
import Uniruledness.AbelianCover.OpenOverlapManifold

/-! The smooth atlas of the compact framed surgery gluing. -/

namespace Uniruledness.AbelianCover

open Metric Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

universe u

variable {E V M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [T2Space M] [CompactSpace M]

private abbrev Sphere (E : Type u) [NormedAddCommGroup E] := sphere (0 : E) 1
private abbrev HandleModel (E : Type u) (n : ℕ) := E × EuclideanSpace ℝ (Fin n)

/-- A smooth framed tube in a compact manifold gives a compact Hausdorff
smooth surgery manifold, with the atlas induced from the two pieces. -/
theorem exists_framedSurgery_compact_smooth
    {m n : ℕ} [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]
    [ChartedSpace (HandleModel E n) M] [IsManifold 𝓘(ℝ, HandleModel E n) ∞ M]
    (p₀ : Sphere E) (q₀ : Sphere V) (tube : OpenPartialHomeomorph (Sphere E × V) M)
    (hTubeSmooth : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) 𝓘(ℝ, HandleModel E n) ∞ tube tube.source)
    (hTubeInvSmooth : ContMDiffOn 𝓘(ℝ, HandleModel E n) ((𝓡 m).prod (𝓘(ℝ, V))) ∞ tube.symm tube.target)
    {a c b r : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hbr : b < r)
    (hTube : tube.source = univ ×ˢ ball (0 : V) r) :
    ∃ (ρ : M → ℝ) (hρ : Continuous ρ),
      let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
      let D : Opens (E × Sphere V) := ⟨{x | ‖x.1‖ < b}, isOpen_lt continuous_fst.norm continuous_const⟩
      ∃ e : OpenPartialHomeomorph U D,
        e.source = {x | ρ x.1 < b} ∧ e.target = {y | a < ‖y.1.1‖} ∧
        letI : ChartedSpace (HandleModel E n) D :=
          inferInstanceAs (ChartedSpace (ModelProd E (EuclideanSpace ℝ (Fin n))) D)
        letI := openOverlapChartedSpace (E := HandleModel E n) e
        CompactSpace (OpenOverlapGlue e) ∧ T2Space (OpenOverlapGlue e) ∧
          IsManifold 𝓘(ℝ, HandleModel E n) ∞ (OpenOverlapGlue e) := by
  obtain ⟨ρ, hρ, e, _, hs, ht, _, _, _, hf, hi, hc, hh⟩ :=
    exists_framedSurgery_compactHausdorff (m := m) (n := n) 𝓘(ℝ, HandleModel E n) p₀ q₀ tube
      hTubeSmooth hTubeInvSmooth ha hac hcb hbr hTube
  let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
  let D : Opens (E × Sphere V) := ⟨{x | ‖x.1‖ < b}, isOpen_lt continuous_fst.norm continuous_const⟩
  let : IsManifold ((𝓘(ℝ, E)).prod (𝓡 n)) ∞ (E × Sphere V) := IsManifold.prod E (Sphere V)
  have hDNative : IsManifold ((𝓘(ℝ, E)).prod (𝓡 n)) ∞ D := inferInstance
  let : ChartedSpace (HandleModel E n) D :=
    inferInstanceAs (ChartedSpace (ModelProd E (EuclideanSpace ℝ (Fin n))) D)
  have hf' : ContMDiffOn 𝓘(ℝ, HandleModel E n) 𝓘(ℝ, HandleModel E n) ∞ (e : U → D) e.source := by
    rw [show 𝓘(ℝ, HandleModel E n) = (𝓘(ℝ, E)).prod (𝓡 n) from modelWithCornersSelf_prod] at hf ⊢
    exact hf
  have hi' : ContMDiffOn 𝓘(ℝ, HandleModel E n) 𝓘(ℝ, HandleModel E n) ∞ (e.symm : D → U) e.target := by
    rw [show 𝓘(ℝ, HandleModel E n) = (𝓘(ℝ, E)).prod (𝓡 n) from modelWithCornersSelf_prod] at hi ⊢
    exact hi
  have hD : IsManifold 𝓘(ℝ, HandleModel E n) ∞ D := by
    rw [show 𝓘(ℝ, HandleModel E n) = (𝓘(ℝ, E)).prod (𝓡 n) from modelWithCornersSelf_prod]
    exact hDNative
  exact ⟨ρ, hρ, e, hs, ht, hc, hh, openOverlapGlue_isManifold e hf' hi'⟩

end

end Uniruledness.AbelianCover
