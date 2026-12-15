import Uniruledness.AbelianCover.FramedSurgeryAnnulus
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! The two native smooth parametrizations of the common surgery cylinder. -/

namespace Uniruledness.AbelianCover

open Metric Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {E V M A H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace H] [ChartedSpace H M]

private abbrev Sphere (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1
private abbrev Cylinder (E V : Type*) [NormedAddCommGroup E] [NormedAddCommGroup V] :=
  (ℝ × Sphere E) × Sphere V
private abbrev Model (m n : ℕ) := ((𝓘(ℝ, ℝ)).prod (𝓡 m)).prod (𝓡 n)

/-- The two annular parametrizations have the same open cylinder domain.
They are smooth in each direction, and they use the same signed
logarithmic radius. -/
theorem exists_framedSurgeryCylinder_charts
    (I : ModelWithCorners ℝ A H)
    {m n : ℕ} [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]
    (p₀ : Sphere E) (q₀ : Sphere V) (tube : OpenPartialHomeomorph (Sphere E × V) M)
    (hTube : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) I ∞ tube tube.source)
    (hTubeInv : ContMDiffOn I ((𝓡 m).prod (𝓘(ℝ, V))) ∞ tube.symm tube.target)
    {a b R : ℝ} (ha : 0 < a) (hab : a < b) (hbR : b ≤ R)
    (hSource : tube.source = univ ×ˢ ball (0 : V) R) :
    ∃ (F : OpenPartialHomeomorph (Cylinder E V) M)
      (G : OpenPartialHomeomorph (Cylinder E V) (E × Sphere V)),
      F.source = {z | z.1.1 ∈ Ioo (Real.log a) (Real.log b)} ∧ G.source = F.source ∧
      F.target = tube '' (univ ×ˢ {v : V | ‖v‖ ∈ Ioo a b}) ∧
      G.target = ({p : E | ‖p‖ ∈ Ioo a b} ×ˢ univ) ∧
      (∀ z, F z = tube (z.1.2, Real.exp z.1.1 • (z.2 : V))) ∧
      (∀ z, G z = (Real.exp z.1.1 • (z.1.2 : E), z.2)) ∧
      ContMDiffOn (Model m n) I ∞ F F.source ∧ ContMDiffOn I (Model m n) ∞ F.symm F.target ∧
      ContMDiffOn (Model m n) ((𝓘(ℝ, E)).prod (𝓡 n)) ∞ G G.source ∧
      ContMDiffOn ((𝓘(ℝ, E)).prod (𝓡 n)) (Model m n) ∞ G.symm G.target := by
  let L := logarithmicPolarAnnulus q₀ (Real.log a) (Real.log b)
  let Q := ((rearrangeSphereCylinder (E := E) (V := V)).symm).toOpenPartialHomeomorph
  let C := Q.trans ((OpenPartialHomeomorph.refl (Sphere E)).prod L)
  let F := C.trans tube
  let K := logarithmicPolarAnnulus p₀ (Real.log a) (Real.log b)
  let G := K.prod (OpenPartialHomeomorph.refl (Sphere V))
  have hL : L.target = {v : V | ‖v‖ ∈ Ioo a b} := by
    rw [show L.target = _ from logarithmicPolarAnnulus_target _ _ _, Real.exp_log ha,
      Real.exp_log (ha.trans hab)]
  have hCSource : C.source = {z | z.1.1 ∈ Ioo (Real.log a) (Real.log b)} := by
    rw [show C.source = univ ∩ Q ⁻¹' (univ ×ˢ L.source) from OpenPartialHomeomorph.trans_source Q _,
      univ_inter, show L.source = _ from logarithmicPolarAnnulus_source _ _ _]
    ext z
    exact ⟨fun h => h.2.1, fun h => ⟨mem_univ _, h, mem_univ _⟩⟩
  have hCTarget : C.target = univ ×ˢ {v : V | ‖v‖ ∈ Ioo a b} := by
    rw [show C.target = (univ ×ˢ L.target) ∩ _ from OpenPartialHomeomorph.trans_target Q _]
    simp only [show Q.target = univ from rfl, preimage_univ, inter_univ, hL]
  have hCSub : C.target ⊆ tube.source := by
    rw [hCTarget, hSource]
    exact prod_mono Subset.rfl fun v hv => by
      rw [mem_ball, dist_zero_right]
      exact hv.2.trans_le hbR
  have hFSource : F.source = C.source := by
    rw [show F.source = C.source ∩ C ⁻¹' tube.source from OpenPartialHomeomorph.trans_source C tube]
    exact inter_eq_left.mpr fun x hx => hCSub (C.map_source hx)
  have hFTarget : F.target = tube '' (univ ×ˢ {v : V | ‖v‖ ∈ Ioo a b}) := by
    rw [show F.target = tube '' (tube.source ∩ C.target) from OpenPartialHomeomorph.trans_target'' C tube,
      inter_eq_right.mpr hCSub, hCTarget]
  have hGSource : G.source = F.source := by
    rw [hFSource, hCSource]
    change (K.source ×ˢ univ) = _
    rw [show K.source = _ from logarithmicPolarAnnulus_source _ _ _]
    ext z
    exact ⟨fun h => h.1.1, fun h => ⟨⟨h, mem_univ _⟩, mem_univ _⟩⟩
  have hGTarget : G.target = {p : E | ‖p‖ ∈ Ioo a b} ×ˢ univ := by
    change K.target ×ˢ univ = _
    rw [show K.target = _ from logarithmicPolarAnnulus_target _ _ _, Real.exp_log ha, Real.exp_log (ha.trans hab)]
  refine ⟨F, G, hFSource.trans hCSource, hGSource, hFTarget, hGTarget, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · have hQ : ContMDiff (Model m n) ((𝓡 m).prod ((𝓘(ℝ, ℝ)).prod (𝓡 n))) ∞ Q :=
      ((contMDiff_snd.comp contMDiff_fst).prodMk ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd))
    have hL' : ContMDiff ((𝓡 m).prod ((𝓘(ℝ, ℝ)).prod (𝓡 n))) ((𝓡 m).prod (𝓘(ℝ, V))) ∞
        ((OpenPartialHomeomorph.refl (Sphere E)).prod L) :=
      contMDiff_id.prodMap (logarithmicPolarHomeomorph_contMDiff q₀)
    have hC : ContMDiff (Model m n) ((𝓡 m).prod (𝓘(ℝ, V))) ∞ C := hL'.comp hQ
    exact hTube.comp hC.contMDiffOn (fun z hz => hCSub (C.map_source (hFSource ▸ hz)))
  · have hQ : ContMDiff ((𝓡 m).prod ((𝓘(ℝ, ℝ)).prod (𝓡 n))) (Model m n) ∞ Q.symm :=
      (((contMDiff_fst.comp contMDiff_snd).prodMk contMDiff_fst).prodMk (contMDiff_snd.comp contMDiff_snd))
    have hL' : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) ((𝓡 m).prod ((𝓘(ℝ, ℝ)).prod (𝓡 n))) ∞
        ((OpenPartialHomeomorph.refl (Sphere E)).prod L).symm (univ ×ˢ L.target) :=
      contMDiffOn_id.prodMap ((logarithmicPolarHomeomorph_symm_contMDiffOn q₀).mono inter_subset_left)
    have hC : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) (Model m n) ∞ C.symm C.target := by
      apply hQ.comp_contMDiffOn
      exact hL'.mono inter_subset_left
    exact hC.comp (hTubeInv.mono inter_subset_left) (fun _ hz => hz.2)
  · exact ((logarithmicPolarHomeomorph_contMDiff p₀).prodMap contMDiff_id).contMDiffOn
  · exact ((logarithmicPolarHomeomorph_symm_contMDiffOn p₀).mono inter_subset_left).prodMap contMDiffOn_id

end

end Uniruledness.AbelianCover
