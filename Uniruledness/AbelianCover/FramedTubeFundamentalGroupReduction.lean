import Uniruledness.AbelianCover.FramedTubeSphereSurgeryClass
import Uniruledness.AbelianCover.FramedTubeExteriorFundamentalGroup
import Uniruledness.AbelianCover.FramedSurgeryCapTopology
import Uniruledness.AbelianCover.OpenOverlapKillGenerators
import Uniruledness.AbelianCover.HomotopicNormalGenerators

/-! An interior framed circle surgery kills a prescribed based loop
class. The basepoint moves to a parallel copy in the retained exterior. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology
open scoped Manifold

noncomputable section

universe u

variable {E V F H W X : Type u}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace W]
  [ChartedSpace H W] [T2Space W] [ConnectedSpace W] [LocallyPathConnectedSpace W]
  [TopologicalSpace X]
  {m n : ℕ} [Fact (finrank ℝ E = m + 1)] [Fact (finrank ℝ V = n + 1)]

private abbrev Sphere (E : Type u) [NormedAddCommGroup E] := sphere (0 : E) 1
private abbrev Cap (E V : Type u) [NormedAddCommGroup E] [NormedAddCommGroup V] (b : ℝ) :=
  {v : E × Sphere V | ‖v.1‖ < b}

set_option maxHeartbeats 6200000 in
/-- Interior surgery gives a surjection on fundamental groups that
kills the image of a map homotopic to a parametrization of the core.
The ambient basepoint is transported through the chosen homotopy to
the parallel copy where the loop bounds in the cap. -/
theorem exists_fundamentalGroup_surgery_surjection_killing_core
    (I : ModelWithCorners ℝ F H) (tube : OpenPartialHomeomorph (Sphere E × V) W)
    (hm : 0 < m) (hn : 1 < n) (q₀ : Sphere V)
    {a c b r : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hbr : b < r)
    (hTube : tube.source = univ ×ˢ ball (0 : V) r)
    (ρ : W → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b))
    (e : OpenPartialHomeomorph {z : W | a < ρ z} (Cap E V b))
    (hSource : e.source = {z | ρ z.val < b}) (hTarget : e.target = {z | a < ‖z.val.1‖})
    (f : C(X, W)) (p₀ : X) (s : C(X, Sphere E))
    (hFree : f.Homotopic (framedTubeTranslatedSphere tube hTube s 0
      (by simpa using ha.trans (hac.trans (hcb.trans hbr))))) :
    ∃ (x' : OpenOverlapGlue e) (L : FundamentalGroup W (f p₀) →* FundamentalGroup (OpenOverlapGlue e) x'),
      PathConnectedSpace (OpenOverlapGlue e) ∧ Surjective L ∧
      ∀ k : FundamentalGroup X p₀, L (FundamentalGroup.map f p₀ k) = 1 := by
  let U := {z : W | a < ρ z}
  let i : C(U, W) := ⟨Subtype.val, continuous_subtype_val⟩
  let j : C(U, OpenOverlapGlue e) := ⟨openOverlapGlueInl e, (openOverlapGlueInl_isOpenEmbedding e).continuous⟩
  let v : V := c • q₀.val
  have hv : ‖v‖ = c := by simp [v, norm_smul, Real.norm_eq_abs, abs_of_pos (ha.trans hac), norm_eq_of_mem_sphere]
  have hvr : ‖v‖ < r := hv ▸ hcb.trans hbr
  have hvb : ‖v‖ ≤ b := hv ▸ hcb.le
  let g₀ := framedTubeTranslatedSphere tube hTube s v hvr
  have hRad (z : X) : ρ (g₀ z) = c := (hRadius (s z) v hvb).trans hv
  have hIn (z : X) : g₀ z ∈ U := by change a < ρ (g₀ z); rw [hRad]; exact hac
  let g : C(X, U) := ⟨fun z => ⟨g₀ z, hIn z⟩, g₀.continuous.subtype_mk hIn⟩
  have hEdge (z : X) : g z ∈ e.source := by
    rw [hSource]
    change ρ (g₀ z) < b
    rw [hRad]
    exact hcb
  have hHom : f.Homotopic (i.comp g) := hFree.trans (framedTubeTranslatedSphere_homotopic_core tube hTube s v hvr)
  obtain ⟨D, hD⟩ := fundamentalGroup_maps_conjugate_of_homotopy hHom.some p₀
  let G := MulEquiv.ofBijective (FundamentalGroup.map i (g p₀))
    (framedTube_radialExterior_fundamentalGroup_bijective (m := m) I tube hn q₀ ha hac hcb hbr
      hTube ρ hρ hRadius hBelow (g p₀))
  letI : PathConnectedSpace W := PathConnectedSpace.of_locallyPathConnectedSpace
  have hDim : 1 < finrank ℝ V := by rw [Fact.out (p := finrank ℝ V = n + 1)]; omega
  letI : PathConnectedSpace U := ⟨⟨g p₀⟩, fun x y =>
    framedTube_radialExterior_joined tube ha hac hcb hbr hTube ρ hρ hRadius hBelow hDim x y
      (PathConnectedSpace.joined _ _)⟩
  letI : SimplyConnectedSpace (Cap E V b) := framedSurgeryCap_simplyConnected hn q₀ (ha.trans (hac.trans hcb))
  have hE : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, Fact.out (p := finrank ℝ E = m + 1)]
    exact_mod_cast (show 1 < m + 1 by omega)
  let J := FundamentalGroup.map j (g p₀)
  have hJ : Surjective J := framedSurgery_fundamentalGroup_surjective_from_retained hn q₀ hE
    (s p₀) ha (hac.trans hcb) e hTarget (g p₀) (hEdge p₀)
  let L := J.comp (G.symm.toMonoidHom.comp D.toMonoidHom)
  refine ⟨j (g p₀), L, openOverlapGlue_pathConnected_of_pathConnected_pieces e ⟨g p₀, hEdge p₀⟩,
    hJ.comp (G.symm.surjective.comp D.surjective), ?_⟩
  intro k
  have he : D (FundamentalGroup.map f p₀ k) = G (FundamentalGroup.map g p₀ k) := by
    change D (FundamentalGroup.map f p₀ k) =
      ((FundamentalGroup.map i (g p₀)).comp (FundamentalGroup.map g p₀)) k
    rw [← fundamentalGroup_map_comp']
    exact DFunLike.congr_fun hD k
  change J (G.symm (D (FundamentalGroup.map f p₀ k))) = 1
  rw [he, G.symm_apply_apply]
  exact openOverlapGlue_kills_fundamentalGroup_range e g hEdge p₀ k

end

end Uniruledness.AbelianCover
