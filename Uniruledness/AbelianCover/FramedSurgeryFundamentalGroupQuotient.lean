import Uniruledness.AbelianCover.FramedTubeFundamentalGroupReduction
import Uniruledness.AbelianCover.TransportedLoopNormalClosure

/-! Fundamental-group transport through a framed surgery with a
basepoint in the retained piece. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology Path.Homotopic.Quotient
open scoped Manifold

noncomputable section

universe u

variable {E V F H W : Type u}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace W]
  [ChartedSpace H W] [T2Space W] [ConnectedSpace W] [LocallyPathConnectedSpace W]
  {m n : ℕ} [Fact (finrank ℝ E = m + 1)] [Fact (finrank ℝ V = n + 1)]

private abbrev Sphere (E : Type u) [NormedAddCommGroup E] := sphere (0 : E) 1
private abbrev Cap (E V : Type u) [NormedAddCommGroup E] [NormedAddCommGroup V] (b : ℝ) :=
  {v : E × Sphere V | ‖v.1‖ < b}

set_option maxHeartbeats 6500000 in
/-- The surgery quotient at a basepoint in the retained region
agrees with the inclusion of that region, is surjective, and kills
each transported loop in the core. -/
theorem exists_framedSurgery_fundamentalGroup_quotient
    (I : ModelWithCorners ℝ F H) (tube : OpenPartialHomeomorph (Sphere E × V) W)
    (hm : 0 < m) (hn : 1 < n) (p₀ : Sphere E) (q₀ : Sphere V)
    {a c b r : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hbr : b < r)
    (hTube : tube.source = univ ×ˢ ball (0 : V) r)
    (ρ : W → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b))
    (e : OpenPartialHomeomorph {z : W | a < ρ z} (Cap E V b))
    (hSource : e.source = {z | ρ z.val < b}) (hTarget : e.target = {z | a < ‖z.val.1‖})
    (x : {z : W | a < ρ z}) :
    let U := {z : W | a < ρ z}
    let i : C(U, W) := ⟨Subtype.val, continuous_subtype_val⟩
    let j : C(U, OpenOverlapGlue e) := ⟨openOverlapGlueInl e, (openOverlapGlueInl_isOpenEmbedding e).continuous⟩
    let f := framedTubeTranslatedSphere tube hTube (ContinuousMap.id (Sphere E)) 0
      (by simpa using ha.trans (hac.trans (hcb.trans hbr)))
    ∃ L : FundamentalGroup W x.val →* FundamentalGroup (OpenOverlapGlue e) (j x),
      PathConnectedSpace U ∧ PathConnectedSpace (OpenOverlapGlue e) ∧ Surjective L ∧
      L.comp (FundamentalGroup.map i x) = FundamentalGroup.map j x ∧
      ∀ (s : Path x.val (f p₀)) (k : Path p₀ p₀),
        L (transportedLoop s (k.map f.continuous)) = 1 := by
  intro U i j f
  let v : V := c • q₀.val
  have hv : ‖v‖ = c := by simp [v, norm_smul, Real.norm_eq_abs, abs_of_pos (ha.trans hac), norm_eq_of_mem_sphere]
  have hvr : ‖v‖ < r := hv ▸ hcb.trans hbr
  have hvb : ‖v‖ ≤ b := hv ▸ hcb.le
  let g₀ := framedTubeTranslatedSphere tube hTube (ContinuousMap.id (Sphere E)) v hvr
  have hRad (z : Sphere E) : ρ (g₀ z) = c := (hRadius z v hvb).trans hv
  have hIn (z : Sphere E) : g₀ z ∈ U := by change a < ρ (g₀ z); rw [hRad]; exact hac
  let g : C(Sphere E, U) := ⟨fun z => ⟨g₀ z, hIn z⟩, g₀.continuous.subtype_mk hIn⟩
  have hEdge (z : Sphere E) : g z ∈ e.source := by
    rw [hSource]
    change ρ (g₀ z) < b
    rw [hRad]
    exact hcb
  have hHom : f.Homotopic (i.comp g) := framedTubeTranslatedSphere_homotopic_core tube hTube _ v hvr
  letI : PathConnectedSpace W := PathConnectedSpace.of_locallyPathConnectedSpace
  have hDim : 1 < finrank ℝ V := by rw [Fact.out (p := finrank ℝ V = n + 1)]; omega
  let hPath : PathConnectedSpace U := ⟨⟨x⟩, fun y z =>
    framedTube_radialExterior_joined tube ha hac hcb hbr hTube ρ hρ hRadius hBelow hDim y z
      (PathConnectedSpace.joined _ _)⟩
  letI := hPath
  letI : SimplyConnectedSpace (Cap E V b) := framedSurgeryCap_simplyConnected hn q₀ (ha.trans (hac.trans hcb))
  have hE : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, Fact.out (p := finrank ℝ E = m + 1)]
    exact_mod_cast (show 1 < m + 1 by omega)
  let τ := PathConnectedSpace.somePath x (g p₀)
  have hJ₀ : Surjective (FundamentalGroup.map j (g p₀)) :=
    framedSurgery_fundamentalGroup_surjective_from_retained hn q₀ hE p₀
      ha (hac.trans hcb) e hTarget (g p₀) (hEdge p₀)
  let J := FundamentalGroup.map j x
  have hJ : Surjective J := fundamentalGroup_map_surjective_along_path j τ.symm hJ₀
  let K := FundamentalGroup.map i x
  let A := MulEquiv.ofBijective K (framedTube_radialExterior_fundamentalGroup_bijective (m := m)
    I tube hn q₀ ha hac hcb hbr hTube ρ hρ hRadius hBelow x)
  let L := J.comp A.symm.toMonoidHom
  have hComp : L.comp K = J := by
    apply MonoidHom.ext
    intro a
    exact congrArg J (A.symm_apply_apply a)
  refine ⟨L, hPath, openOverlapGlue_pathConnected_of_pathConnected_pieces e ⟨g p₀, hEdge p₀⟩,
    hJ.comp A.symm.surjective, hComp, ?_⟩
  intro s k
  let H := hHom.some
  let γ : Path x.val (f p₀) := (τ.map i.continuous).trans (H.evalAt p₀).symm
  have hJoin : (γ.trans (H.evalAt p₀)).Homotopic (τ.map i.continuous) := by
    apply Path.Homotopic.Quotient.eq.mp
    simp [γ, mk_trans, mk_symm, trans_assoc]
  have hTransport : transportedLoop γ (k.map f.continuous) =
      K (transportedLoop τ (k.map g.continuous)) := by
    rw [fundamentalGroup_map_transportedLoop, Path.map_map k g.continuous i.continuous]
    rw [← transportedLoop_eq_of_free_homotopy H p₀ k γ]
    unfold transportedLoop
    simp only [mk_trans, mk_symm, Path.Homotopic.Quotient.eq.mpr hJoin]
  have hKill : L (transportedLoop γ (k.map f.continuous)) = 1 := by
    rw [hTransport, ← MonoidHom.comp_apply, hComp, fundamentalGroup_map_transportedLoop,
      Path.map_map k g.continuous j.continuous]
    unfold transportedLoop
    rw [← fundamentalGroup_conjugate_fromPath]
    have hk : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (k.map (j.comp g).continuous)) = 1 := by
      exact openOverlapGlue_kills_fundamentalGroup_range e g hEdge p₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk k))
    rw [hk, map_one]
  have hMem : transportedLoop γ (k.map f.continuous) ∈ L.ker := hKill
  exact (transportedLoop_mem_normal_iff L.ker γ s (k.map f.continuous)).mp hMem

end

end Uniruledness.AbelianCover
