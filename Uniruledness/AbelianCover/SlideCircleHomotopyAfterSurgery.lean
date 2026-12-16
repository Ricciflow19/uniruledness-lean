import Uniruledness.AbelianCover.RelatorSlideAfterSurgery
import Uniruledness.AbelianCover.FreeHomotopyOfTransportedCircleClasses

/-! A slide relation for two actual attaching circles implies a
free homotopy of their images after surgery on the retained core. -/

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

set_option maxHeartbeats 4900000 in
/-- After surgery on the retained core, attaching circles related
by its based slide relator are freely homotopic as parametrized
circle maps, with arbitrary reference paths in the exterior. -/
theorem framedSurgery_circle_homotopic_of_relatorSlide
    (I : ModelWithCorners ℝ F H) (tube : OpenPartialHomeomorph (Sphere E × V) W)
    (hm : 0 < m) (hn : 1 < n) (p₀ : Sphere E) (q₀ : Sphere V)
    {a c b r : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hbr : b < r)
    (hTube : tube.source = univ ×ˢ ball (0 : V) r)
    (ρ : W → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b))
    (e : OpenPartialHomeomorph {z : W | a < ρ z} (Cap E V b))
    (hSource : e.source = {z | ρ z.val < b}) (hTarget : e.target = {z | a < ‖z.val.1‖})
    (x : {z : W | a < ρ z})
    (f g : C(Circle, {z : W | a < ρ z})) (p : Path x (f 1)) (q : Path x (g 1))
    (k : Path p₀ p₀) (s : Path x.val (tube (p₀, 0))) :
    let U := {z : W | a < ρ z}
    let i : C(U, W) := ⟨Subtype.val, continuous_subtype_val⟩
    let j : C(U, OpenOverlapGlue e) := ⟨openOverlapGlueInl e, (openOverlapGlueInl_isOpenEmbedding e).continuous⟩
    let core := framedTubeTranslatedSphere tube hTube (ContinuousMap.id (Sphere E)) 0
      (by simpa using ha.trans (hac.trans (hcb.trans hbr)))
    RelatorSlide {transportedLoop s (k.map core.continuous)}
      (FundamentalGroup.map i x (transportedLoop p (fundamentalCircleLoop.map f.continuous)))
      (FundamentalGroup.map i x (transportedLoop q (fundamentalCircleLoop.map g.continuous))) →
    (j.comp f).Homotopic (j.comp g) := by
  intro U i j core hSlide
  obtain ⟨L, _, _, _, hL, hKills⟩ := exists_framedSurgery_fundamentalGroup_quotient I tube
    hm hn p₀ q₀ ha hac hcb hbr hTube ρ hρ hRadius hBelow e hSource hTarget x
  have hMap (w : FundamentalGroup U x) : L (FundamentalGroup.map i x w) = FundamentalGroup.map j x w :=
    DFunLike.congr_fun hL w
  have hEq := hSlide.map_eq_of_retained_eq_one L (by
    intro w hw
    rw [mem_singleton_iff.mp hw]
    exact hKills s k)
  rw [hMap, hMap, fundamentalGroup_map_transportedLoop, fundamentalGroup_map_transportedLoop,
    Path.map_map, Path.map_map] at hEq
  exact circle_homotopic_of_equal_transported_classes (p.map j.continuous) (q.map j.continuous) hEq

end

end Uniruledness.AbelianCover
