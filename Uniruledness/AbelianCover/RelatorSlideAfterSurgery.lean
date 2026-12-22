import Uniruledness.AbelianCover.FramedSurgeryFundamentalGroupQuotient
import Uniruledness.AbelianCover.RelatorSlidesInTrivialPresentation

/-! After surgery on the retained attaching circle, the original
and slid exterior loops are homotopic. -/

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

set_option maxHeartbeats 4500000 in
/-- Two attaching loops in the common exterior, whose classes
differ by a slide over the framed core, become homotopic through
based loops after surgery on that core. -/
theorem framedSurgery_homotopic_of_relatorSlide
    (I : ModelWithCorners ℝ F H) (tube : OpenPartialHomeomorph (Sphere E × V) W)
    (hm : 0 < m) (hn : 1 < n) (p₀ : Sphere E) (q₀ : Sphere V)
    {a c b r : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hbr : b < r)
    (hTube : tube.source = univ ×ˢ ball (0 : V) r)
    (ρ : W → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b))
    (e : OpenPartialHomeomorph {z : W | a < ρ z} (Cap E V b))
    (hSource : e.source = {z | ρ z.val < b}) (hTarget : e.target = {z | a < ‖z.val.1‖})
    (x : {z : W | a < ρ z}) (p q : Path x x)
    (k : Path p₀ p₀)
    (s : Path x.val (tube (p₀, 0))) :
    let U := {z : W | a < ρ z}
    let i : C(U, W) := ⟨Subtype.val, continuous_subtype_val⟩
    let j : C(U, OpenOverlapGlue e) := ⟨openOverlapGlueInl e, (openOverlapGlueInl_isOpenEmbedding e).continuous⟩
    let f := framedTubeTranslatedSphere tube hTube (ContinuousMap.id (Sphere E)) 0
      (by simpa using ha.trans (hac.trans (hcb.trans hbr)))
    RelatorSlide {transportedLoop s (k.map f.continuous)}
      (FundamentalGroup.fromPath (mk (p.map i.continuous)))
      (FundamentalGroup.fromPath (mk (q.map i.continuous))) →
    (p.map j.continuous).Homotopic (q.map j.continuous) := by
  intro U i j f hSlide
  obtain ⟨L, _, _, _, hL, hKills⟩ := exists_framedSurgery_fundamentalGroup_quotient I tube
    hm hn p₀ q₀ ha hac hcb hbr hTube ρ hρ hRadius hBelow e hSource hTarget x
  have hp (v : Path x x) : L (FundamentalGroup.fromPath (mk (v.map i.continuous))) =
      FundamentalGroup.fromPath (mk (v.map j.continuous)) :=
    DFunLike.congr_fun hL (FundamentalGroup.fromPath (mk v))
  have hEq := hSlide.map_eq_of_retained_eq_one L (by
    intro w hw
    rw [mem_singleton_iff.mp hw]
    exact hKills s k)
  rw [hp p, hp q] at hEq
  exact Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath hEq)

end

end Uniruledness.AbelianCover
