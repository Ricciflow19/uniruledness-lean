import Uniruledness.AbelianCover.SlideCircleHomotopyAfterSurgery
import Uniruledness.AbelianCover.FramedCircleTubeTransport
import Uniruledness.AbelianCover.AlignedCircleSurgeryDiffeomorphism

/-! On the retained surgery manifold, a slide relation yields an
ambiently aligned framing of the new attaching circle. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology Path.Homotopic.Quotient
open scoped Manifold ContDiff

noncomputable section

private abbrev Sphere (E : Type) [NormedAddCommGroup E] := sphere (0 : E) 1
private abbrev Cap (E V : Type) [NormedAddCommGroup E] [NormedAddCommGroup V] (b : ℝ) :=
  {v : E × Sphere V | ‖v.1‖ < b}
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)

variable {E V F H W D Y : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace W]
  [ChartedSpace H W] [T2Space W] [ConnectedSpace W] [LocallyPathConnectedSpace W]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace Y] [ChartedSpace D Y] [IsManifold (J D) ∞ Y] [SecondCountableTopology Y]
  {m n : ℕ} [Fact (finrank ℝ E = m + 1)] [Fact (finrank ℝ V = n + 1)]

set_option maxHeartbeats 6300000 in
/-- If the original and slid circles are represented by disjoint
framed cores after surgery on the retained circle, the slid core
has a framing aligned with the original. The aligning map fixes
a neighborhood of any prescribed closed part of the other link. -/
theorem exists_aligned_framing_of_slide_after_retained_surgery
    (I : ModelWithCorners ℝ F H) (tube : OpenPartialHomeomorph (Sphere E × V) W)
    (hm : 0 < m) (hn : 1 < n) (p₀ : Sphere E) (q₀ : Sphere V)
    {a c b r : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hbr : b < r)
    (hTube : tube.source = univ ×ˢ ball (0 : V) r)
    (ρ : W → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b))
    (e : OpenPartialHomeomorph {z : W | a < ρ z} (Cap E V b))
    (hSource : e.source = {z | ρ z.val < b}) (hTarget : e.target = {z | a < ‖z.val.1‖})
    {d : ℕ} (hd : 4 < d + 1)
    [ChartedSpace (Euc (d + 1)) (OpenOverlapGlue e)]
    [IsManifold (J (Euc (d + 1))) ∞ (OpenOverlapGlue e)]
    [T2Space (OpenOverlapGlue e)] [CompactSpace (OpenOverlapGlue e)]
    (hOrient : PositiveJacobianAtlas (J (Euc (d + 1))) (OpenOverlapGlue e))
    (x : {z : W | a < ρ z})
    (f g : C(Circle, {z : W | a < ρ z})) (p : Path x (f 1)) (q : Path x (g 1))
    (k : Path p₀ p₀) (s : Path x.val (tube (p₀, 0)))
    (A B : FramedInteriorCircleTube (J (Euc (d + 1))) (OpenOverlapGlue e) d)
    (hCoreA : ∀ z : Circle, A.core z = openOverlapGlueInl e (f z))
    (hCoreB : ∀ z : Circle, B.core z = openOverlapGlueInl e (g z))
    (hDisj : Disjoint A.tube.target B.tube.target)
    (n₀ n₁ : Euc d) (hn₀ : ‖n₀‖ = 1) (hn₁ : ‖n₁‖ = 1)
    {h : Y → OpenOverlapGlue e} (hh : ContMDiff (J D) (J (Euc (d + 1))) ∞ h)
    (hObsDim : 2 + finrank ℝ D < d + 1)
    {Q : Set (OpenOverlapGlue e)} (hQ : IsClosed Q) (hQh : Q ⊆ range h)
    (hA : ∀ z : Circle, A.core z ∉ Q) (hB : ∀ z : Circle, B.core z ∉ Q) :
    let U := {z : W | a < ρ z}
    let i : C(U, W) := ⟨Subtype.val, continuous_subtype_val⟩
    let core := framedTubeTranslatedSphere tube hTube (ContinuousMap.id (Sphere E)) 0
      (by simpa using ha.trans (hac.trans (hcb.trans hbr)))
    RelatorSlide {transportedLoop s (k.map core.continuous)}
      (FundamentalGroup.map i x (transportedLoop p (fundamentalCircleLoop.map f.continuous)))
      (FundamentalGroup.map i x (transportedLoop q (fundamentalCircleLoop.map g.continuous))) →
    ∃ Z : Set (OpenOverlapGlue e), IsOpen Z ∧ Q ⊆ Z ∧
      ∃ C : OpenOverlapGlue e ≃ₘ^∞⟮J (Euc (d + 1)), J (Euc (d + 1))⟯ OpenOverlapGlue e,
      ∃ B' : FramedInteriorCircleTube (J (Euc (d + 1))) (OpenOverlapGlue e) d,
        EqOn C id Z ∧ B'.core = B.core ∧ B'.radius = A.radius ∧
        ∀ z v, C (A.tube (z, v)) = B'.tube (z, v) := by
  intro U i core hSlide
  have hHom := framedSurgery_circle_homotopic_of_relatorSlide I tube hm hn p₀ q₀
    ha hac hcb hbr hTube ρ hρ hRadius hBelow e hSource hTarget x f g p q k s hSlide
  let j : C(U, OpenOverlapGlue e) := ⟨openOverlapGlueInl e, (openOverlapGlueInl_isOpenEmbedding e).continuous⟩
  have hf : A.core = j.comp f := ContinuousMap.ext hCoreA
  have hg : B.core = j.comp g := ContinuousMap.ext hCoreB
  have hRel : A.core.Homotopic B.core := hf.symm ▸ hg.symm ▸ hHom
  exact exists_aligned_framing_of_homotopic_framed_cores_fixing_neighborhood
    hd hOrient A B hDisj n₀ n₁ hn₀ hn₁ hRel hh hObsDim hQ hQh hA hB

set_option maxHeartbeats 5800000 in
/-- After the surgery on the retained circle, surgery on the original
framed circle is diffeomorphic to surgery on the slid circle with
the transported framing. The comparison fixes a neighborhood of
the marked part of the remaining attaching link in the exterior. -/
theorem exists_diffeomorphic_circle_surgeries_after_retained_slide
    (I : ModelWithCorners ℝ F H) (tube : OpenPartialHomeomorph (Sphere E × V) W)
    (hm : 0 < m) (hn : 1 < n) (p₀ : Sphere E) (q₀ : Sphere V)
    {a c b r : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hbr : b < r)
    (hTube : tube.source = univ ×ˢ ball (0 : V) r)
    (ρ : W → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b))
    (e : OpenPartialHomeomorph {z : W | a < ρ z} (Cap E V b))
    (hSource : e.source = {z | ρ z.val < b}) (hTarget : e.target = {z | a < ‖z.val.1‖})
    {d : ℕ} (hd : 4 < d + 2)
    [ChartedSpace (Euc (d + 2)) (OpenOverlapGlue e)]
    [IsManifold (J (Euc (d + 2))) ∞ (OpenOverlapGlue e)]
    [T2Space (OpenOverlapGlue e)] [CompactSpace (OpenOverlapGlue e)]
    (hOrient : PositiveJacobianAtlas (J (Euc (d + 2))) (OpenOverlapGlue e))
    (x : {z : W | a < ρ z})
    (f g : C(Circle, {z : W | a < ρ z})) (p : Path x (f 1)) (q : Path x (g 1))
    (k : Path p₀ p₀) (s : Path x.val (tube (p₀, 0)))
    (A B : FramedInteriorCircleTube (J (Euc (d + 2))) (OpenOverlapGlue e) (d + 1))
    (hCoreA : ∀ z : Circle, A.core z = openOverlapGlueInl e (f z))
    (hCoreB : ∀ z : Circle, B.core z = openOverlapGlueInl e (g z))
    (hDisj : Disjoint A.tube.target B.tube.target)
    (n₀ n₁ : Euc (d + 1)) (hn₀ : ‖n₀‖ = 1) (hn₁ : ‖n₁‖ = 1)
    {h : Y → OpenOverlapGlue e} (hh : ContMDiff (J D) (J (Euc (d + 2))) ∞ h)
    (hObsDim : 2 + finrank ℝ D < d + 2)
    {Q : Set (OpenOverlapGlue e)} (hQ : IsClosed Q) (hQh : Q ⊆ range h)
    (hA : ∀ z : Circle, A.core z ∉ Q) (hB : ∀ z : Circle, B.core z ∉ Q)
    (qCap : sphere (0 : Euc (d + 1)) 1) {a' c' b' : ℝ}
    (ha' : 0 < a') (hac' : a' < c') (hcb' : c' < b') (hb' : b' < A.radius) :
    let U := {z : W | a < ρ z}
    let i : C(U, W) := ⟨Subtype.val, continuous_subtype_val⟩
    let core := framedTubeTranslatedSphere tube hTube (ContinuousMap.id (Sphere E)) 0
      (by simpa using ha.trans (hac.trans (hcb.trans hbr)))
    RelatorSlide {transportedLoop s (k.map core.continuous)}
      (FundamentalGroup.map i x (transportedLoop p (fundamentalCircleLoop.map f.continuous)))
      (FundamentalGroup.map i x (transportedLoop q (fundamentalCircleLoop.map g.continuous))) →
    ∃ Z : Set (OpenOverlapGlue e), IsOpen Z ∧ Q ⊆ Z ∧
      ∃ C : OpenOverlapGlue e ≃ₘ^∞⟮J (Euc (d + 2)), J (Euc (d + 2))⟯ OpenOverlapGlue e,
      ∃ B' : FramedInteriorCircleTube (J (Euc (d + 2))) (OpenOverlapGlue e) (d + 1),
        EqOn C id Z ∧ B'.core = B.core ∧ B'.radius = A.radius ∧
        FramedCircleSurgeryComparison A B' C a' b' := by
  intro U i core hSlide
  obtain ⟨Z, hZ, hQZ, C, B', hFix, hCore, hRad, hAlign⟩ :=
    exists_aligned_framing_of_slide_after_retained_surgery I tube hm hn p₀ q₀ ha hac hcb hbr hTube
      ρ hρ hRadius hBelow e hSource hTarget hd hOrient x f g p q k s A B hCoreA hCoreB hDisj
      n₀ n₁ hn₀ hn₁ hh hObsDim hQ hQh hA hB hSlide
  refine ⟨Z, hZ, hQZ, C, B', hFix, hCore, hRad, ?_⟩
  exact exists_diffeomorphic_circle_surgeries_of_aligned_framings
    A B' C qCap ha' hac' hcb' hb' (hRad.symm ▸ hb') (fun z v _ => hAlign z v)

end

end Uniruledness.AbelianCover
