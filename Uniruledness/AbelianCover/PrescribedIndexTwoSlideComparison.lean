import Uniruledness.AbelianCover.PrescribedFramedCircleSurgeryTransport
import Uniruledness.AbelianCover.SlideFramingAfterRetainedSurgery

/-! The comparison after a retained index-two surgery applies to a
specified second surgery, with its exact cutoff and cap kept in the
diffeomorphism of the resulting levels. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev V := Euc 5
private abbrev L := J (Euc 6)
private abbrev Q := sphere (0 : V) 1
private abbrev Tube (X : Type) [TopologicalSpace X] [ChartedSpace (Euc 6) X] :=
  FramedInteriorCircleTube L X 5

variable {M P Y E : Type}
  [TopologicalSpace M] [ChartedSpace (Euc 6) M] [T2Space M] [ConnectedSpace M] [LocallyPathConnectedSpace M]
  [TopologicalSpace P] [ChartedSpace (Euc 6) P] [IsManifold L ∞ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold (J E) ∞ Y] [SecondCountableTopology Y]

local instance prescribedIndexTwoSlideCircleDimension : Fact (finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩
local instance prescribedIndexTwoSlideNormalDimension : Fact (finrank ℝ V = 4 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

set_option maxHeartbeats 20700000 in
set_option synthInstance.maxHeartbeats 320000 in
/-- Once the retained surgery has been performed, a relator slide
gives a diffeomorphism from the specified second surgery to the
surgery on the slid circle with its transported framing. The
comparison respects the original cap coordinates. -/
theorem exists_prescribed_circle_surgery_comparison_after_retained_indexTwo_slide
    (T : Tube M) {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hab₀ : a₀ < b₀) (hb₀ : b₀ < T.radius)
    (ρ₀ : M → ℝ) (hρ₀ : Continuous ρ₀)
    (hRadius₀ : ∀ p v, ‖v‖ ≤ b₀ → ρ₀ (T.tube (p, v)) = ‖v‖)
    (hBelow₀ : ρ₀ ⁻¹' Iio b₀ = T.tube '' (univ ×ˢ ball (0 : V) b₀))
    (e₀ : OpenPartialHomeomorph {x : M // a₀ < ρ₀ x} (circleSurgeryCap 4 b₀))
    (hES₀ : e₀.source = {x | ρ₀ x.val < b₀}) (hET₀ : e₀.target = {y | a₀ < ‖y.val.1‖})
    [ChartedSpace (Euc 6) (OpenOverlapGlue e₀)] [IsManifold L ∞ (OpenOverlapGlue e₀)]
    [T2Space (OpenOverlapGlue e₀)] [CompactSpace (OpenOverlapGlue e₀)]
    (hOrient : PositiveJacobianAtlas L (OpenOverlapGlue e₀))
    (H : P ≃ₘ^∞⟮L, L⟯ OpenOverlapGlue e₀) (A : Tube P) (B : Tube (OpenOverlapGlue e₀))
    (x : {z : M // a₀ < ρ₀ z})
    (f g : C(Circle, {z : M // a₀ < ρ₀ z})) (p : Path x (f 1)) (q : Path x (g 1))
    (k : Path (1 : Circle) 1) (s : Path x.val (T.tube (1, 0)))
    (hCoreA : ∀ z, H (A.core z) = openOverlapGlueInl e₀ (f z))
    (hCoreB : ∀ z, B.core z = openOverlapGlueInl e₀ (g z))
    (hDisj : Disjoint (A.map_to_diffeomorph H).tube.target B.tube.target)
    (n₀ n₁ : V) (hn₀ : ‖n₀‖ = 1) (hn₁ : ‖n₁‖ = 1)
    {obs : Y → OpenOverlapGlue e₀} (hObs : ContMDiff (J E) L ∞ obs)
    (hObsDim : 2 + finrank ℝ E < 6)
    {Z : Set (OpenOverlapGlue e₀)} (hZ : IsClosed Z) (hZObs : Z ⊆ range obs)
    (hA : ∀ z, H (A.core z) ∉ Z) (hB : ∀ z, B.core z ∉ Z)
    (qCap : Q) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < A.radius)
    (ρ : P → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (A.tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = A.tube '' (univ ×ˢ ball (0 : V) b)) :
    let U := {z : M // a₀ < ρ₀ z}
    let i : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
    let core := framedTubeTranslatedSphere T.tube T.tube_source (ContinuousMap.id Circle) 0
      (by simpa using T.radius_pos)
    let U₁ : Opens P := ⟨{z | a < ρ z}, isOpen_lt continuous_const hρ⟩
    let K := circleSurgeryCap 4 b
    letI := circleSurgeryCapEuclideanChartedSpace 4 b
    letI := circleSurgeryCap_isManifold 4 b
    RelatorSlide {transportedLoop s (k.map core.continuous)}
      (FundamentalGroup.map i x (transportedLoop p (fundamentalCircleLoop.map f.continuous)))
      (FundamentalGroup.map i x (transportedLoop q (fundamentalCircleLoop.map g.continuous))) →
    ∀ (e₁ : OpenPartialHomeomorph U₁ K) (he₁ : ContMDiffOn L L ∞ e₁ e₁.source)
      (hei₁ : ContMDiffOn L L ∞ e₁.symm e₁.target),
      (∀ x y, x ∈ e₁.source ∧ e₁ x = y ↔ FramedCircleAnnulusRel A a b x.val y.val) →
      ∃ Z' : Set (OpenOverlapGlue e₀), IsOpen Z' ∧ Z ⊆ Z' ∧
        ∃ (C : OpenOverlapGlue e₀ ≃ₘ^∞⟮L, L⟯ OpenOverlapGlue e₀) (B' : Tube (OpenOverlapGlue e₀)),
          EqOn C id Z' ∧ B'.core = B.core ∧ B'.radius = A.radius ∧
          let F := H.trans C
          let σ := ρ ∘ F.symm
          let hσ := hρ.comp F.symm.contMDiff.continuous
          let U₂ : Opens (OpenOverlapGlue e₀) := ⟨{z | a < σ z}, isOpen_lt continuous_const hσ⟩
          ∃ (e₂ : OpenPartialHomeomorph U₂ K) (he₂ : ContMDiffOn L L ∞ e₂ e₂.source)
            (hei₂ : ContMDiffOn L L ∞ e₂.symm e₂.target),
            letI := openOverlapChartedSpace (E := Euc 6) e₁
            letI := openOverlapGlue_isManifold e₁ he₁ hei₁
            letI := openOverlapChartedSpace (E := Euc 6) e₂
            letI := openOverlapGlue_isManifold e₂ he₂ hei₂
            (∀ x y, x ∈ e₂.source ∧ e₂ x = y ↔ FramedCircleAnnulusRel B' a b x.val y.val) ∧
            ∃ D : OpenOverlapGlue e₁ ≃ₘ^∞⟮L, L⟯ OpenOverlapGlue e₂,
              (∀ x, ∃ y : U₂, y.val = F x.val ∧ D (openOverlapGlueInl e₁ x) = openOverlapGlueInl e₂ y) ∧
              ∀ y, D (openOverlapGlueInr e₁ y) = openOverlapGlueInr e₂ y := by
  intro U i core U₁ K
  let := circleSurgeryCapEuclideanChartedSpace 4 b
  let := circleSurgeryCap_isManifold 4 b
  intro hSlide e₁ he₁ hei₁ hGraph
  let c₀ := (a₀ + b₀) / 2
  have hac₀ : a₀ < c₀ := by dsimp [c₀]; linarith
  have hcb₀ : c₀ < b₀ := by dsimp [c₀]; linarith
  let A' := A.map_to_diffeomorph H
  obtain ⟨Z', hOpen, hSub, C, B', hFix, hCore, hRad, hAlign⟩ :=
    exists_aligned_framing_of_slide_after_retained_surgery L T.tube (by decide : 0 < 1)
      (by decide : 1 < 4) (1 : Circle) qCap ha₀ hac₀ hcb₀ hb₀ T.tube_source
      ρ₀ hρ₀ hRadius₀ hBelow₀ e₀ hES₀ hET₀ (by decide : 4 < 5 + 1)
      hOrient x f g p q k s A' B hCoreA hCoreB hDisj n₀ n₁ hn₀ hn₁ hObs hObsDim
      hZ hZObs hA hB hSlide
  have hRadius' : B'.radius = A.radius := hRad
  have hAlign' (p : Circle) (v : V) (_ : ‖v‖ ≤ b) :
      (H.trans C) (A.tube (p, v)) = B'.tube (p, v) := hAlign p v
  obtain ⟨e₂, he₂, hei₂, _, _, hGraph₂, _, _, D, hExt, hCap⟩ :=
    exists_prescribed_framedCircleSurgery_transport A B' (H.trans C) qCap ha hab
      (hRadius'.symm ▸ hb) ρ hρ hRadius hBelow hAlign' e₁ he₁ hei₁ hGraph
  exact ⟨Z', hOpen, hSub, C, B', hFix, hCore, hRadius', e₂, he₂, hei₂, hGraph₂, D, hExt, hCap⟩

end

end Uniruledness.AbelianCover
