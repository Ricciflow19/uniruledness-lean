import Uniruledness.AbelianCover.CompactRiemannianBasedProjection
import Uniruledness.AbelianCover.HeightProductCollarTangentLift
import Uniruledness.AbelianCover.NormalizationStableWallRealTangentFrame
import Uniruledness.AbelianCover.NormalizationStableWallProjectionObstruction

/-! The actual normalization in a product collar supplies an odd
ambient projection obstruction through the collar differential. -/

namespace Uniruledness.AbelianCover

open Bundle CliffordAlgebra Function Metric Module Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
private abbrev D := closedBall (0 : ℂ) 1
private abbrev J := Fin 3 × Fin 2
private abbrev FrameIndex := J ⊕ Unit
private abbrev Coord := EuclideanSpace ℝ FrameIndex
private abbrev A := CliffordAlgebra (negativeInnerProductForm Coord)

local instance normalizationCollarRelativePiTwoCharts : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
local instance normalizationCollarRelativePiTwoSmooth : IsManifold 𝓘(ℝ, V) ω Z := normalizationComplexPoints_isRealManifold
local instance normalizationCollarRelativePiTwoNormedGroup : NormedAddCommGroup A := euclideanCliffordNormedGroup Coord
local instance normalizationCollarRelativePiTwoNormedSpace : NormedSpace ℝ A := euclideanCliffordNormedSpace Coord

variable {E H W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace W] [ChartedSpace H W] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ W]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {height : W → ℝ} {a : ℝ}

private def stabilizeUnitCoordinate : (V × (Unit → ℝ)) →ₗ[ℝ] V × ℝ :=
  (LinearMap.fst ℝ V (Unit → ℝ)).prod ((LinearMap.proj ()).comp (LinearMap.snd ℝ V (Unit → ℝ)))

private theorem stabilizeUnitCoordinate_injective : Injective stabilizeUnitCoordinate := by
  intro x y h
  rcases x with ⟨x, s⟩
  rcases y with ⟨y, t⟩
  refine Prod.ext (congrArg (fun v : V × ℝ => v.1) h) ?_
  funext i
  cases i
  exact congrArg (fun v : V × ℝ => v.2) h

private def wallCollarFiberMap (C : HeightProductCollar I 𝓘(ℝ, V) (P := Z) height a)
    (G : ∀ w : W, TangentSpace I w →ₗ[ℝ] F) (p : Z) : (V × (Unit → ℝ)) →ₗ[ℝ] F :=
  (G (C.levelInclusion p)).comp ((C.levelTangentLift p).toLinearEquiv.toLinearMap.comp stabilizeUnitCoordinate)

private theorem wallCollarFiberMap_frame_continuous
    (C : HeightProductCollar I 𝓘(ℝ, V) (P := Z) height a)
    (G : ∀ w : W, TangentSpace I w →ₗ[ℝ] F)
    (hG : Continuous (fun v : TangentBundle I W => G v.proj v.2))
    (e : Fin 2) : Continuous (normalizationProjectedWallRawFrame (wallCollarFiberMap C G) e) := by
  apply continuous_pi
  intro j
  let f (z : D) := normalizationExceptionalWallAffineLift e z.val
  let v (z : D) : TangentSpace 𝓘(ℝ, V) (f z) := (normalizationStableWallRawFrame e z (Pi.single j 1)).1
  let c : ℝ := (Pi.single j (1 : ℝ) : FrameIndex → ℝ) (Sum.inr ())
  have hV : Continuous (fun z => (TotalSpace.mk' V (f z) (v z) : TangentBundle 𝓘(ℝ, V) Z)) :=
    normalizationStableWallRawFrame_realTangent_continuous e j
  have hT := C.continuous_levelTangentLift f v hV (fun _ => c) continuous_const
  exact hG.comp hT

/-- Relative second-homotopy classes of a normalization collar have
representatives with extended orthonormal frames in any ambient
projection model receiving its tangent bundle continuously. -/
theorem normalizationHeightCollar_relativePiTwo_has_framed_representatives
    (C : HeightProductCollar I 𝓘(ℝ, V) (P := Z) height a)
    (P : BasedEuclideanProjectionFamily W F (C.levelInclusion (normalizationExceptionalWallSphere OnePoint.infty)) FrameIndex)
    (u : sphere (0 : Coord) 1) (G : ∀ w : W, TangentSpace I w →ₗ[ℝ] F)
    (hG : Continuous (fun v : TangentBundle I W => G v.proj v.2))
    (hInject : ∀ w, Injective (G w)) (hRange : ∀ w, (G w).range ≤ (P.projector w).toLinearMap.range) :
    let inc := (homotopyGroupInducedMap (N := Fin 2) C.levelInclusion rfl).toAdditive
    ∀ q : Additive (HomotopyGroup (Fin 2) W (C.levelInclusion (normalizationExceptionalWallSphere OnePoint.infty))) ⧸ inc.range,
      ∃ p : GenLoop (Fin 2) W (C.levelInclusion (normalizationExceptionalWallSphere OnePoint.infty)),
        QuotientAddGroup.mk' inc.range (Additive.ofMul (Quotient.mk'' p)) = q ∧
        ∃ F : ProjectionSquareFrame (P.square p) P.frame, ∀ t, F.frame (1, t) = P.frame := by
  apply normalizationStableWall_relativePiTwo_has_framed_representatives C.levelInclusion P u (wallCollarFiberMap C G)
  · intro p
    exact (hInject _).comp ((C.levelTangentLift p).injective.comp stabilizeUnitCoordinate_injective)
  · intro p
    rintro _ ⟨v, rfl⟩
    exact hRange _ ⟨C.levelTangentLift p (stabilizeUnitCoordinate v), rfl⟩
  · exact wallCollarFiberMap_frame_continuous C G hG

/-- In a compact Riemannian ambient manifold with a normalization
collar, the ambient tangent bundle has a projection model in which
every relative second-homotopy class has a framed sphere representative. -/
theorem normalizationHeightCollar_exists_projection_with_framed_representatives
    [CompactSpace W] [T2Space W] [FiniteDimensional ℝ E]
    [RiemannianBundle (TangentSpace I : W → Type)]
    [IsContinuousRiemannianBundle E (TangentSpace I : W → Type)]
    (C : HeightProductCollar I 𝓘(ℝ, V) (P := Z) height a) :
    let x₀ := C.levelInclusion (normalizationExceptionalWallSphere OnePoint.infty)
    let inc := (homotopyGroupInducedMap (N := Fin 2) C.levelInclusion rfl).toAdditive
    ∃ (n : ℕ) (P : BasedEuclideanProjectionFamily W (EuclideanSpace ℝ (Fin n)) x₀ FrameIndex)
      (G : ∀ w : W, TangentSpace I w →ₗ[ℝ] EuclideanSpace ℝ (Fin n)),
      Continuous (fun v : TangentBundle I W => G v.proj v.2) ∧
      (∀ w, Injective (G w)) ∧
      (∀ w, (G w).range = (P.projector w).toLinearMap.range) ∧
      ∀ q : Additive (HomotopyGroup (Fin 2) W x₀) ⧸ inc.range,
        ∃ (g : C(OnePoint ℂ, W)) (hg : g OnePoint.infty = x₀),
          QuotientAddGroup.mk' inc.range (Additive.ofMul (Quotient.mk'' (onePointComplexGenLoop g hg))) = q ∧
          ∃ v : C(OnePoint ℂ, FrameIndex → EuclideanSpace ℝ (Fin n)),
            v OnePoint.infty = P.frame ∧ (∀ z, Orthonormal ℝ (v z)) ∧
            ∀ z, Submodule.span ℝ (range (v z)) = (P.projector (g z)).toLinearMap.range := by
  let z₀ := normalizationExceptionalWallSphere OnePoint.infty
  have hDim := (C.levelTangentLift z₀).toLinearEquiv.finrank_eq.symm
  rw [Module.finrank_prod, normalizationRealChart_finrank, Module.finrank_self] at hDim
  have hRank : Module.finrank ℝ E = Fintype.card FrameIndex := hDim.trans (by decide)
  obtain ⟨n, P, G, hG, hInj, hRange⟩ :=
    compactRiemannianVectorBundle_exists_based_projection_family (V := TangentSpace I)
      (C.levelInclusion z₀) hRank
  let u : sphere (0 : Coord) 1 := ⟨EuclideanSpace.single (Sum.inr ()) 1,
    mem_sphere_zero_iff_norm.mpr (by simp)⟩
  refine ⟨n, P, G, hG, hInj, hRange, ?_⟩
  intro q
  obtain ⟨p, hp, F, hTop⟩ :=
    normalizationHeightCollar_relativePiTwo_has_framed_representatives
      C P u G hG hInj (fun w => (hRange w).le) q
  refine ⟨onePointComplexSphereOfGenLoop p, onePointComplexSphereOfGenLoop_apply_infty p,
    ?_, P.exists_framed_sphere_of_relative_frame u (by decide) p F hTop⟩
  rwa [onePointComplexGenLoop_sphereOfGenLoop]

end

end Uniruledness.AbelianCover
