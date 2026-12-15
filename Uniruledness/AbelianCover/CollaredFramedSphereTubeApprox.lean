import Uniruledness.AbelianCover.InteriorFramedEmbeddingApprox
import Uniruledness.AbelianCover.InteriorFramedSphereTube
import Uniruledness.AbelianCover.NormalizationCollarRelativePiTwo

/-! A continuously framed sphere in a fully collared compact manifold
has a smooth framed tube representative. For the normalization these
representatives are available in every relative second-homotopy class. -/

namespace Uniruledness.AbelianCover

open Bundle Function Metric Module Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev SphereSpace := EuclideanSpace ℝ (Fin 3)
private abbrev TwoSphere := sphere (0 : SphereSpace) 1
local instance collaredSphereFinrank : Fact (finrank ℝ SphereSpace = 2 + 1) := ⟨by simp [SphereSpace]⟩

variable {D H W B E : Type}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace H] [TopologicalSpace W] [ChartedSpace H W]
  (I : ModelWithCorners ℝ D H) [IsManifold I ∞ W] [CompactSpace W] [T2Space W] [Nonempty W]
  [TopologicalSpace B] [CompactSpace B]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An open sphere tube in the interior, with its prescribed core. -/
def HasInteriorFramedSphereTube {r : ℕ} (g : TwoSphere → W) : Prop :=
  ∃ R > 0, ∃ tube : OpenPartialHomeomorph (TwoSphere × EuclideanSpace ℝ (Fin r)) W,
    tube.source = univ ×ˢ ball (0 : EuclideanSpace ℝ (Fin r)) R ∧
    (∀ x, tube (x, 0) = g x) ∧ tube.target ⊆ I.interior W ∧
    ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin r))) I ∞ tube tube.source ∧
    ContMDiffOn I ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin r))) ∞ tube.symm tube.target

set_option maxHeartbeats 3600000 in
/-- A full boundary collar moves a continuously framed sphere off the
boundary and allows it to become the core of an interior framed tube. -/
theorem exists_homotopic_interiorFramedSphereTube_of_full_boundary_collar
    {r : ℕ} (hr : 3 ≤ r) (hRank : finrank ℝ D = 2 + r)
    (U : Opens W) (e : (B × Ico (0 : ℝ) 1) ≃ₜ U)
    (hBoundary : I.boundary W ⊆ U) (hPositive : ∀ b t, 0 < t.val → (e (b, t)).val ∈ I.interior W)
    (p : TwoSphere) (f : C(TwoSphere, W))
    (J : C(W, E →L[ℝ] E)) (hJ : ∀ y v, J y (J y v) = J y v)
    (hJRank : ∀ x, finrank ℝ (J x).range = r + 2)
    (G : ∀ y : W, TangentSpace I y →ₗ[ℝ] E)
    (hG : Continuous (fun v : TangentBundle I W => G v.proj v.2))
    (hGInj : ∀ y, Injective (G y)) (hGRange : ∀ y, (G y).range = (J y).range)
    (b : C(TwoSphere, Fin (r + 2) → E)) (hB : ∀ x, Orthonormal ℝ (b x))
    (hSpan : ∀ x, Submodule.span ℝ (range (b x)) = (J (f x)).range) :
    ∃ g : C(TwoSphere, W), f.Homotopic g ∧ HasInteriorFramedSphereTube I (r := r) g := by
  have hDim : 2 * finrank ℝ (EuclideanSpace ℝ (Fin 2)) < finrank ℝ D := by
    rw [finrank_euclideanSpace_fin, hRank]
    omega
  have hFix (x : TwoSphere) (i : Fin (r + 2)) : J (f x) (b x i) = b x i := by
    have hMem : b x i ∈ (J (f x)).range := hSpan x ▸ Submodule.subset_span (mem_range_self i)
    obtain ⟨v, hv⟩ : ∃ v, J (f x) v = b x i := hMem
    rw [← hv, hJ]
  obtain ⟨g, c, hg, hEmb, hImm, hInt, hOrtho, hFrame, H⟩ :=
    exists_framed_immersed_embedding_homotopic_of_full_boundary_collar I U e hBoundary hPositive
      f hDim J hJ (by simpa using hJRank) b hB hFix
  exact ⟨g, H, interiorSphereEmbedding_exists_framed_normal_tube I hr hRank p g hInt
    hg hEmb.injective hImm G hG hGInj c hOrtho (fun x => (hFrame x).trans (hGRange (g x)).symm)⟩

private abbrev Z := normalizationComplexPoints
private abbrev FrameIndex := (Fin 3 × Fin 2) ⊕ Unit
private abbrev complexSphereHomeomorph : OnePoint ℂ ≃ₜ TwoSphere :=
  onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ) (by simp [Complex.finrank_real_complex])

private def complexSphereMap : C(OnePoint ℂ, TwoSphere) :=
  ⟨complexSphereHomeomorph, complexSphereHomeomorph.continuous⟩

/-- Relative second homotopy classes with representatives freely
homotopic to cores of interior framed tubes. -/
def NormalizationRelativeTubeRepresentatives (i : C(Z, W)) : Prop :=
    let x₀ := i (normalizationExceptionalWallSphere OnePoint.infty)
    let inc := (homotopyGroupInducedMap (N := Fin 2) i rfl).toAdditive
    ∀ q : Additive (HomotopyGroup (Fin 2) W x₀) ⧸ inc.range,
      ∃ (f : C(OnePoint ℂ, W)) (hf : f OnePoint.infty = x₀),
        QuotientAddGroup.mk' inc.range (Additive.ofMul (Quotient.mk'' (onePointComplexGenLoop f hf))) = q ∧
        ∃ g : C(TwoSphere, W), f.Homotopic (g.comp complexSphereMap) ∧
          HasInteriorFramedSphereTube I (r := 5) g

set_option maxHeartbeats 4500000 in
/-- Each relative class furnished by the normalization collar theorem
has a based representative freely homotopic to the core of an
interior framed two-sphere tube. -/
theorem normalizationFramedRelativeSpheres_exists_interior_tube_representatives
    (i : C(Z, W)) (hFramed : NormalizationFramedRelativeSpheres (I := I) i)
    (hRank : finrank ℝ D = 7) (U : Opens W) (e : (B × Ico (0 : ℝ) 1) ≃ₜ U)
    (hBoundary : I.boundary W ⊆ U) (hPositive : ∀ b t, 0 < t.val → (e (b, t)).val ∈ I.interior W) :
    NormalizationRelativeTubeRepresentatives I i := by
  unfold NormalizationRelativeTubeRepresentatives
  intro x₀ inc q
  obtain ⟨n, P, G, hG, hGInj, hGRange, hRep⟩ := hFramed
  obtain ⟨f, hf, hq, b, _, hB, hSpan⟩ := hRep q
  let a := complexSphereHomeomorph
  let f' := f.comp ⟨a.symm, a.symm.continuous⟩
  let reindex : Fin 7 ≃ FrameIndex := Fintype.equivOfCardEq (by decide)
  let b' : C(TwoSphere, Fin 7 → EuclideanSpace ℝ (Fin n)) :=
    ⟨fun x i => b (a.symm x) (reindex i),
      continuous_pi fun i => (continuous_apply (reindex i)).comp (b.continuous.comp a.symm.continuous)⟩
  have hB' (x : TwoSphere) : Orthonormal ℝ (b' x) := (hB (a.symm x)).comp reindex reindex.injective
  have hSpan' (x : TwoSphere) :
      Submodule.span ℝ (range (b' x)) = (P.projector (f' x)).range := by
    change Submodule.span ℝ (range (b (a.symm x) ∘ reindex)) = _
    rw [range_comp, Equiv.range_eq_univ, image_univ]
    exact hSpan _
  obtain ⟨g, hHom, hTube⟩ := exists_homotopic_interiorFramedSphereTube_of_full_boundary_collar
    I (r := 5) (by decide) hRank U e hBoundary hPositive (a OnePoint.infty) f'
    P.projector P.idempotent (fun x => (P.rank x).trans (by decide))
    G hG hGInj hGRange b' hB' hSpan'
  refine ⟨f, hf, hq, g, ?_, hTube⟩
  have hComp := hHom.comp (ContinuousMap.Homotopic.refl complexSphereMap)
  have hLeft : f'.comp complexSphereMap = f := by
    ext x
    exact congrArg f (a.symm_apply_apply x)
  exact hLeft ▸ hComp

private abbrev Zmodel := Fin 3 → ℂ
local instance collaredTubeNormalizationCharts : ChartedSpace Zmodel Z :=
  normalizationComplexAnalyticChartedSpace
local instance collaredTubeNormalizationSmooth : IsManifold 𝓘(ℝ, Zmodel) ω Z :=
  normalizationComplexPoints_isRealManifold

/-- The one-sided normalization wall collar provides framed tubes in
every relative class when the ambient manifold also has a full
compact boundary collar. -/
theorem normalizationBoundaryCollar_exists_interior_tube_representatives
    [RiemannianBundle (TangentSpace I : W → Type)]
    [IsContinuousRiemannianBundle D (TangentSpace I : W → Type)]
    (region : Opens W) (interval : Opens (EuclideanHalfSpace 1)) (hZero : 0 ∈ interval)
    (identify : (Z × interval) ≃ₘ^∞⟮𝓘(ℝ, Zmodel).prod (𝓡∂ 1), I⟯ region)
    (U : Opens W) (e : (B × Ico (0 : ℝ) 1) ≃ₜ U)
    (hBoundary : I.boundary W ⊆ U) (hPositive : ∀ b t, 0 < t.val → (e (b, t)).val ∈ I.interior W) :
    NormalizationRelativeTubeRepresentatives I
      (OpenProductLineSlice.ofBoundaryCollar region interval hZero identify).inclusion := by
  let C := OpenProductLineSlice.ofBoundaryCollar region interval hZero identify
  let z₀ := normalizationExceptionalWallSphere OnePoint.infty
  have hDim := (C.tangentLift z₀).toLinearEquiv.finrank_eq.symm
  rw [Module.finrank_prod, normalizationRealChart_finrank, Module.finrank_self] at hDim
  have hFrame := normalizationBoundaryCollar_exists_projection_with_framed_representatives
    region interval hZero identify
  exact normalizationFramedRelativeSpheres_exists_interior_tube_representatives
    I C.inclusion hFrame hDim U e hBoundary hPositive

/-- Compact collared manifolds have the framed tube representatives
needed for relative surgeries, using a Whitney tangent projection. -/
theorem normalizationBoundaryCollar_exists_interior_tube_representatives_of_compact
    (region : Opens W) (interval : Opens (EuclideanHalfSpace 1)) (hZero : 0 ∈ interval)
    (identify : (Z × interval) ≃ₘ^∞⟮𝓘(ℝ, Zmodel).prod (𝓡∂ 1), I⟯ region)
    (U : Opens W) (e : (B × Ico (0 : ℝ) 1) ≃ₜ U)
    (hBoundary : I.boundary W ⊆ U) (hPositive : ∀ b t, 0 < t.val → (e (b, t)).val ∈ I.interior W) :
    NormalizationRelativeTubeRepresentatives I
      (OpenProductLineSlice.ofBoundaryCollar region interval hZero identify).inclusion := by
  let C := OpenProductLineSlice.ofBoundaryCollar region interval hZero identify
  let z₀ := normalizationExceptionalWallSphere OnePoint.infty
  have hDim := (C.tangentLift z₀).toLinearEquiv.finrank_eq.symm
  rw [Module.finrank_prod, normalizationRealChart_finrank, Module.finrank_self] at hDim
  have hFrame := normalizationProductLineSlice_exists_projection_with_framed_representatives_of_compact C
  exact normalizationFramedRelativeSpheres_exists_interior_tube_representatives
    I C.inclusion hFrame hDim U e hBoundary hPositive

end

end Uniruledness.AbelianCover
