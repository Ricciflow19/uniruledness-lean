import Uniruledness.AbelianCover.CompactVectorBundleSpanningSections
import Uniruledness.AbelianCover.ContinuousRangeProjection
import Mathlib.Topology.VectorBundle.Riemannian

/-! A compact Riemannian vector bundle can be modeled by the ranges
of a continuous finite-rank family of orthogonal projections. -/

namespace Uniruledness.AbelianCover

open Bundle Function Matrix Module Set Submodule Topology
open scoped InnerProductSpace

noncomputable section

variable {X : Type*} [TopologicalSpace X]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {V : X → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
variable {J : Type*} [Fintype J] [DecidableEq J]

private abbrev Coord (J : Type*) := EuclideanSpace ℝ J

/-- Read a fiber vector through its inner products with the selected
sections. -/
def bundleSectionAnalysis (s : J → ∀ x, V x) (x : X) : V x →ₗ[ℝ] Coord J :=
  (WithLp.linearEquiv 2 ℝ (J → ℝ)).symm.toLinearMap.comp
    (LinearMap.pi fun j => (innerSL ℝ (s j x)).toLinearMap)

omit [TopologicalSpace X] [Fintype J] [DecidableEq J] in
@[simp] theorem bundleSectionAnalysis_apply (s : J → ∀ x, V x) (x : X) (v : V x) (j : J) :
    bundleSectionAnalysis s x v j = ⟪s j x, v⟫_ℝ := rfl

private def bundleSectionSynthesis (s : J → ∀ x, V x) (x : X) : Coord J →ₗ[ℝ] V x :=
  (Fintype.linearCombination ℝ (fun j => s j x)).comp (WithLp.linearEquiv 2 ℝ (J → ℝ)).toLinearMap

omit [TopologicalSpace X] in
private theorem bundleSectionSynthesis_single (s : J → ∀ x, V x) (x : X) (j : J) :
    bundleSectionSynthesis s x (EuclideanSpace.single j 1) = s j x := by
  change Fintype.linearCombination ℝ (fun j => s j x) (Pi.single j 1) = _
  rw [Fintype.linearCombination_apply_single, one_smul]

omit [TopologicalSpace X] [DecidableEq J] in
private theorem bundleSectionSynthesis_surjective (s : J → ∀ x, V x) (x : X)
    (h : Submodule.span ℝ (range (fun j => s j x)) = ⊤) : Surjective (bundleSectionSynthesis s x) := by
  rw [← LinearMap.range_eq_top]
  change LinearMap.range ((Fintype.linearCombination ℝ (fun j => s j x)).comp
    (WithLp.linearEquiv 2 ℝ (J → ℝ)).toLinearMap) = ⊤
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), Fintype.range_linearCombination, h]

omit [TopologicalSpace X] [Fintype J] [DecidableEq J] in
/-- Spanning sections embed each fiber into the finite coordinate space. -/
theorem bundleSectionAnalysis_injective (s : J → ∀ x, V x) (x : X)
    (h : Submodule.span ℝ (range (fun j => s j x)) = ⊤) : Injective (bundleSectionAnalysis s x) := by
  intro a b hab
  have hPair (j : J) : ⟪s j x, a - b⟫_ℝ = 0 := by
    have hJ := congrArg (fun v : Coord J => v j) hab
    simp only [bundleSectionAnalysis_apply] at hJ
    rw [inner_sub_right, hJ, sub_self]
  have hOrtho : a - b ∈ (Submodule.span ℝ (range (fun j => s j x)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem i hi => obtain ⟨j, rfl⟩ := hi; exact hPair j
    | zero => simp
    | add p q hp hq hP hQ => rw [inner_add_left, hP, hQ, add_zero]
    | smul r v hv hV => rw [real_inner_smul_left, hV, mul_zero]
  rw [h, top_orthogonal_eq_bot, Submodule.mem_bot] at hOrtho
  exact sub_eq_zero.mp hOrtho

/-- A continuous local section maps to continuous ambient coordinates
for continuous spanning sections of a Riemannian bundle. -/
theorem continuous_bundleSectionAnalysis [IsContinuousRiemannianBundle F V]
    (s : J → ∀ x, V x) (hs : ∀ j, Continuous (fun x => TotalSpace.mk' F x (s j x)))
    {Y : Type*} [TopologicalSpace Y] (f : Y → X) (hf : Continuous f) (v : ∀ y, V (f y))
    (hV : Continuous (fun y => TotalSpace.mk' F (f y) (v y))) :
    Continuous (fun y => bundleSectionAnalysis s (f y) (v y)) := by
  have h : Continuous (fun y => (fun j => ⟪s j (f y), v y⟫_ℝ)) :=
    continuous_pi fun j => ((hs j).comp hf).inner_bundle hV
  exact (PiLp.continuous_toLp (p := 2) (β := fun _ : J => ℝ)).comp h

private def bundleGramOperator (s : J → ∀ x, V x) (x : X) : Coord J →L[ℝ] Coord J :=
  (Matrix.toEuclideanLin (Matrix.gram ℝ (fun j => s j x))).toContinuousLinearMap

private theorem bundleGramOperator_factorization (s : J → ∀ x, V x) (x : X) :
    (bundleGramOperator s x).toLinearMap = (bundleSectionAnalysis s x).comp (bundleSectionSynthesis s x) := by
  apply (EuclideanSpace.basisFun J ℝ).toBasis.ext
  intro j
  ext i
  change (Matrix.toEuclideanLin (Matrix.gram ℝ (fun j => s j x)) ((EuclideanSpace.basisFun J ℝ).toBasis j)) i = _
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_self]
  simp [EuclideanSpace.basisFun_apply, bundleSectionSynthesis_single, Pi.single_apply, mul_ite]

omit [FiniteDimensional ℝ F] in
private theorem bundleGramOperator_continuous [IsContinuousRiemannianBundle F V]
    (s : J → ∀ x, V x) (hs : ∀ j, Continuous (fun x => TotalSpace.mk' F x (s j x))) :
    Continuous (bundleGramOperator s) := by
  let entries : (J → J → ℝ) →ₗ[ℝ] Matrix J J ℝ :=
    { toFun := Matrix.of
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let M : (J → J → ℝ) →ₗ[ℝ] (Coord J →L[ℝ] Coord J) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.toEuclideanLin.toLinearMap.comp entries)
  exact M.continuous_of_finiteDimensional.comp (continuous_pi fun i => continuous_pi fun j =>
    (hs i).inner_bundle (hs j))

private theorem bundleGramOperator_range (s : J → ∀ x, V x) (x : X)
    (h : Submodule.span ℝ (range (fun j => s j x)) = ⊤) :
    (bundleGramOperator s x).toLinearMap.range = (bundleSectionAnalysis s x).range := by
  rw [bundleGramOperator_factorization, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (bundleSectionSynthesis_surjective s x h))]

omit [FiniteDimensional ℝ F] in
private theorem bundleGramOperator_rank (s : J → ∀ x, V x) (x : X)
    (h : Submodule.span ℝ (range (fun j => s j x)) = ⊤) :
    Module.finrank ℝ (bundleGramOperator s x).toLinearMap.range = Module.finrank ℝ F := by
  rw [bundleGramOperator_range s x h]
  exact (LinearEquiv.ofInjective _ (bundleSectionAnalysis_injective s x h)).finrank_eq.symm.trans
    ((trivializationAt F V x).continuousLinearEquivAt ℝ x (FiberBundle.mem_baseSet_trivializationAt' x)).toLinearEquiv.finrank_eq

/-- A compact Riemannian bundle embeds fiberwise into a trivial
Euclidean bundle by its inner products with finitely many sections.
The image subspaces are the ranges of a continuous projection family. -/
theorem compactRiemannianVectorBundle_exists_projection_family
    [CompactSpace X] [T2Space X] [IsContinuousRiemannianBundle F V] :
    ∃ (n : ℕ) (s : Fin n → ∀ x, V x) (P : C(X, Coord (Fin n) →L[ℝ] Coord (Fin n))),
      (∀ j, Continuous (fun x => TotalSpace.mk' F x (s j x))) ∧
      (∀ x, Injective (bundleSectionAnalysis s x)) ∧
      (∀ x v, P x (P x v) = P x v) ∧
      (∀ x, (P x).toLinearMap.range = (bundleSectionAnalysis s x).range) ∧
      (∀ x, Module.finrank ℝ (P x).toLinearMap.range = Module.finrank ℝ F) := by
  obtain ⟨n, s, hs, hSpan⟩ := compactVectorBundle_exists_finite_spanning_sections (F := F) (V := V)
  let G : C(X, Coord (Fin n) →L[ℝ] Coord (Fin n)) := ⟨bundleGramOperator s, bundleGramOperator_continuous s hs⟩
  have hRank (x : X) : Module.finrank ℝ (G x).toLinearMap.range = Module.finrank ℝ F :=
    bundleGramOperator_rank s x (hSpan x)
  let P : C(X, Coord (Fin n) →L[ℝ] Coord (Fin n)) := ⟨fun x => (G x).toLinearMap.range.starProjection,
    continuous_starProjection_range_of_constant_rank G _ hRank⟩
  have hP (x : X) : (P x).toLinearMap.range = (G x).toLinearMap.range :=
    Submodule.range_starProjection _
  refine ⟨n, s, P, hs, fun x => bundleSectionAnalysis_injective s x (hSpan x), ?_,
    fun x => (hP x).trans (bundleGramOperator_range s x (hSpan x)), fun x => ?_⟩
  · intro x v
    exact DFunLike.congr_fun ((G x).toLinearMap.range.isIdempotentElem_starProjection) v
  · rw [hP, hRank]

end

end Uniruledness.AbelianCover
