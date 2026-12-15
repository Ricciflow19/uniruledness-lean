import Uniruledness.AbelianCover.ContinuousRangeProjection
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! The orthogonal range projection of a constant-rank family is
smooth whenever the family is smooth. Locally one can retain a
fixed independent set of image columns and invert its Gram operator. -/

namespace Uniruledness.AbelianCover

open ContinuousLinearMap Filter Function InnerProductSpace Matrix Module Set Submodule
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

variable {D E : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Gram operator of an injective map between Euclidean spaces is
invertible. -/
theorem adjoint_comp_isInvertible_of_injective (A : D →L[ℝ] E) (hA : Injective A) :
    (A.adjoint.comp A).IsInvertible := by
  let T := A.adjoint.comp A
  have hKer : T.toLinearMap.ker = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro v hv
    change A.adjoint (A v) = 0 at hv
    have hZero : ⟪A v, A v⟫_ℝ = 0 := by rw [← A.adjoint_inner_right, hv, inner_zero_right]
    have hv' : A v = 0 := inner_self_eq_zero.mp hZero
    exact hA (hv'.trans (A.map_zero.symm))
  have hInj : Injective T := LinearMap.ker_eq_bot.mp hKer
  have hSurj : Surjective T := LinearMap.injective_iff_surjective.mp hInj
  exact ⟨ContinuousLinearEquiv.ofBijective T hKer (LinearMap.range_eq_top.mpr hSurj), rfl⟩

/-- The Gram left inverse of a Euclidean linear map. It agrees with
the inverse of the map on its range when the map is injective. -/
def euclideanGramLeftInverse (A : D →L[ℝ] E) : E →L[ℝ] D :=
  (A.adjoint.comp A).inverse.comp A.adjoint

theorem euclideanGramLeftInverse_apply_image (A : D →L[ℝ] E) (hA : Injective A) (x : D) :
    euclideanGramLeftInverse A (A x) = x :=
  (adjoint_comp_isInvertible_of_injective A hA).inverse_apply_eq.mpr rfl

/-- On the range of an injective map the Gram left inverse gives its
unique preimage. -/
theorem apply_euclideanGramLeftInverse_of_mem_range (A : D →L[ℝ] E) (hA : Injective A)
    {y : E} (hy : y ∈ A.toLinearMap.range) : A (euclideanGramLeftInverse A y) = y := by
  obtain ⟨x, rfl⟩ := hy
  exact congrArg A (euclideanGramLeftInverse_apply_image A hA x)

/-- The range projection is given by the inverse Gram operator when
the columns are independent. -/
theorem starProjection_range_eq_comp_gram_inverse (A : D →L[ℝ] E) (hA : Injective A) :
    A.toLinearMap.range.starProjection =
      A.comp ((A.adjoint.comp A).inverse.comp A.adjoint) := by
  ext x
  let T := A.adjoint.comp A
  let v := T.inverse (A.adjoint x)
  have hInv := adjoint_comp_isInvertible_of_injective A hA
  have hT : T v = A.adjoint x := (hInv.inverse_apply_eq.mp rfl).symm
  apply A.toLinearMap.range.eq_starProjection_of_mem_orthogonal
  · exact ⟨v, rfl⟩
  · apply (A.toLinearMap.range.mem_orthogonal _).mpr
    rintro _ ⟨w, rfl⟩
    change ⟪A w, x - A v⟫_ℝ = 0
    rw [← A.adjoint_inner_right, map_sub]
    change ⟪w, A.adjoint x - T v⟫_ℝ = 0
    rw [hT, sub_self, inner_zero_right]

variable {X H P M : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ X H}
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Taking the Gram left inverse preserves smoothness at an injective
member of an operator family. -/
theorem contMDiffAt_euclideanGramLeftInverse {n : ℕ∞ω} {T : M → D →L[ℝ] E} {x : M}
    (hT : ContMDiffAt I 𝓘(ℝ, D →L[ℝ] E) n T x) (hInject : Injective (T x)) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] D) n (fun z => euclideanGramLeftInverse (T z)) x := by
  let adj : (D →L[ℝ] E) →L[ℝ] (E →L[ℝ] D) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearIsometry.toContinuousLinearMap
  have hAdj : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] D) n (fun z => adj (T z)) x :=
    (adj.contDiff (n := n)).contMDiff.contMDiffAt.comp x hT
  have hGram := hAdj.clm_comp hT
  have hInvert := adjoint_comp_isInvertible_of_injective (T x) hInject
  exact (hInvert.contDiffAt_map_inverse.contMDiffAt.comp x hGram).clm_comp hAdj

set_option maxHeartbeats 4300000 in
/-- The orthogonal range projection is smooth at each point where
the operator family is smooth and its rank is locally constant. -/
theorem contMDiffAt_starProjection_range_of_locally_constant_rank
    {n : ℕ∞ω} {T : M → P →L[ℝ] E} {x₀ : M}
    (hT : ContMDiffAt I 𝓘(ℝ, P →L[ℝ] E) n T x₀)
    (hRank : ∀ᶠ x in 𝓝 x₀, finrank ℝ (T x).toLinearMap.range = finrank ℝ (T x₀).toLinearMap.range) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) n (fun x => (T x).toLinearMap.range.starProjection) x₀ := by
  let R := (T x₀).toLinearMap.range
  let d := finrank ℝ R
  let b := stdOrthonormalBasis ℝ R
  have hLift (j : Fin d) : ∃ w : P, T x₀ w = (b j).val := (b j).property
  let e (j : Fin d) := (hLift j).choose
  let v (x : M) (j : Fin d) := T x (e j)
  have hv : ContMDiffAt I 𝓘(ℝ, Fin d → E) n v x₀ :=
    contMDiffAt_pi_module_iff.mpr (fun j => hT.clm_apply contMDiffAt_const)
  have hBase : Orthonormal ℝ (v x₀) := by
    have h : v x₀ = R.subtypeₗᵢ ∘ b := funext fun j => (hLift j).choose_spec
    rw [h]
    exact b.orthonormal.comp_linearIsometry R.subtypeₗᵢ
  have hLI : ∀ᶠ x in 𝓝 x₀, LinearIndependent ℝ (v x) :=
    hv.continuousAt.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hBase.linearIndependent)
  let C := EuclideanSpace ℝ (Fin d)
  let bC := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let Bop : (Fin d → E) →ₗ[ℝ] (C →L[ℝ] E) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (bC.constr ℝ).toLinearMap
  let B (x : M) := Bop (v x)
  have hB : ContMDiffAt I 𝓘(ℝ, C →L[ℝ] E) n B x₀ :=
    ((Bop.toContinuousLinearMap.contDiff (n := n)).contMDiff.contMDiffAt).comp x₀ hv
  have hBI (x : M) (hx : LinearIndependent ℝ (v x)) : Injective (B x) :=
    bC.injective_constr_of_linearIndependent hx
  have hRanges (x : M) (hx : LinearIndependent ℝ (v x)) (hr : finrank ℝ (T x).toLinearMap.range = d) :
      (B x).toLinearMap.range = (T x).toLinearMap.range := by
    change (bC.constr ℝ (v x)).range = _
    rw [bC.constr_range]
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact ⟨e j, rfl⟩
    · rw [hr, finrank_span_eq_card hx, Fintype.card_fin]
  have hProjection : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) n
      (fun x => (B x).comp (euclideanGramLeftInverse (B x))) x₀ :=
    hB.clm_comp (contMDiffAt_euclideanGramLeftInverse hB (hBI x₀ hBase.linearIndependent))
  apply hProjection.congr_of_eventuallyEq
  filter_upwards [hLI, hRank] with x hx hr
  rw [← hRanges x hx hr]
  exact starProjection_range_eq_comp_gram_inverse (B x) (hBI x hx)

/-- Smooth operator families of constant rank give smooth orthogonal
projections onto their ranges. -/
theorem contMDiff_starProjection_range_of_constant_rank
    {n : ℕ∞ω} {T : M → P →L[ℝ] E} (hT : ContMDiff I 𝓘(ℝ, P →L[ℝ] E) n T)
    (r : ℕ) (hRank : ∀ x, finrank ℝ (T x).toLinearMap.range = r) :
    ContMDiff I 𝓘(ℝ, E →L[ℝ] E) n (fun x => (T x).toLinearMap.range.starProjection) :=
  fun x => contMDiffAt_starProjection_range_of_locally_constant_rank (hT x)
    (Eventually.of_forall fun y => (hRank y).trans (hRank x).symm)

end

end Uniruledness.AbelianCover
