import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.DiscreteSubset
import Uniruledness.AbelianCover.ExplicitToricPolynomialCharts
import Uniruledness.AbelianCover.NormalizationComplexAnalyticAtlas

/-!
# Finite fibers of the complex normalization projection
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter Polynomial Set Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization Topology

noncomputable section

/-- Mixed cubic coordinate maps have finite fibers, also over the
ramification coordinates. -/
theorem mixedCubicBaseCoordinates_finite_fiber {J : Type} [Fintype J] [DecidableEq J]
    (B : Finset J) (a : J → ℂ) : (mixedCubicBaseCoordinates B ⁻¹' ({a} : Set (J → ℂ))).Finite := by
  let T (j : J) : Set ℂ := if j ∈ B then {z | z ^ 3 = a j} else {a j}
  have hT (j : J) : (T j).Finite := by
    by_cases hj : j ∈ B
    · have hPoly : ((X : ℂ[X]) ^ 3 - C (a j)) ≠ 0 := by
        intro h
        have hCoeff := congrArg (fun p : ℂ[X] => p.coeff 3) h
        norm_num [coeff_sub, coeff_X_pow, coeff_C] at hCoeff
      have hRoots := finite_setOfPred_isRoot hPoly
      simpa only [T, ite_eq_left hj, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] using hRoots
    · simpa only [T, ite_eq_right hj] using finite_singleton (a j)
  apply (Set.Finite.pi' hT).subset
  intro z hz j
  have hEq : mixedCubicBaseCoordinates B z j = a j := congrFun (mem_singleton_iff.mp hz) j
  by_cases hj : j ∈ B
  · exact (by simpa only [T, ite_eq_left hj, mem_ofPred_eq] using
      (show z j ^ 3 = a j from by simpa only [mixedCubicBaseCoordinates, ite_eq_left hj] using hEq))
  · simpa only [T, mixedCubicBaseCoordinates, ite_eq_right hj, mem_singleton_iff] using hEq

set_option maxHeartbeats 4800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizationAnalyticBaseChart_injective (A : NormalizationComplexAnalyticChart) :
    Function.Injective A.baseChart := by
  intro x y h
  let p := toricProjectiveEmbedding ℂ
  let : IsClosedImmersion p := toricProjectiveEmbedding_isClosedImmersion ℂ
  have hScheme := congrArg (fun q : toricComplexPoints =>
    complexProjectiveSchemePoint ToricHomogeneousIndex q.val) h
  rw [← A.baseChart_schemePoint x, ← A.baseChart_schemePoint y] at hScheme
  have hBase := (cancel_mono p).mp hScheme
  have hAff := (cancel_mono (hBranchPolynomialChart ℂ A.baseIndex)).mp hBase
  have hEval := Spec.map_injective hAff
  funext i
  have hAt := ConcreteCategory.congr_hom hEval (MvPolynomial.X i)
  change MvPolynomial.aeval x (MvPolynomial.X i) = MvPolynomial.aeval y (MvPolynomial.X i) at hAt
  simpa only [MvPolynomial.aeval_X] using hAt

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev π := normalizationComplexProjection

set_option maxHeartbeats 8800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The projective normalization projection has finite fibers on the
whole complex space, including the branch locus. -/
theorem normalizationComplexProjection_finite_fiber (p : toricComplexPoints) :
    (π ⁻¹' ({p} : Set toricComplexPoints)).Finite := by
  let J := ToricHomogeneousIndex
  let : T2Space (ℙ ℂ (J → ℂ)) := complexProjectivization_t2Space J
  have hCompact : IsCompact (π ⁻¹' ({p} : Set toricComplexPoints)) :=
    (isClosed_singleton.preimage normalizationComplexProjection_continuous).isCompact
  apply hCompact.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro q hq
  obtain ⟨B, e, A, hSource, _, _, _, _, hLocal⟩ :=
    normalizationComplexPoint_has_analyticChart_with_baseProjection q
  let c := A.chart
  let x := c q
  let T := mixedCubicBaseCoordinates B ⁻¹' ({mixedCubicBaseCoordinates B x} : Set V)
  have hT : T.Finite := mixedCubicBaseCoordinates_finite_fiber B (mixedCubicBaseCoordinates B x)
  have hOpen : IsOpen (T \ {x})ᶜ := (hT.diff (t := {x})).isClosed.isOpen_compl
  have hxOpen : x ∈ (T \ {x})ᶜ := by simp
  obtain ⟨W, hW, hWOpen, hxW⟩ :=
    mem_nhds_iff.mp (inter_mem hLocal (hOpen.mem_nhds hxOpen))
  let D := c.source ∩ c ⁻¹' W
  have hD : IsOpen D := c.continuousOn.isOpen_inter_preimage c.open_source hWOpen
  have hqD : q ∈ D := ⟨hSource, hxW⟩
  refine ⟨D, hD, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hqD, hq⟩, ?_⟩⟩
  intro r hr
  have hrSource : r ∈ c.source := hr.1.1
  have hrTarget : c r ∈ c.target := c.map_source hrSource
  have hqTarget : x ∈ c.target := c.map_source hSource
  have hBase : A.baseChart (A.decode (c r)).1 = A.baseChart (A.decode x).1 := by
    have he₁ := A.base_coordinate (c r) hrTarget
    have he₂ := A.base_coordinate x hqTarget
    rw [c.left_inv hrSource] at he₁
    change π (c.symm (c q)) = _ at he₂
    rw [c.left_inv hSource] at he₂
    exact he₁.symm.trans ((mem_singleton_iff.mp hr.2).trans ((mem_singleton_iff.mp hq).symm.trans he₂))
  have hDecode := normalizationAnalyticBaseChart_injective A hBase
  have hMixed : mixedCubicBaseCoordinates B (c r) = mixedCubicBaseCoordinates B x := by
    rw [← (hW hr.1.2).1, ← (hW hxW).1, hDecode]
  have hrT : c r ∈ T := mem_singleton_iff.mpr hMixed
  have hxr : c r = x := by
    by_contra hNe
    exact (hW hr.1.2).2 ⟨hrT, fun h => hNe (mem_singleton_iff.mp h)⟩
  exact c.injOn hrSource hSource hxr

end

end Uniruledness.AbelianCover
