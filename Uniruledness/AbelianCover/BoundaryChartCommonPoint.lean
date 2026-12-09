import Mathlib.Algebra.MonoidAlgebra.Lift
import Uniruledness.AppendixA.BoundaryDivisors
import Uniruledness.AppendixA.ToricOpens

/-!
# A common point of the affine charts of the ray-zero boundary
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K]

private abbrev rayZeroFace : FanFace :=
  ⟨{0}, 0, Finset.singleton_subset_iff.mpr (by decide)⟩

/-- Evaluate a ray-zero character at one and a positive-ray character at zero. -/
private def rayZeroEvalMonomial : Multiplicative (characterMonoid rayZeroFace.val) →* K where
  toFun m := if rayPairing 0 (m.toAdd : Character) = 0 then 1 else 0
  map_one' := by
    change (if rayPairing 0 (0 : Character) = 0 then (1 : K) else 0) = 1
    simp
  map_mul' x y := by
    let a := rayPairing 0 (x.toAdd : Character)
    let b := rayPairing 0 (y.toAdd : Character)
    have ha : 0 ≤ a := x.toAdd.property 0 (Finset.mem_singleton_self _)
    have hb : 0 ≤ b := y.toAdd.property 0 (Finset.mem_singleton_self _)
    change (if rayPairing 0 ((x.toAdd : Character) + (y.toAdd : Character)) = 0
        then (1 : K) else 0) = (if a = 0 then 1 else 0) * (if b = 0 then 1 else 0)
    rw [map_add]
    change (if a + b = 0 then (1 : K) else 0) = (if a = 0 then 1 else 0) * (if b = 0 then 1 else 0)
    by_cases h₁ : a = 0 <;> by_cases h₂ : b = 0
    · simp [h₁, h₂]
    · simp [h₁, h₂]
    · simp [h₁, h₂]
    · have h : a + b ≠ 0 := by omega
      simp [h, h₁, h₂]

private noncomputable def rayZeroEval : ChartRing K rayZeroFace.val →+* K :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id K) (rayZeroEvalMonomial K)
    (fun x y => mul_comm _ _)

private theorem rayZeroEval_rayEquation :
    rayZeroEval K (rayEquation K rayZeroFace.property.choose_spec 0) = 0 := by
  rw [rayZeroEval, rayEquation, AddMonoidAlgebra.liftNCRingHom_single]
  simp only [RingHom.id_apply, one_mul, rayZeroEvalMonomial, MonoidHom.coe_mk, OneHom.coe_mk]
  have h := rayExponent_pairing rayZeroFace.property.choose_spec 0
    (Finset.mem_singleton_self (0 : Fin 6))
  rw [if_pos rfl] at h
  simp [h]

/-- All maximal charts whose cone contains ray zero meet at a common point
of the reduced boundary. -/
theorem rayZeroBoundary_exists_commonChartPoint :
    ∃ x : rayBoundary K 0, ∀ i : MaximalChart, 0 ∈ chartFacets i →
      rayBoundaryInclusion K 0 x ∈ Set.range (maximalChartInclusion K i) := by
  let t := rayZeroFace
  let z : faceScheme K t.val := PrimeSpectrum.comap (rayZeroEval K) ⟨⊥, Ideal.isPrime_bot⟩
  have hz : z ∈ chartRayZero K t.property.choose_spec 0 := by
    rw [chartRayZero, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    change rayZeroEval K (rayEquation K t.property.choose_spec 0) ∈ (⊥ : Ideal K)
    rw [rayZeroEval_rayEquation]
    exact Ideal.zero_mem _
  let i₀ := t.property.choose
  let y : faceScheme K (chartFacets i₀) := faceMap K t.property.choose_spec z
  have hy : y ∈ chartRayZero K Finset.Subset.rfl 0 :=
    (faceMap_mem_chartRayZero_iff K t.property.choose_spec Finset.Subset.rfl
      t.property.choose_spec 0 z).mpr hz
  have hy' := (maximalChartInclusion_mem_rayBoundarySet_iff K 0 i₀ y).mpr hy
  rw [← rayBoundaryInclusion_range K 0] at hy'
  obtain ⟨x, hx⟩ := hy'
  refine ⟨x, fun i hi => ?_⟩
  let h : t.val ⊆ chartFacets i := Finset.singleton_subset_iff.mpr hi
  refine ⟨faceMap K h z, ?_⟩
  rw [hx, y, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
    faceMap_comp_maximalChartInclusion, faceMap_comp_maximalChartInclusion]

end Uniruledness.AbelianCover
