import Uniruledness.AbelianCover.FermatAffineIntegral
import Uniruledness.AbelianCover.FermatSecantGoodChart
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The secant map is dominant on the affine Fermat surface
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable (K : Type*) [Field K] [CharZero K]

private abbrev A := FermatAffineChart (K := K)
private abbrev E := FractionRing (A K)

private def affinePoint : Fin 4 → A K := Fin.lastCases 1 fermatAffineChartCoordinate

private theorem affinePoint_on_cubic : fermatCubic (affinePoint K) = 0 := by
  let q : MvPolynomial (Fin 3) K →ₐ[K] A K := Ideal.Quotient.mkₐ K _
  have h : q (fermatAffineEquation (K := K)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  calc
    fermatCubic (affinePoint K) = q (fermatAffineEquation (K := K)) := by
      rw [fermatCubic, Fin.sum_univ_castSucc, fermatAffineEquation, map_add, map_sum, map_one]
      simp only [affinePoint, Fin.lastCases_last, Fin.lastCases_castSucc, one_pow, map_pow,
        fermatAffineChartCoordinate, q]
    _ = 0 := h

private theorem affinePoint_inverseDenominators_ne_zero {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    let d := fermatSecantInverseDenominators ξ (affinePoint K)
    d.1 ≠ 0 ∧ d.2.1 ≠ 0 ∧ d.2.2 ≠ 0 := by
  let x : Fin 2 → K := ![1, 0]
  let w := fermatAffineSecant ξ 1 0
  have h := fermatSecant_testPoint hξ
  have hx : fermatAffineSecant (algebraMap K K ξ) (x 0) (x 1) 3 ≠ 0 := by
    simpa [x] using h.1
  let f := (fermatSecantEvaluation ξ x hx).comp (fermatSecantAffineChartHom hξ)
  have hf : (f ∘ affinePoint K) = fun i => w i / w 3 := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hw : w 3 ≠ 0 := h.1
      change f (Fin.lastCases 1 fermatAffineChartCoordinate (Fin.last 3)) = w 3 / w 3
      rw [Fin.lastCases_last, map_one, div_self hw]
    · simp [f, affinePoint, w, x]
  have hd := fermatSecantInverseDenominators_map f ξ (affinePoint K)
  change w 3 ≠ 0 ∧
    (fermatSecantInverseDenominators ξ (fun i => w i / w 3)).1 ≠ 0 ∧
    (fermatSecantInverseDenominators ξ (fun i => w i / w 3)).2.1 ≠ 0 ∧
    (fermatSecantInverseDenominators ξ (fun i => w i / w 3)).2.2 ≠ 0 at h
  rw [← hf, hd] at h
  exact ⟨fun hz => h.2.1 (by rw [hz, map_zero]),
    fun hz => h.2.2.1 (by rw [hz, map_zero]),
    fun hz => h.2.2.2 (by rw [hz, map_zero])⟩

set_option maxRecDepth 2048 in
set_option maxHeartbeats 12500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The generic affine Fermat point is obtained by the two secant
parameters in its function field, so the induced coordinate map is injective. -/
theorem fermatSecantAffineChartHom_injective {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    Function.Injective (fermatSecantAffineChartHom hξ) := by
  letI : CharZero (E K) := ⟨fun m n h => Nat.cast_injective (R := K)
    ((algebraMap K (E K)).injective (by simpa only [map_natCast] using h))⟩
  let e : A K →ₐ[K] E K := IsScalarTower.toAlgHom K (A K) (E K)
  have he : Function.Injective e := IsFractionRing.injective (A K) (E K)
  let w : Fin 4 → E K := e ∘ affinePoint K
  let ζ := algebraMap K (E K) ξ
  have hζ : IsPrimitiveRoot ζ 3 := hξ.map_of_injective (algebraMap K (E K)).injective
  have hw : fermatCubic w = 0 := by
    have h := congrArg e (affinePoint_on_cubic K)
    simpa only [fermatCubic, w, Function.comp_apply, map_sum, map_pow, map_zero] using h
  let d := fermatSecantDecomposition ζ w
  let p := fermatFirstLine d.1 d.2.1
  let q := fermatSecondLine ζ d.2.2.1 d.2.2.2
  have hD : fermatSecantInverseDenominators ξ w = (d.1, d.2.2.1, cubicSecantRight p q) := by
    simp only [fermatSecantInverseDenominators, fermatSecantComponents_field, d, ζ, p, q]
  obtain ⟨h₁, h₂, h₃⟩ := affinePoint_inverseDenominators_ne_zero K hξ
  have hn : d.1 ≠ 0 ∧ d.2.2.1 ≠ 0 ∧ cubicSecantRight p q ≠ 0 := by
    let t := (d.1, d.2.2.1, cubicSecantRight p q)
    change t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0
    have hMap := fermatSecantInverseDenominators_map e ξ (affinePoint K)
    change fermatSecantInverseDenominators ξ w = _ at hMap
    have ht : fermatSecantInverseDenominators ξ w = t := hD
    rw [← ht, hMap]
    exact ⟨by simpa only [map_zero] using he.ne h₁, by simpa only [map_zero] using he.ne h₂,
      by simpa only [map_zero] using he.ne h₃⟩
  obtain ⟨s, hs⟩ := fermatCubic_recovered_by_affineSecant hζ w hw hn.1 hn.2.1 hn.2.2
  let x : Fin 2 → E K := ![d.2.1 / d.1, d.2.2.2 / d.2.2.1]
  have hw₃ : w 3 = 1 := by
    change e (Fin.lastCases 1 fermatAffineChartCoordinate (Fin.last 3)) = 1
    rw [Fin.lastCases_last, map_one]
  have hx₃ : fermatAffineSecant ζ (x 0) (x 1) 3 = (s : E K) := by
    have h := congrFun hs 3
    change fermatAffineSecant ζ (x 0) (x 1) 3 = (s : E K) * w 3 at h
    rwa [hw₃, mul_one] at h
  have hx : fermatAffineSecant ζ (x 0) (x 1) 3 ≠ 0 := by
    rw [hx₃]
    exact s.ne_zero
  let f := fermatSecantAffineChartHom hξ
  let g := fermatSecantEvaluation ξ x hx
  have hComp : g.comp f = e := by
    apply fermatAffineChartHom_ext
    intro i
    change g (f (fermatAffineChartCoordinate i)) = _
    rw [fermatSecantAffineChartHom_coordinate, fermatSecantEvaluation_coordinate]
    change fermatAffineSecant ζ (x 0) (x 1) i.castSucc /
      fermatAffineSecant ζ (x 0) (x 1) 3 = e (fermatAffineChartCoordinate i)
    have h := congrFun hs i.castSucc
    change fermatAffineSecant ζ (x 0) (x 1) i.castSucc =
      (s : E K) * w i.castSucc at h
    have hw' : w i.castSucc = e (fermatAffineChartCoordinate i) := by
      simp [w, affinePoint]
    rw [h, hx₃, hw']
    exact (div_eq_iff s.ne_zero).mpr (mul_comm _ _)
  intro a b hab
  apply he
  rw [← hComp]
  exact congrArg g hab

end

end Uniruledness.AbelianCover
