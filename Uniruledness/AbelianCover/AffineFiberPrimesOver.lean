import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.RingTheory.Ideal.Over

/-!
# Affine fibers and primes lying over the base point
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory

universe u

noncomputable section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {U : Y.Opens}
variable (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))

/-- The spectra of the affine section rings give the original map on the open charts. -/
theorem affineFiber_chartSquare :
    Spec.map (f.app U) ≫ hU.fromSpec = hV.fromSpec ≫ f := by
  rw [Scheme.Hom.app_eq_appLE]
  exact hU.SpecMap_appLE_fromSpec f hV le_rfl

include hV in
set_option maxHeartbeats 4800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The points of a scheme fiber above an affine open are exactly the
primes of the affine inverse image lying over the chosen base prime. -/
def affineFiberPrimesOverEquiv (p : Spec Γ(Y, U)) :
    letI := (f.app U).hom.toAlgebra
    p.asIdeal.primesOver Γ(X, f ⁻¹ᵁ U) ≃ f.fiber (hU.fromSpec p) := by
  letI := (f.app U).hom.toAlgebra
  let g := Spec.map (f.app U)
  let i := hU.fromSpec
  let j := hV.fromSpec
  have hMap (q : Spec Γ(X, f ⁻¹ᵁ U)) : i (g q) = f (j q) := by
    simpa only [Scheme.Hom.comp_apply] using
      congrArg (fun k : Spec Γ(X, f ⁻¹ᵁ U) ⟶ Y => k q) (affineFiber_chartSquare f hU hV)
  let t : p.asIdeal.primesOver Γ(X, f ⁻¹ᵁ U) → f ⁻¹' {i p} := fun P =>
    ⟨j ⟨P.1, Ideal.primesOver.isPrime p.asIdeal P⟩, by
      apply Set.mem_singleton_iff.mpr
      rw [← hMap]
      apply congrArg i
      apply PrimeSpectrum.ext
      exact (Ideal.over_def P.1 p.asIdeal).symm⟩
  have hBij : Function.Bijective t := by
    constructor
    · intro P Q h
      apply Subtype.ext
      have he : j (⟨P.1, Ideal.primesOver.isPrime p.asIdeal P⟩ : Spec Γ(X, f ⁻¹ᵁ U)) =
          j (⟨Q.1, Ideal.primesOver.isPrime p.asIdeal Q⟩ : Spec Γ(X, f ⁻¹ᵁ U)) :=
        congrArg (fun y : f ⁻¹' {i p} => (y : X)) h
      exact congrArg PrimeSpectrum.asIdeal (j.isOpenEmbedding.injective he)
    · intro y
      have hy : f y.1 = i p := Set.mem_singleton_iff.mp y.2
      have hp : i p ∈ U := by
        change i p ∈ (U : Set Y)
        rw [← hU.range_fromSpec]
        exact ⟨p, rfl⟩
      have hY : y.1 ∈ Set.range j := by
        change y.1 ∈ Set.range hV.fromSpec
        rw [hV.range_fromSpec]
        change f y.1 ∈ U
        rw [hy]
        exact hp
      obtain ⟨q, hq⟩ := hY
      have he : g q = p := i.isOpenEmbedding.injective ((hMap q).trans (by rw [hq, hy]))
      have hOver : q.asIdeal.LiesOver p.asIdeal := ⟨(congrArg PrimeSpectrum.asIdeal he).symm⟩
      exact ⟨⟨q.asIdeal, q.isPrime, hOver⟩, Subtype.ext hq⟩
  exact (Equiv.ofBijective t hBij).trans (f.fiberHomeo (i p)).symm.toEquiv

@[simp]
theorem affineFiberPrimesOverEquiv_fiberι (p : Spec Γ(Y, U)) :
    letI := (f.app U).hom.toAlgebra
    ∀ P : p.asIdeal.primesOver Γ(X, f ⁻¹ᵁ U),
      f.fiberι (hU.fromSpec p) (affineFiberPrimesOverEquiv f hU hV p P) =
        hV.fromSpec ⟨P.1, Ideal.primesOver.isPrime p.asIdeal P⟩ := by
  letI := (f.app U).hom.toAlgebra
  intro P
  change f.fiberι (hU.fromSpec p) ((f.fiberHomeo (hU.fromSpec p)).symm _) = _
  rw [Scheme.Hom.fiberι_fiberHomeo_symm] <;> rfl

end

end Uniruledness.AbelianCover
