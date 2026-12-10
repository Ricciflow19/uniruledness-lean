import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Differentials of branch ratios
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential

noncomputable section

universe u

variable {k A S : Type u} [Field k] [CommRing A] [CommRing S]
  [Algebra k A] [Algebra A S] [Algebra k S] [IsScalarTower k A S]
variable {F : Type*} [Field F]

/-- The coefficients of a differential evaluated at a field-valued point. -/
def branchDifferentialAt (g : A →+* F) (b : Module.Basis (Fin 3) A Ω[A⁄k])
    (a : A) : Fin 3 → F :=
  fun j => g (b.repr (D k A a) j)

/-- Transport the reference differential basis across an étale base change. -/
def branchDifferentialBasis [Algebra.FormallyEtale A S]
    (b : Module.Basis (Fin 3) A Ω[A⁄k]) : Module.Basis (Fin 3) S Ω[S⁄k] :=
  (b.baseChange S).map (tensorKaehlerEquivOfFormallyEtale k A S)

theorem branchDifferentialAt_baseChange [Algebra.FormallyEtale A S]
    (g : S →+* F) (b : Module.Basis (Fin 3) A Ω[A⁄k]) (a : A) :
    branchDifferentialAt g (branchDifferentialBasis (S := S) b) (algebraMap A S a) =
      branchDifferentialAt (g.comp (algebraMap A S)) b a := by
  funext j
  unfold branchDifferentialAt branchDifferentialBasis
  rw [Module.Basis.map_repr, LinearEquiv.trans_apply,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  rfl

theorem branchDifferentialBasis_apply [Algebra.FormallyEtale A S]
    (b : Module.Basis (Fin 3) A Ω[A⁄k]) (x : Fin 3 → A) (hx : ∀ i, b i = D k A (x i))
    (i : Fin 3) :
    branchDifferentialBasis (S := S) b i = D k S (algebraMap A S (x i)) := by
  apply (tensorKaehlerEquivOfFormallyEtale k A S).symm.injective
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  change (tensorKaehlerEquivOfFormallyEtale k A S).symm
    (tensorKaehlerEquivOfFormallyEtale k A S ((b.baseChange S) i)) = _
  rw [LinearEquiv.symm_apply_apply, Module.Basis.baseChange_apply, hx]

/-- At a zero of the numerator, dividing by a unit multiplies the differential
by the inverse of the value of that unit. -/
theorem branchDifferentialAt_ratio (g : A →+* F) (b : Module.Basis (Fin 3) A Ω[A⁄k])
    (s : A) (v : Aˣ) (hs : g s = 0) :
    branchDifferentialAt g b ((↑v⁻¹ : A) * s) =
      (v⁻¹.map g.toMonoidHom : Fˣ) • branchDifferentialAt g b s := by
  funext j
  unfold branchDifferentialAt
  rw [Derivation.leibniz]
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    map_mul, hs, zero_mul, add_zero]
  rfl

theorem branchDifferentials_ratio_independent {ι : Type*} (g : A →+* F)
    (b : Module.Basis (Fin 3) A Ω[A⁄k]) (s : ι → A) (v : ι → Aˣ)
    (hs : ∀ i, g (s i) = 0) (hInd : LinearIndependent F (branchDifferentialAt g b ∘ s)) :
    LinearIndependent F (fun i => branchDifferentialAt g b ((↑(v i)⁻¹ : A) * s i)) := by
  have h : (fun i => branchDifferentialAt g b ((↑(v i)⁻¹ : A) * s i)) =
      (fun i => ((v i)⁻¹.map g.toMonoidHom : Fˣ)) • (branchDifferentialAt g b ∘ s) := by
    funext i
    exact branchDifferentialAt_ratio g b (s i) (v i) (hs i)
  rw [h]
  exact hInd.units_smul _

end

end Uniruledness.AbelianCover
