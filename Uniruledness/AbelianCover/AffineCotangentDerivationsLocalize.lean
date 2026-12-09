import Mathlib.RingTheory.Etale.Kaehler

/-!
# Extending derivations across affine localizations
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential TensorProduct

noncomputable section

variable {K A B M : Type*} [CommRing K] [CommRing A] [CommRing B]
variable [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
variable [AddCommGroup M] [Module K M] [Module A M] [Module B M]
variable [IsScalarTower K A M] [IsScalarTower K B M] [IsScalarTower A B M]

set_option maxHeartbeats 4300000 in
set_option backward.isDefEq.respectTransparency false in
/-- A derivation on a localization is determined by its restriction to
the original ring. -/
theorem derivation_compAlgebraMap_injective_of_isLocalization (S : Submonoid A) [IsLocalization S B] :
    Function.Injective (fun d : Derivation K B M => d.compAlgebraMap A) := by
  intro d e h
  let f := d.liftKaehlerDifferential - e.liftKaehlerDifferential
  have hKer : Submodule.span B (Set.range (KaehlerDifferential.map K K A B ∘ D K A)) ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    change d.liftKaehlerDifferential (KaehlerDifferential.map K K A B (D K A x)) -
      e.liftKaehlerDifferential (KaehlerDifferential.map K K A B (D K A x)) = 0
    rw [map_D, Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D]
    exact sub_eq_zero.mpr (DFunLike.congr_fun h x)
  rw [KaehlerDifferential.span_range_map_derivation_of_isLocalization K A B S] at hKer
  apply DFunLike.ext
  intro x
  have hx : D K B x ∈ f.ker := hKer (Submodule.mem_top)
  change d.liftKaehlerDifferential (D K B x) - e.liftKaehlerDifferential (D K B x) = 0 at hx
  rw [Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D] at hx
  exact sub_eq_zero.mp hx

set_option maxHeartbeats 4400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Extend a derivation uniquely from an affine ring to its localization
when the target already carries the localized module action. -/
def derivationEquivOfIsLocalization (S : Submonoid A) [IsLocalization S B] :
    Derivation K B M ≃ Derivation K A M := by
  letI := Algebra.FormallyEtale.of_isLocalization (Rₘ := B) S
  let E := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A B
  let ext (d : Derivation K A M) : Derivation K B M :=
    ((d.liftKaehlerDifferential.liftBaseChange B).comp E.symm.toLinearMap).compDer (D K B)
  have hRight (d : Derivation K A M) : (ext d).compAlgebraMap A = d := by
    apply DFunLike.ext
    intro x
    change (d.liftKaehlerDifferential.liftBaseChange B) (E.symm (D K B (algebraMap A B x))) = d x
    rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul, one_smul,
      Derivation.liftKaehlerDifferential_comp_D]
  exact
    { toFun := fun d => d.compAlgebraMap A
      invFun := ext
      left_inv := fun d => derivation_compAlgebraMap_injective_of_isLocalization S (hRight _)
      right_inv := hRight }

end

end Uniruledness.AbelianCover
