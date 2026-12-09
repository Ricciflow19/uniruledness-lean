import Uniruledness.AbelianCover.BranchLocalCoordinates
import Uniruledness.AbelianCover.BranchPointLocalization

/-!
# Mixed branch coordinates on a principal refinement of an affine chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential

universe u

noncomputable section

variable (K A : Type u) [Field K] [CommRing A] [Algebra K A] [Algebra.Smooth K A]
variable {F : Type*} [Field F]

set_option maxHeartbeats 6700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Two successive principal localizations providing mixed branch
coordinates can be treated as one principal localization of the
original ring, with a denominator nonvanishing at the chosen point. -/
theorem branchPoint_exists_principalEtaleRefinement (f : A →+* F)
    (b : Module.Basis (Fin 3) A Ω[A⁄K]) (x : Fin 3 → A) (hb : ∀ i, b i = D K A (x i))
    (s : Fin 4 → A) (hCover : Ideal.span (Set.range s) = ⊤)
    (hInd : LinearIndependent F
      (fun i : {j : Fin 4 // f (s j) = 0} => branchDifferentialAt f b (s i.val))) :
    ∃ (c : A) (d : Localization.Away c) (q : A),
      let S := Localization.Away c
      let T := Localization.Away d
      let p := (algebraMap S T).comp (algebraMap A S)
      letI : Algebra A T := p.toAlgebra
      IsLocalization.Away q T ∧ f q ≠ 0 ∧
        ∃ (π : Equiv.Perm (Fin 4)) (v : Tˣ) (J : Finset (Fin 3)) (r : Fin 3 → T),
          let s' := p ∘ s
          s' (π 3) = (v : T) ∧
          (∀ j ∈ J, r j = branchLocalRatio (s' ∘ π) v j) ∧
          (∀ j ∉ J, IsUnit (branchLocalRatio (s' ∘ π) v j)) ∧
          Etale (cubeChartCoordinateMap K T r) := by
  obtain ⟨c, g, π, v, J, hg, hv, hZero, hUnit, hActive⟩ :=
    branchPoint_exists_unitDenominator f b s hCover hInd
  let S := Localization.Away c
  letI : Algebra.Etale A S := Algebra.Etale.of_isLocalizationAway c
  letI : Algebra.Smooth K S := Algebra.Smooth.comp K A S
  let s' := algebraMap A S ∘ s ∘ π
  let b' := branchDifferentialBasis (S := S) b
  let x' := algebraMap A S ∘ x
  have hb' (j : Fin 3) : b' j = D K S (x' j) :=
    branchDifferentialBasis_apply b x hb j
  obtain ⟨r, d, _, hgd, hr, hu, he⟩ :=
    branchRatios_exist_etaleCoordinates K S g 1 (by simp) b' x' hb' s' v J hZero hUnit hActive
  let T := Localization.Away d
  let p := (algebraMap S T).comp (algebraMap A S)
  letI : Algebra A T := p.toAlgebra
  letI : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let a := (IsLocalization.Away.sec c d).1
  let q := c * a
  have hLoc : IsLocalization.Away q T :=
    IsLocalization.Away.mul_of_associated S c a d (IsLocalization.Away.associated_sec_fst c d)
  have hEval (t : A) : g (algebraMap A S t) = f t := DFunLike.congr_fun hg t
  have hc : f c ≠ 0 := by
    rw [← hEval]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := S) c).map g).ne_zero
  have ha : f a ≠ 0 := by
    have h := congrArg g (IsLocalization.Away.sec_spec c d)
    rw [map_mul, hEval, hEval, map_pow] at h
    rw [← h]
    exact mul_ne_zero hgd (pow_ne_zero _ hc)
  have hq : f q ≠ 0 := by
    rw [show q = c * a from rfl, map_mul]
    exact mul_ne_zero hc ha
  let vT := v.map (algebraMap S T).toMonoidHom
  refine ⟨c, d, q, hLoc, hq, π, vT, J, algebraMap S T ∘ r, ?_, hr, hu, he⟩
  exact congrArg (algebraMap S T) hv

end

end Uniruledness.AbelianCover
