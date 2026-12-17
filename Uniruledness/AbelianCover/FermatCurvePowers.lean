import Uniruledness.AbelianCover.ProjectiveFermatCurve
import Uniruledness.AbelianCover.ProjectiveProductEmbedding

/-!
# Explicit products of the smooth projective Fermat curve
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Uniruledness.AppendixA

noncomputable section

variable (K : Type) [Field K] [CharZero K]

private def fermatPowerData : ℕ → Σ T : Scheme.{0}, T ⟶ Spec (CommRingCat.of K)
  | 0 => ⟨fermatPlaneCurve K, fermatPlaneCurveMap K⟩
  | m + 1 =>
    let t := (fermatPowerData m).2
    let c := fermatPlaneCurveMap K
    ⟨pullback t c, pullback.fst t c ≫ t⟩

/-- The product of `m + 1` copies of the Fermat plane cubic. -/
abbrev fermatPower (m : ℕ) := (fermatPowerData K m).1

/-- The structure map of the product over the ground field. -/
abbrev fermatPowerMap (m : ℕ) := (fermatPowerData K m).2

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
theorem fermatPowerMap_smoothProper (m : ℕ) :
    IsProper (fermatPowerMap K m) ∧ SmoothOfRelativeDimension (m + 1) (fermatPowerMap K m) := by
  induction m with
  | zero =>
    exact ⟨fermatPlaneCurveMap_isProper K, fermatPlaneCurveMap_smoothOfRelativeDimension K⟩
  | succ m ih =>
    let x := fermatPowerMap K m
    let y := fermatPlaneCurveMap K
    letI : IsProper x := ih.1
    letI : IsProper y := fermatPlaneCurveMap_isProper K
    letI : SmoothOfRelativeDimension (m + 1) x := ih.2
    letI : SmoothOfRelativeDimension 1 y := fermatPlaneCurveMap_smoothOfRelativeDimension K
    change IsProper (pullback.fst x y ≫ x) ∧ SmoothOfRelativeDimension (m + 1 + 1) (pullback.fst x y ≫ x)
    refine ⟨inferInstance, ?_⟩
    rw [Nat.add_comm (m + 1) 1]
    infer_instance

private def fermatPowerPoint (m : ℕ) :
    {x : Spec (CommRingCat.of K) ⟶ fermatPower K m // x ≫ fermatPowerMap K m = 𝟙 _} :=
  match m with
  | 0 => ⟨fermatPlaneCurvePoint K, fermatPlaneCurvePoint_comp_structureMap K⟩
  | m + 1 =>
    let p := fermatPowerPoint m
    let h := fermatPlaneCurvePoint_comp_structureMap K
    let l := pullback.lift p.val (fermatPlaneCurvePoint K) (p.property.trans h.symm)
    ⟨l, by
      change l ≫ pullback.fst (fermatPowerMap K m) (fermatPlaneCurveMap K) ≫ fermatPowerMap K m = _
      rw [← Category.assoc, show l ≫ pullback.fst _ _ = p.val from pullback.lift_fst _ _ _]
      exact p.property⟩

/-- Each explicit product has a ground-field point. -/
theorem fermatPower_hasPoint (m : ℕ) :
    ∃ x : Spec (CommRingCat.of K) ⟶ fermatPower K m, x ≫ fermatPowerMap K m = 𝟙 _ :=
  ⟨(fermatPowerPoint K m).val, (fermatPowerPoint K m).property⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each product embeds as a closed subscheme of a finite-coordinate projective space. -/
theorem fermatPower_has_projectiveEmbedding (m : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I),
      ∃ j : fermatPower K m ⟶ polynomialProjectiveSpace I K,
        IsClosedImmersion j ∧ j ≫ polynomialProjectiveStructureMap I K = fermatPowerMap K m := by
  induction m with
  | zero =>
    refine ⟨Fin 3, inferInstance, inferInstance, projectiveHypersurfaceInclusion _, inferInstance, rfl⟩
  | succ m ih =>
    obtain ⟨I, hI, hNonempty, j, hJ, hj⟩ := ih
    letI : Fintype I := hI
    letI : Nonempty I := hNonempty
    let k : fermatPlaneCurve K ⟶ polynomialProjectiveSpace (Fin 3) K := projectiveHypersurfaceInclusion _
    obtain ⟨f, hF, hf⟩ := exists_projectiveProductEmbedding K (fermatPowerMap K m) (fermatPlaneCurveMap K)
      j k hJ (inferInstanceAs (IsClosedImmersion k)) hj rfl
    exact ⟨I × Fin 3, inferInstance, inferInstance, f, hF, hf⟩

end

end Uniruledness.AbelianCover
