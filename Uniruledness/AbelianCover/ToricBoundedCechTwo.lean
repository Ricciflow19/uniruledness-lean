import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Uniruledness.AbelianCover.NegativeHRelativeCechVanishing

/-!
# Uniform bounds for negative toric Čech primitives
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

private abbrev Edges := MaximalChart → MaximalChart → ℂ
private abbrev Triangles := MaximalChart → MaximalChart → MaximalChart → ℂ

private def edgeDifferential : Edges →ₗ[ℂ] Triangles where
  toFun c x y z := c y z - c x z + c x y
  map_add' c d := by
    ext x y z
    simp only [Pi.add_apply]
    abel
  map_smul' a c := by
    ext x y z
    simp only [Pi.smul_apply, smul_add, smul_sub, RingHom.id_apply]

private def allowedEdges (P : Finset (Fin 6)) : Submodule ℂ Edges where
  carrier := {c | ∀ x y, {x, y} ∈ excludedCechFaces P → c x y = 0}
  zero_mem' := by simp
  add_mem' ha hb := fun x y h => by simp only [Pi.add_apply, ha x y h, hb x y h, add_zero]
  smul_mem' a c hc := fun x y h => by simp only [Pi.smul_apply, hc x y h, smul_zero]

private def allowedCycles (P : Finset (Fin 6)) : Submodule ℂ Triangles where
  carrier := {b | (∀ x y z w, b y z w - b x z w + b x y w - b x y z = 0) ∧
    (∀ x y z, {x, y, z} ∈ excludedCechFaces P → b x y z = 0)}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    refine ⟨fun x y z w => ?_, fun x y z h => ?_⟩
    · simp only [Pi.add_apply]
      calc
        _ = (a y z w - a x z w + a x y w - a x y z) +
          (b y z w - b x z w + b x y w - b x y z) := by abel
        _ = 0 := by rw [ha.1 x y z w, hb.1 x y z w, zero_add]
    · simp only [Pi.add_apply, ha.2 x y z h, hb.2 x y z h, add_zero]
  smul_mem' a b hb := by
    refine ⟨fun x y z w => ?_, fun x y z h => ?_⟩
    · simp only [Pi.smul_apply, ← smul_add, ← smul_sub, hb.1 x y z w, smul_zero]
    · simp only [Pi.smul_apply, hb.2 x y z h, smul_zero]

private abbrev primitiveDomain (P : Finset (Fin 6)) :=
  allowedEdges P ⊓ (allowedCycles P).comap edgeDifferential

private def restrictedDifferential (P : Finset (Fin 6)) :
    primitiveDomain P →ₗ[ℂ] allowedCycles P :=
  (edgeDifferential.comp (primitiveDomain P).subtype).codRestrict
    (allowedCycles P) (fun c => c.property.2)

set_option backward.isDefEq.respectTransparency false in
private theorem degreeTwo_primitive_bound_for_mask (k : ℤ) (hk : 0 < k)
    (P : Finset (Fin 6)) (m : Ray) (hm : negativeHBadRays k m = P) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ b : Triangles, b ∈ allowedCycles P →
        ∃ c : Edges, c ∈ allowedEdges P ∧ edgeDifferential c = b ∧ ‖c‖ ≤ C * ‖b‖ := by
  have hSurj : Function.Surjective (restrictedDifferential P) := by
    intro b
    have hClosed : ∀ x y z w, b.1 y z w - b.1 x z w + b.1 x y w - b.1 x y z = 0 :=
      b.property.1
    have hZero : ∀ x y z, {x, y, z} ∈ excludedCechFaces P → b.1 x y z = 0 := b.property.2
    obtain ⟨c, hc, he⟩ := negativeHRelativeCechTwo_exact k hk m b.1 hClosed
      (fun x y z h => hZero x y z (hm ▸ h))
    have hd : edgeDifferential c = b.1 := funext fun x => funext fun y =>
      funext fun z => (he x y z).symm
    refine ⟨⟨c, ⟨?_, ?_⟩⟩, Subtype.ext hd⟩
    · exact fun x y h => hc x y (hm.symm ▸ h)
    · change edgeDifferential c ∈ allowedCycles P
      rw [hd]
      exact b.property
  obtain ⟨S, hS⟩ := (restrictedDifferential P).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hSurj)
  let lift := S.toContinuousLinearMap
  refine ⟨‖lift‖, lift.opNorm_nonneg, fun b hb => ?_⟩
  let y : allowedCycles P := ⟨b, hb⟩
  let x := S y
  have hxy : restrictedDifferential P x = y := LinearMap.congr_fun hS y
  exact ⟨x.val, x.property.1, congrArg Subtype.val hxy, lift.le_opNorm y⟩

set_option backward.isDefEq.respectTransparency false in
/-- For each negative twist, the weights have uniformly bounded relative
degree-two primitives. The bound is taken over the finitely many
possible sets of bad rays. -/
theorem negativeHRelativeCechTwo_exact_bounded (k : ℤ) (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : Ray) (b : Triangles),
      (∀ x y z w, b y z w - b x z w + b x y w - b x y z = 0) →
      (∀ x y z, {x, y, z} ∈ excludedCechFaces (negativeHBadRays k m) → b x y z = 0) →
      ∃ c : Edges,
        (∀ x y, {x, y} ∈ excludedCechFaces (negativeHBadRays k m) → c x y = 0) ∧
        (∀ x y z, b x y z = c y z - c x z + c x y) ∧ ‖c‖ ≤ C * ‖b‖ := by
  classical
  have hBound (P : Finset (Fin 6)) :
      ∃ C : ℝ, 0 ≤ C ∧ ((∃ m, negativeHBadRays k m = P) →
        ∀ b : Triangles, b ∈ allowedCycles P →
          ∃ c : Edges, c ∈ allowedEdges P ∧ edgeDifferential c = b ∧ ‖c‖ ≤ C * ‖b‖) := by
    by_cases h : ∃ m, negativeHBadRays k m = P
    · obtain ⟨C, hC, h⟩ := degreeTwo_primitive_bound_for_mask k hk P h.choose h.choose_spec
      exact ⟨C, hC, fun _ => h⟩
    · exact ⟨0, le_rfl, fun H => (h H).elim⟩
  choose C hC hLift using hBound
  refine ⟨∑ P, C P, Finset.sum_nonneg (fun P _ => hC P), ?_⟩
  intro m b hb hZero
  let P := negativeHBadRays k m
  obtain ⟨c, hc, he, hn⟩ := hLift P ⟨m, rfl⟩ b ⟨hb, hZero⟩
  refine ⟨c, hc, fun x y z => ?_, hn.trans ?_⟩
  · exact congrFun (congrFun (congrFun he.symm x) y) z
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact Finset.single_le_sum (fun Q _ => hC Q) (Finset.mem_univ P)

end

end Uniruledness.AbelianCover
