import Uniruledness.AbelianCover.HolomorphicAffineFunctionHOne
import Uniruledness.AbelianCover.NormalizationAnalyticFunctionVertexEquiv

/-!
# Čech primitives for the normalization's functions over a toric vertex
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite Set TopologicalSpace TopCat.Presheaf Uniruledness.AppendixA
open scoped AlgebraicGeometry

noncomputable section

private abbrev Y := toricComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev c₀ (_ : Unit) := OpenPartialHomeomorph.refl V
private abbrev P := normalizationAnalyticFunctionDirectImage.obj
private abbrev Coeff (i : MaximalChart) (U : Opens Y) :=
  holomorphicFunctions c₀ (toricVertexCoordinateOpen i U)

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem vertexEquiv_symm_restrict {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3)
    (i : MaximalChart) {U W : Opens Y} (h : U ≤ W) (hW : W ≤ toricAnalyticVertexOpen i)
    (b : P.obj (op W)) :
    (normalizationAnalyticFunctionVertexEquiv hξ i U (h.trans hW)).symm (P.map (homOfLE h).op b) =
      fun a => holomorphicFunctionsRestrict c₀ (toricVertexCoordinateOpen_mono i h)
        ((normalizationAnalyticFunctionVertexEquiv hξ i W hW).symm b a) := by
  apply (normalizationAnalyticFunctionVertexEquiv hξ i U (h.trans hW)).injective
  rw [LinearEquiv.apply_symm_apply, ← normalizationAnalyticFunctionVertexEquiv_restrict hξ i h hW,
    LinearEquiv.apply_symm_apply]

private def extendCoefficient {i : MaximalChart} {U : Opens Y} (b : Coeff i U) (z : V) : ℂ := by
  classical
  exact if hz : z ∈ toricVertexCoordinateOpen i U then b.val ⟨z, hz⟩ else 0

private theorem extendCoefficient_apply {i : MaximalChart} {U : Opens Y} (b : Coeff i U)
    {z : V} (hz : z ∈ toricVertexCoordinateOpen i U) : extendCoefficient b z = b.val ⟨z, hz⟩ :=
  dite_eq_left hz

set_option maxHeartbeats 18500000 in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- Holomorphic sections of the actual direct image over a toric
vertex admit degree-one Čech primitives on every point-indexed cover. -/
theorem normalizationAnalyticFunctionDirectImage_hasCechOnePrimitivesOn_vertex
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (i : MaximalChart) :
    TopologicalModuleHasCechOnePrimitivesOn normalizationAnalyticFunctionDirectImage
      (toricAnalyticVertexOpen i) := by
  classical
  let W := toricAnalyticVertexOpen i
  intro U hCover b hb
  have hU (p : W) : U p ≤ W := by
    change U p ≤ toricAnalyticVertexOpen i
    rw [← hCover]
    exact le_iSup U p
  let E (D : Opens Y) (hD : D ≤ W) := normalizationAnalyticFunctionVertexEquiv hξ i D hD
  let C (p q : W) := U p ⊓ U q
  have hC (p q : W) : C p q ≤ W := inf_le_left.trans (hU p)
  let v (p q : W) (a : CoverCharacter) : Coeff i (C p q) :=
    (E (C p q) (hC p q)).symm (b p q) a
  let O (p : W) := toricVertexCoordinateOpen i (U p)
  let d (a : CoverCharacter) (p q : W) := extendCoefficient (v p q a)
  have hCov (z : V) : ∃ p : W, z ∈ O p := by
    have hz : toricComplexVertexMap i z ∈ W := by
      change toricComplexVertexMap i z ∈ (toricComplexVertexChart i).source
      rw [toricComplexVertexChart_source]
      exact mem_range_self z
    have hZU : toricComplexVertexMap i z ∈ iSup U := by
      rw [hCover]
      exact hz
    obtain ⟨p, hp⟩ := Opens.mem_iSup.mp hZU
    exact ⟨p, hp⟩
  have hDiff (a : CoverCharacter) (p q : W) :
      DifferentiableOn ℂ (d a p q) ((O p : Set V) ∩ O q) :=
    (mem_holomorphicFunctions_identity_iff _ (v p q a).val (d a p q)
      (fun z => extendCoefficient_apply (v p q a) z.property)).mp (v p q a).property
  have hCoc (a : CoverCharacter) (p q r : W) (z : V) (hp : z ∈ O p) (hq : z ∈ O q) (hr : z ∈ O r) :
      d a p r z = d a p q z + d a q r z := by
    let D := U p ⊓ U q ⊓ U r
    have hpr : D ≤ C p r := le_inf (inf_le_left.trans inf_le_left) inf_le_right
    have hpq : D ≤ C p q := inf_le_left
    have hqr : D ≤ C q r := le_inf (inf_le_left.trans inf_le_right) inf_le_right
    have hD : D ≤ W := hpr.trans (hC p r)
    let ev : (CoverCharacter → Coeff i D) → ℂ := fun w => (w a).val ⟨z, ⟨⟨hp, hq⟩, hr⟩⟩
    have eq := hb p q r
    change P.map (homOfLE hpr).op (b p r) =
      P.map (homOfLE hpq).op (b p q) + P.map (homOfLE hqr).op (b q r) at eq
    have he := congrArg ((E D hD).symm : P.obj (op D) → (CoverCharacter → Coeff i D)) eq
    rw [map_add] at he
    change (E D hD).symm (P.map (homOfLE hpr).op (b p r)) =
      (E D hD).symm (P.map (homOfLE hpq).op (b p q)) +
        (E D hD).symm (P.map (homOfLE hqr).op (b q r)) at he
    rw [vertexEquiv_symm_restrict hξ i hpr (hC p r) (b p r),
      vertexEquiv_symm_restrict hξ i hpq (hC p q) (b p q),
      vertexEquiv_symm_restrict hξ i hqr (hC q r) (b q r)] at he
    have hEval := congrArg ev he
    change (v p r a).val ⟨z, hp, hr⟩ =
      (v p q a).val ⟨z, hp, hq⟩ + (v q r a).val ⟨z, hq, hr⟩ at hEval
    simpa only [d, extendCoefficient_apply (v p r a) (show z ∈ toricVertexCoordinateOpen i (C p r) from ⟨hp, hr⟩),
      extendCoefficient_apply (v p q a) (show z ∈ toricVertexCoordinateOpen i (C p q) from ⟨hp, hq⟩),
      extendCoefficient_apply (v q r a) (show z ∈ toricVertexCoordinateOpen i (C q r) from ⟨hq, hr⟩)] using hEval
  choose w hw hEq using fun a =>
    exists_holomorphicCechOnePrimitive_affineSpace (fun p => O p) (fun p => (O p).isOpen)
      hCov (d a) (hDiff a) (hCoc a)
  let s (p : W) (a : CoverCharacter) : Coeff i (U p) :=
    ⟨fun z => w a p z.val,
      (mem_holomorphicFunctions_identity_iff _ _ (w a p) (fun _ => rfl)).mpr (hw a p)⟩
  refine ⟨fun p => E (U p) (hU p) (s p), fun p q => ?_⟩
  apply (E (C p q) (hC p q)).symm.injective
  change (E (C p q) (hC p q)).symm (b p q) = (E (C p q) (hC p q)).symm
    (P.map (homOfLE inf_le_right).op (E (U q) (hU q) (s q)) -
      P.map (homOfLE inf_le_left).op (E (U p) (hU p) (s p)))
  rw [map_sub, vertexEquiv_symm_restrict hξ i inf_le_right (hU q),
    vertexEquiv_symm_restrict hξ i inf_le_left (hU p)]
  simp only [E, LinearEquiv.symm_apply_apply]
  funext a
  apply Subtype.ext
  funext z
  have hz : z.val ∈ toricVertexCoordinateOpen i (C p q) := z.property
  have he := hEq a p q z.val hz.1 hz.2
  rw [show d a p q z.val = (v p q a).val z from extendCoefficient_apply _ hz] at he
  exact he

end

end Uniruledness.AbelianCover
