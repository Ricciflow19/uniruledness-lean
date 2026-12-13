import Uniruledness.AbelianCover.CoordinateRelativeTwoFormHomotopy

/-!
# Contracting the second coordinate in a product chart
-/

namespace Uniruledness.AbelianCover

open Set Filter ContinuousAlternatingMap MeasureTheory
open scoped ContDiff Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

attribute [local instance 1001] NormedAddCommGroup.toSeminormedAddCommGroup NormedSpace.toModule

private abbrev TwoForm := (E × F) [⋀^Fin 2]→L[ℝ] ℝ

/-- The horizontal projection regarded as an endomorphism of the product. -/
def coordinateHorizontalProjection : (E × F) →L[ℝ] (E × F) :=
  (ContinuousLinearMap.inl ℝ E F).comp (ContinuousLinearMap.fst ℝ E F)

local notation "Q" => coordinateHorizontalProjection (E := E) (F := F)

@[simp] theorem coordinateHorizontalProjection_apply (p : E × F) :
    Q p = (p.1, 0) := rfl

private theorem coordinateVerticalLinearHomotopy_apply (t : ℝ) (p : E × F) :
    coordinateLinearHomotopy Q t p = (p.1, t • p.2) := by
  change (p.1, 0) + t • (p - (p.1, 0)) = _
  ext <;> simp

private abbrev shiftedDomain (S : Set E) (T : Set F) (b : F) :=
  (fun p : E × F => p + (0, b)) ⁻¹' (S ×ˢ T)

private theorem shiftedDomain_stable {S : Set E} {T : Set F} {b : F}
    (hConv : Convex ℝ T) (hb : b ∈ T) :
    ∀ p ∈ shiftedDomain S T b, ∀ t ∈ Icc (0 : ℝ) 1,
      coordinateLinearHomotopy Q t p ∈ shiftedDomain S T b := by
  intro p hp t ht
  rw [coordinateVerticalLinearHomotopy_apply]
  change p.1 + 0 ∈ S ∧ t • p.2 + b ∈ T
  change p.1 + 0 ∈ S ∧ p.2 + b ∈ T at hp
  refine ⟨hp.1, ?_⟩
  simpa only [add_sub_cancel_right, add_comm b] using hConv.add_smul_sub_mem hb hp.2 ht

private theorem extDeriv_covector_translate {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (φ : G → G →L[ℝ] ℝ) (a x : G) (hφ : ContDiffAt ℝ (↑(1 : ℕ∞)) φ (x + a)) :
    extDeriv (fun z => ofSubsingleton ℝ G ℝ (0 : Fin 1) (φ (z + a))) x =
      extDeriv (fun z => ofSubsingleton ℝ G ℝ (0 : Fin 1) (φ z)) (x + a) := by
  let L := (ofSubsingletonLIE (𝕜 := ℝ) (E := G) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  exact extDeriv_translate (L ∘ φ) a x ((L.contDiff.contDiffAt.comp (x + a) hφ).differentiableAt (by simp))

/-- Integrate the contraction from the horizontal slice at the chart center
to the point in the product chart. -/
def coordinateVerticalTwoFormPrimitive (b : F) (η : E × F → TwoForm (E := E) (F := F))
    (p : E × F) : (E × F) →L[ℝ] ℝ :=
  coordinateRelativeTwoFormPrimitive Q (fun z => η (z + (0, b))) (p - (0, b))

set_option backward.isDefEq.respectTransparency false in
theorem coordinateVerticalTwoFormPrimitive_contDiffOn {S : Set E} {T : Set F} {b : F} {r : ℕ∞}
    {η : E × F → TwoForm (E := E) (F := F)} (hS : IsOpen S) (hT : IsOpen T)
    (hConv : Convex ℝ T) (hb : b ∈ T) (hη : ContDiffOn ℝ r η (S ×ˢ T)) :
    ContDiffOn ℝ r (coordinateVerticalTwoFormPrimitive b η) (S ×ˢ T) := by
  let W := shiftedDomain S T b
  let e : E × F := (0, b)
  have hOpen : IsOpen W := (hS.prod hT).preimage (continuous_id.add continuous_const)
  have hη' : ContDiffOn ℝ r (fun z => η (z + e)) W :=
    hη.comp (contDiffOn_id.add contDiffOn_const) (fun _ hz => hz)
  have h := coordinateRelativeTwoFormPrimitive_contDiffOn Q hOpen hη' (shiftedDomain_stable hConv hb)
  have hMap : MapsTo (fun p => p - e) (S ×ˢ T) W := fun p hp => by
    change p - e + e ∈ S ×ˢ T
    rwa [sub_add_cancel]
  exact h.comp (contDiffOn_id.sub contDiffOn_const) hMap

set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exterior derivative is the closed two-form minus the pullback
of its restriction to the horizontal slice. -/
theorem extDeriv_coordinateVerticalTwoFormPrimitive_eqOn {S : Set E} {T : Set F} {b : F}
    {η : E × F → TwoForm (E := E) (F := F)} (hS : IsOpen S) (hT : IsOpen T)
    (hConv : Convex ℝ T) (hb : b ∈ T) (hη : ContDiffOn ℝ 1 η (S ×ˢ T))
    (hClosed : ∀ p ∈ S ×ˢ T, extDeriv η p = 0) :
    EqOn (extDeriv (fun p => ofSubsingleton ℝ (E × F) ℝ 0 (coordinateVerticalTwoFormPrimitive b η p)))
      (fun p => η p - (η (p.1, b)).compContinuousLinearMap Q) (S ×ˢ T) := by
  intro p hp
  let W := shiftedDomain S T b
  let e : E × F := (0, b)
  let α (z : E × F) := η (z + e)
  let β (z : E × F) := ofSubsingleton ℝ (E × F) ℝ (0 : Fin 1) (coordinateRelativeTwoFormPrimitive Q α z)
  have hOpen : IsOpen W := (hS.prod hT).preimage (continuous_id.add continuous_const)
  have hα : ContDiffOn ℝ 1 α W := hη.comp (contDiffOn_id.add contDiffOn_const) (fun _ hz => hz)
  have hαClosed (z : E × F) (hz : z ∈ W) : extDeriv α z = 0 :=
    (extDeriv_translate η e z ((hη.contDiffAt
      ((hS.prod hT).mem_nhds (show z + e ∈ S ×ˢ T from hz))).differentiableAt one_ne_zero)).trans (hClosed _ hz)
  have hStable := shiftedDomain_stable (S := S) hConv hb
  have hP : p - e ∈ W := by change p - e + e ∈ S ×ˢ T; rwa [sub_add_cancel]
  have hβ := (coordinateRelativeTwoFormPrimitive_contDiffOn Q hOpen hα hStable).contDiffAt (hOpen.mem_nhds hP)
  have hExact := extDeriv_coordinateRelativeTwoFormPrimitive_eqOn Q hOpen hα hStable hαClosed hP
  have hTranslation := extDeriv_covector_translate (coordinateRelativeTwoFormPrimitive Q α)
    (-e) p (by simpa only [← sub_eq_add_neg] using hβ)
  simp only [← sub_eq_add_neg] at hTranslation
  change extDeriv (fun z => β (z - e)) p = _
  change extDeriv β (p - e) = α (p - e) - (α (Q (p - e))).compContinuousLinearMap Q at hExact
  rw [hTranslation, hExact]
  have hSlice : Q (p - e) + e = (p.1, b) := by ext <;> simp [e]
  simp only [α, sub_add_cancel, hSlice]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation in product directions exhibits the ordinary vertical segment. -/
theorem coordinateVerticalTwoFormPrimitive_apply {S : Set E} {T : Set F} {b : F}
    {η : E × F → TwoForm (E := E) (F := F)} (hConv : Convex ℝ T) (hb : b ∈ T)
    (hη : ContDiffOn ℝ 0 η (S ×ˢ T)) {p : E × F} (hp : p ∈ S ×ˢ T) (v : E × F) :
    coordinateVerticalTwoFormPrimitive b η p v =
      ∫ t in (0 : ℝ)..1, η (p.1, b + t • (p.2 - b)) ![(0, p.2 - b), (v.1, t • v.2)] := by
  let W := shiftedDomain S T b
  let e : E × F := (0, b)
  let α (z : E × F) := η (z + e)
  have hα : ContDiffOn ℝ 0 α W := hη.comp (contDiffOn_id.add contDiffOn_const) (fun _ hz => hz)
  have hP : p - e ∈ W := by change p - e + e ∈ S ×ˢ T; rwa [sub_add_cancel]
  change coordinateRelativeTwoFormPrimitive Q α (p - e) v = _
  rw [coordinateRelativeTwoFormPrimitive_apply Q hα (shiftedDomain_stable hConv hb) hP]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [coordinateVerticalLinearHomotopy_apply]
  have hVel : (ContinuousLinearMap.id ℝ (E × F) - Q) (p - e) = (0, p.2 - b) := by
    ext <;> simp [e]
  rw [hVel]
  change η (((p - e).1, t • (p - e).2) + e) _ = _
  simp [e, add_comm b]

set_option maxHeartbeats 7500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The vertical primitive commutes with a change in the horizontal
coordinates, provided the two-form transforms by the horizontal differential. -/
theorem coordinateVerticalTwoFormPrimitive_changeHorizontal
    {S S' : Set E} {T : Set F} {b : F} {x x' : E} {y : F}
    {η η' : E × F → TwoForm (E := E) (F := F)}
    (hConv : Convex ℝ T) (hb : b ∈ T) (hx : x ∈ S) (hx' : x' ∈ S') (hy : y ∈ T)
    (hη : ContDiffOn ℝ 0 η (S ×ˢ T)) (hη' : ContDiffOn ℝ 0 η' (S' ×ˢ T))
    (A : E →L[ℝ] E)
    (h : ∀ w ∈ T, η (x, w) = (η' (x', w)).compContinuousLinearMap
      (A.prodMap (ContinuousLinearMap.id ℝ F))) :
    coordinateVerticalTwoFormPrimitive b η (x, y) =
      (coordinateVerticalTwoFormPrimitive b η' (x', y)).comp (A.prodMap (ContinuousLinearMap.id ℝ F)) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply, coordinateVerticalTwoFormPrimitive_apply hConv hb hη ⟨hx, hy⟩,
    coordinateVerticalTwoFormPrimitive_apply hConv hb hη' ⟨hx', hy⟩]
  refine intervalIntegral.integral_congr fun t ht => ?_
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  rw [h _ (hConv.add_smul_sub_mem hb hy ht'), compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> simp [ContinuousLinearMap.coe_prodMap']

end

end Uniruledness.AbelianCover
