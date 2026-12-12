import Uniruledness.AbelianCover.KahlerCoordinateScalarWedge

/-!
# The Kähler top wedge in an oriented unitary frame
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap
open scoped BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev Form (n : ℕ) := E [⋀^Fin n]→L[ℝ] ℝ
private abbrev Covector := E →L[ℝ] ℝ

private theorem coordinateWedgeOne_apply_head {n : ℕ} (θ : Covector (E := E)) (β : Form (E := E) n)
    (v : Fin (n + 1) → E) (hHead : θ (v 0) = 1) (hTail : ∀ j : Fin n, θ (v j.succ) = 0) :
    coordinateWedgeOne θ β v = β (Fin.tail v) := by
  rw [coordinateWedgeOne, alternatizeUncurryFin_apply, Fin.sum_univ_succ]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, Fin.val_zero,
    pow_zero, hHead, hTail, one_smul, zero_smul, smul_zero, Fin.removeNth_zero,
    Finset.sum_const_zero, add_zero]

/-- The real frame ordered as a list of oriented complex planes. -/
def planeOrderedFrame : {n : ℕ} → (Fin n → Fin 2 → E) → Fin (2 * n) → E
  | 0, _ => Fin.elim0
  | n + 1, w => Matrix.vecCons (w 0 0)
      (Matrix.vecCons (w 0 1) (planeOrderedFrame (fun i : Fin n => w i.succ)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem planeOrderedFrame_exists_index {n : ℕ} (w : Fin n → Fin 2 → E)
    (j : Fin (2 * n)) : ∃ i a, planeOrderedFrame w j = w i a := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ⟨0, 0, rfl⟩ (fun k => Fin.cases ⟨0, 1, rfl⟩ (fun l => ?_) k) j
    obtain ⟨i, a, ha⟩ := ih (fun i : Fin n => w i.succ) l
    exact ⟨i.succ, a, ha⟩

private theorem coordinateExteriorAction_list_pairs_apply {n : ℕ}
    (e : Fin n → Fin 2 → Covector (E := E)) (w : Fin n → Fin 2 → E)
    (hDual : ∀ i j a d, e i a (w j d) = if (i, a) = (j, d) then 1 else 0)
    (β : coordinateFormFamily E) (hβ : β 0 = constOfIsEmpty ℝ E (Fin 0) 1) :
    coordinateExteriorAction (List.ofFn fun i => exteriorCovectorPair (e i 0) (e i 1)).prod β
      (2 * n) (planeOrderedFrame w) = 1 := by
  induction n with
  | zero => simp [hβ]
  | succ n ih =>
    let e' (i : Fin n) := e i.succ
    let w' (i : Fin n) := w i.succ
    let P := (List.ofFn fun i => exteriorCovectorPair (e' i 0) (e' i 1)).prod
    let γ := coordinateExteriorAction P β
    rw [List.ofFn_succ, List.prod_cons, map_mul]
    change coordinateExteriorAction (exteriorCovectorPair (e 0 0) (e 0 1)) γ (2 * n + 2)
      (Matrix.vecCons (w 0 0) (Matrix.vecCons (w 0 1) (planeOrderedFrame w'))) = _
    rw [coordinateExteriorAction_pair, coordinateWedgeTwo_decomposable]
    have hz (a : Fin 2) (j : Fin (2 * n)) : e 0 a (planeOrderedFrame w' j) = 0 := by
      obtain ⟨i, d, hd⟩ := planeOrderedFrame_exists_index w' j
      rw [hd, show w' i d = w i.succ d from rfl, hDual]
      simp [Ne.symm (Fin.succ_ne_zero i)]
    rw [coordinateWedgeOne_apply_head _ _ _ (by simpa using hDual 0 0 0 0) (fun j => ?_)]
    · change coordinateWedgeOne (e 0 1) (γ (2 * n))
        (Matrix.vecCons (w 0 1) (planeOrderedFrame w')) = _
      rw [coordinateWedgeOne_apply_head _ _ _ (by simpa using hDual 0 0 1 1) (hz 1)]
      apply ih e' w' _
      intro i j a d
      simp [e', w', hDual, Prod.ext_iff]
    · refine Fin.cases ?_ (hz 0) j
      simpa using hDual 0 0 0 1

/-- The top wedge of the sum of the coordinate area forms evaluates
to the dimension factorial on the oriented frame dual to the chosen covectors. -/
theorem coordinateTwoFormPower_apply_planeOrderedFrame {n : ℕ}
    (e : Fin n → Fin 2 → Covector (E := E)) (w : Fin n → Fin 2 → E)
    (hDual : ∀ i j a d, e i a (w j d) = if (i, a) = (j, d) then 1 else 0) :
    coordinateTwoFormPower (∑ i, coordinateCovectorPair (e i 0) (e i 1)) n (planeOrderedFrame w) =
      (n.factorial : ℝ) := by
  let A := ∑ i, exteriorCovectorPair (e i 0) (e i 1)
  let ωForm := ∑ i, coordinateCovectorPair (e i 0) (e i 1)
  let β : coordinateFormFamily E := fun k => match k with
    | 0 => constOfIsEmpty ℝ E (Fin 0) 1
    | _ + 1 => 0
  have hA (γ : coordinateFormFamily E) (k : ℕ) :
      coordinateExteriorAction A γ (k + 2) = coordinateWedgeTwo ωForm (γ k) := by
    simpa only [A, ωForm, coordinateCovectorPair, one_smul] using coordinateExteriorAction_sum_pairs
      Finset.univ (fun i => e i 0) (fun i => e i 1) (fun _ => (1 : ℝ)) γ k
  rw [show (∑ i, coordinateCovectorPair (e i 0) (e i 1)) = ωForm from rfl,
    ← coordinateExteriorAction_pow_apply A ωForm hA β rfl n]
  dsimp only [A]
  rw [exteriorDiagonalWedge_pow_eq_list_pairs, map_nsmul]
  change n.factorial • coordinateExteriorAction
    (List.ofFn fun i => exteriorCovectorPair (e i 0) (e i 1)).prod β (2 * n) (planeOrderedFrame w) = _
  rw [coordinateExteriorAction_list_pairs_apply e w hDual β rfl]
  simp [nsmul_eq_mul]

/-- The top wedge of the area form in a basis of orthonormal complex
planes evaluates to the dimension factorial on the ordered frame. -/
theorem coordinateTwoFormPower_apply_of_plane_basis [FiniteDimensional ℝ E] {n : ℕ}
    (b : Module.Basis (Fin n × Fin 2) ℝ E) (η : Form (E := E) 2)
    (hDiag : ∀ i, η ![b (i, 0), b (i, 1)] = 1)
    (hCross : ∀ i j : Fin n × Fin 2, i.1 ≠ j.1 → η ![b i, b j] = 0) :
    coordinateTwoFormPower η n (planeOrderedFrame (fun i a => b (i, a))) = (n.factorial : ℝ) := by
  let e (i : Fin n) (a : Fin 2) := basisContinuousCovector b (i, a)
  let s : Finset ((Fin n × Fin 2) × (Fin n × Fin 2)) := Finset.univ.filter (fun p => p.1.1 ≠ p.2.1)
  have hZero : (∑ p ∈ s, (η ![b p.1, b p.2] / 2) •
      coordinateCovectorPair (e p.1.1 p.1.2) (e p.2.1 p.2.2)) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    rw [hCross p.1 p.2 (Finset.mem_filter.mp hp).2, zero_div, zero_smul]
  have hη := coordinateTwoForm_eq_plane_and_cross_sum b η
  change η = (∑ i, η ![b (i, 0), b (i, 1)] • coordinateCovectorPair (e i 0) (e i 1)) +
    ∑ p ∈ s, (η ![b p.1, b p.2] / 2) • coordinateCovectorPair (e p.1.1 p.1.2) (e p.2.1 p.2.2) at hη
  rw [hZero, add_zero] at hη
  simp only [hDiag, one_smul] at hη
  rw [hη]
  apply coordinateTwoFormPower_apply_planeOrderedFrame
  intro i j a d
  simp [e, basisContinuousCovector, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, eq_comm (a := (i, a))]

/-- In such a basis the top wedge of the Kähler form is nonzero. -/
theorem coordinateTwoFormPower_ne_zero_of_plane_basis [FiniteDimensional ℝ E] {n : ℕ}
    (b : Module.Basis (Fin n × Fin 2) ℝ E) (η : Form (E := E) 2)
    (hDiag : ∀ i, η ![b (i, 0), b (i, 1)] = 1)
    (hCross : ∀ i j : Fin n × Fin 2, i.1 ≠ j.1 → η ![b i, b j] = 0) :
    coordinateTwoFormPower η n ≠ 0 := by
  intro h
  have hVal := coordinateTwoFormPower_apply_of_plane_basis b η hDiag hCross
  rw [h, ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at hVal
  exact (show (n.factorial : ℝ) ≠ 0 by positivity) hVal.symm

/-- A nonzero top wedge determines the scalar coefficient of the scalar wedge identity. -/
theorem kahlerScalarWedge_coefficient_unique {n : ℕ} (η : Form (E := E) 2)
    (hη : coordinateTwoFormPower η n ≠ 0) {s t : ℝ}
    (h : (s / 2) • coordinateTwoFormPower η n = (t / 2) • coordinateTwoFormPower η n) : s = t := by
  have hST : s / 2 = t / 2 := smul_left_injective ℝ hη h
  linarith

end

end Uniruledness.AbelianCover
