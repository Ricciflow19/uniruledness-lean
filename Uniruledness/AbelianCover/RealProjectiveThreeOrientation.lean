import Uniruledness.AbelianCover.RealProjectiveThreeCharts

/-!
# Exact projective-fiber determinant formula in the even-pivot charts
-/

namespace Uniruledness.AbelianCover

open Set Function Topology
open scoped ContDiff

noncomputable section

private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 4 → ℝ
private abbrev C := ℝ × U

private def homogeneousSplit : C ≃L[ℝ] V :=
  (show C ≃ₗ[ℝ] V from
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun q => (q 0, Fin.tail q)
      left_inv := fun p => by
        apply Prod.ext
        · exact @Fin.cons_zero 3 (fun _ => ℝ) p.1 p.2
        · funext i
          change (@Fin.cons 3 (fun _ => ℝ) p.1 p.2) i.succ = p.2 i
          exact @Fin.cons_succ 3 (fun _ => ℝ) p.1 p.2 i
      right_inv := Fin.cons_self_tail
      map_add' := fun p q => by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · rfl
      map_smul' := fun a p => by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · rfl }).toContinuousLinearEquiv

private def homogeneousPermutation (σ : Equiv.Perm (Fin 4)) : V ≃L[ℝ] V :=
  (LinearEquiv.funCongrLeft ℝ ℝ σ.symm).toContinuousLinearEquiv

/-- The fixed affine chart comes from the homogeneous pivot split
after an even permutation of the four coordinates. -/
def realProjectivePivotSplit (i : Fin 4) : C ≃L[ℝ] V :=
  homogeneousSplit.trans (homogeneousPermutation (realProjectivePivotPermutation i))

theorem realProjectivePivotSplit_lift (i : Fin 4) (z : U) :
    realProjectivePivotSplit i (1, z) = realProjectiveThreeLift i z := by
  let σ := realProjectivePivotPermutation i
  funext k
  obtain ⟨j, rfl⟩ := σ.surjective k
  refine Fin.cases ?_ (fun l => ?_) j
  · change (@Fin.cons 3 (fun _ => ℝ) 1 z) (σ.symm (σ 0)) =
      realProjectiveChartVector i ((realProjectivePivotCoordinates i).symm z) (σ 0)
    rw [σ.symm_apply_apply, Fin.cons_zero, show σ 0 = i from realProjectivePivotPermutation_zero i,
      realProjectiveChartVector_pivot]
  · have hl : σ l.succ ≠ i := fun h =>
      Fin.succ_ne_zero l (σ.injective (h.trans (realProjectivePivotPermutation_zero i).symm))
    change (@Fin.cons 3 (fun _ => ℝ) 1 z) (σ.symm (σ l.succ)) =
      realProjectiveChartVector i ((realProjectivePivotCoordinates i).symm z) (σ l.succ)
    rw [σ.symm_apply_apply, Fin.cons_succ, realProjectiveChartVector, dite_eq_right hl]
    have he : realProjectivePivotOtherEquiv i l = ⟨σ l.succ, hl⟩ := Subtype.ext rfl
    change z l = z ((realProjectivePivotOtherEquiv i).symm ⟨σ l.succ, hl⟩)
    rw [← he, Equiv.symm_apply_apply]

@[simp] theorem realProjectivePivotSplit_symm_first (i : Fin 4) (v : V) :
    ((realProjectivePivotSplit i).symm v).1 = v i := by
  change v (realProjectivePivotPermutation i 0) = v i
  rw [realProjectivePivotPermutation_zero]

theorem realProjectivePivotSplit_symm_second (i : Fin 4) (v : V) (k : Fin 3) :
    ((realProjectivePivotSplit i).symm v).2 k = v (realProjectivePivotPermutation i k.succ) := rfl

/-- The determinant of a coordinate permutation is its permutation sign. -/
theorem realHomogeneousPermutation_det (σ : Equiv.Perm (Fin 4)) :
    (homogeneousPermutation σ).toLinearMap.det = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
  classical
  let Q := homogeneousPermutation σ
  let A := LinearMap.toMatrix' Q.toLinearMap
  have hA (i j : Fin 4) : A i j = if σ.symm i = j then 1 else 0 := by
    rw [show A = LinearMap.toMatrix' Q.toLinearMap from rfl, LinearMap.toMatrix'_apply]
    change (Pi.single j (1 : ℝ) : V) (σ.symm i) = _
    simp [Pi.single_apply, eq_comm]
  rw [← LinearMap.det_toMatrix' Q.toLinearMap, Matrix.det_apply']
  change (∑ τ : Equiv.Perm (Fin 4), (Equiv.Perm.sign τ : ℤ) * ∏ i, A (τ i) i) =
    ((Equiv.Perm.sign σ : ℤˣ) : ℤ)
  rw [Finset.sum_eq_single σ]
  · have hProd : (∏ i : Fin 4, A (σ i) i) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      rw [hA, σ.symm_apply_apply, if_pos rfl]
    rw [hProd, mul_one]
  · intro τ _ hne
    have hNE : ∃ i, τ i ≠ σ i := by
      by_contra h
      apply hne
      apply Equiv.ext
      intro i
      by_contra hi
      exact h ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hNE
    have hZero : A (τ i) i = 0 := by
      rw [hA, if_neg]
      exact fun h => hi ((σ.apply_symm_apply (τ i)).symm.trans (congrArg σ h))
    rw [Finset.prod_eq_zero (f := fun k : Fin 4 => A (τ k) k) (Finset.mem_univ i) hZero, mul_zero]
  · simp

private theorem homogeneousPermutation_pivot_det (i : Fin 4) :
    (homogeneousPermutation (realProjectivePivotPermutation i)).toLinearMap.det = 1 := by
  rw [realHomogeneousPermutation_det, realProjectivePivotPermutation_sign]
  norm_num

private theorem homogeneousPermutation_pivot_symm_det (i : Fin 4) :
    (homogeneousPermutation (realProjectivePivotPermutation i)).symm.toLinearMap.det = 1 := by
  let Q := homogeneousPermutation (realProjectivePivotPermutation i)
  have h : Q.symm.toLinearMap.comp Q.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact Q.symm_apply_apply v
  have he := congrArg LinearMap.det h
  rw [LinearMap.det_comp, homogeneousPermutation_pivot_det, mul_one, LinearMap.det_id] at he
  exact he

/-- The normalized coordinate change is obtained by writing the
homogeneous linear map in its two oriented pivot splits. -/
def realProjectiveThreeSplitLinearMap (i j : Fin 4) (L : V →L[ℝ] V) : C →L[ℝ] C :=
  (realProjectivePivotSplit j).symm.toContinuousLinearMap.comp
    (L.comp (realProjectivePivotSplit i).toContinuousLinearMap)

theorem realProjectiveThreeSplitLinearMap_det (i j : Fin 4) (L : V →L[ℝ] V) :
    (realProjectiveThreeSplitLinearMap i j L).toLinearMap.det = L.toLinearMap.det := by
  let A := homogeneousSplit
  let Qi := homogeneousPermutation (realProjectivePivotPermutation i)
  let Qj := homogeneousPermutation (realProjectivePivotPermutation j)
  let T := (Qj.symm.toLinearMap.comp L.toLinearMap).comp Qi.toLinearMap
  have h : (realProjectiveThreeSplitLinearMap i j L).toLinearMap =
      A.symm.toLinearMap.comp (T.comp A.toLinearMap) := by
    apply LinearMap.ext
    intro v
    rfl
  rw [h]
  have hDet := LinearMap.det_conj T A.symm.toLinearEquiv
  change (A.symm.toLinearMap.comp (T.comp A.toLinearMap)).det = T.det at hDet
  rw [hDet]
  change ((Qj.symm.toLinearMap.comp L.toLinearMap).comp Qi.toLinearMap).det = _
  rw [LinearMap.det_comp, LinearMap.det_comp, homogeneousPermutation_pivot_symm_det,
    homogeneousPermutation_pivot_det, one_mul, mul_one]

theorem realProjectiveThreeActionCoordinates_normalized (i j : Fin 4) (L : V →L[ℝ] V) :
    realProjectiveThreeActionCoordinates i j L = normalizedRealProjectiveMap (realProjectiveThreeSplitLinearMap i j L) := by
  funext z k
  have hLift := realProjectivePivotSplit_lift i z
  change L (realProjectiveThreeLift i z) (realProjectivePivotPermutation j k.succ) /
      L (realProjectiveThreeLift i z) j =
    (realProjectiveThreeSplitLinearMap i j L (1, z)).1⁻¹ *
      (realProjectiveThreeSplitLinearMap i j L (1, z)).2 k
  change L (realProjectiveThreeLift i z) (realProjectivePivotPermutation j k.succ) /
      L (realProjectiveThreeLift i z) j =
    ((realProjectivePivotSplit j).symm (L (realProjectivePivotSplit i (1, z)))).1⁻¹ *
      ((realProjectivePivotSplit j).symm (L (realProjectivePivotSplit i (1, z)))).2 k
  rw [hLift, realProjectivePivotSplit_symm_first, realProjectivePivotSplit_symm_second]
  ring

/-- The actual affine projective chart change has homogeneous determinant
equal to the fourth power of its pivot times its ordinary Jacobian. -/
theorem realProjectiveThreeActionCoordinates_jacobian (i j : Fin 4) (L : V →L[ℝ] V) (z : U)
    (hj : L (realProjectiveThreeLift i z) j ≠ 0) :
    L.toLinearMap.det = (L (realProjectiveThreeLift i z) j) ^ 4 *
      (fderiv ℝ (realProjectiveThreeActionCoordinates i j L) z).toLinearMap.det := by
  rw [realProjectiveThreeActionCoordinates_normalized, ← realProjectiveThreeSplitLinearMap_det i j L]
  have hPivot : (realProjectiveThreeSplitLinearMap i j L (1, z)).1 =
      L (realProjectiveThreeLift i z) j := by
    change ((realProjectivePivotSplit j).symm (L (realProjectivePivotSplit i (1, z)))).1 = _
    rw [realProjectivePivotSplit_lift, realProjectivePivotSplit_symm_first]
  have hDim : Module.finrank ℝ U = 3 := by simp [U]
  rw [normalizedRealProjectiveMap_jacobian _ _ (hPivot.symm ▸ hj), hDim, hPivot]

end

end Uniruledness.AbelianCover
