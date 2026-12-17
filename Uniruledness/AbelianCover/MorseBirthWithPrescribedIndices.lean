import Uniruledness.AbelianCover.MorseBirthAtRegularPoint
import Uniruledness.AbelianCover.MorseBirthDeathModel
import Uniruledness.AbelianCover.MorseIndexInDiagonalChart

/-! A compact cubic birth at a regular point can add a
pair of any consecutive indices allowed by the dimension. -/

namespace Uniruledness.AbelianCover

open Filter Function Matrix Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] [T2Space M]

private abbrev J (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev R := J ℝ
private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev S (k m : ℕ) := Fin k ⊕ Fin m
private abbrev P (k m : ℕ) := ℝ × (E k × E m)

private def cubicCoordinates (k m : ℕ) : (Option (S k m) → ℝ) ≃L[ℝ] P k m :=
  let C := (LinearEquiv.piOptionEquivProd ℝ (M := fun _ : Option (S k m) => ℝ)).toContinuousLinearEquiv
  let D := ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin k) (Fin m) (fun _ => ℝ)
  let P₀ := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm
  let P₁ := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm
  C.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (D.trans (P₀.prodCongr P₁)))

private def signs (k m : ℕ) (i : S k m) : ℝ := i.elim (fun _ => -1) (fun _ => 1)

private theorem signs_ne_zero (k m : ℕ) (i : S k m) : signs k m i ≠ 0 := by
  cases i <;> norm_num [signs]

private theorem cubicCoordinates_single (k m : ℕ) (t : ℝ) :
    cubicCoordinates k m (Pi.single none t) = (t, 0) := by
  apply Prod.ext
  · change (Pi.single none t : Option (S k m) → ℝ) none = t
    simp
  · apply Prod.ext
    · ext i
      change Pi.single (none : Option (S k m)) t (some (Sum.inl i)) = 0
      simp
    · ext i
      change Pi.single (none : Option (S k m)) t (some (Sum.inr i)) = 0
      simp

private theorem cubicCoordinates_model (k m : ℕ) (τ : ℝ) (z : Option (S k m) → ℝ) :
    let w := cubicCoordinates k m z
    w.1^3 / 3 - τ * w.1 + quadraticMorseFunction w.2 = birthDeathHeight (signs k m) τ z := by
  dsimp only
  rw [quadraticMorseFunction, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    birthDeathHeight, Fintype.sum_sum_type]
  change z none ^ 3 / 3 - τ * z none + ((∑ j : Fin m, z (some (Sum.inr j))^2) -
    ∑ j : Fin k, z (some (Sum.inl j))^2) = _
  simp only [signs, Sum.elim_inl, Sum.elim_inr, one_mul, neg_one_mul, Finset.sum_neg_distrib]
  ring

private theorem cubicModel_smooth (k m : ℕ) (c τ : ℝ) :
    ContDiff ℝ ∞ (fun w => c + birthDeathHeight (signs k m) τ w) := by
  let U (i : Option (S k m)) : (Option (S k m) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hU (i : Option (S k m)) : ContDiff ℝ ∞ (U i) := (U i).contDiff
  have hA : ContDiff ℝ ∞ (fun w => (1 / 3 : ℝ) * (U none w)^3 - τ * U none w) :=
    (contDiff_const.mul ((hU none).pow 3)).sub (contDiff_const.mul (hU none))
  have hB : ContDiff ℝ ∞ (fun w => ∑ i, signs k m i * (U (some i) w)^2) :=
    ContDiff.sum (s := Finset.univ) fun i _ => contDiff_const.mul ((hU (some i)).pow 2)
  exact contDiff_const.add (hA.add hB)

private theorem negativeSigns_card (k m : ℕ) :
    Fintype.card {j : S k m // signs k m j < 0} = k := by
  let E' : Fin k ≃ {j : S k m // signs k m j < 0} := Equiv.ofBijective
    (fun j => ⟨Sum.inl j, by norm_num [signs]⟩)
    ⟨fun _ _ h => Sum.inl.inj (congrArg Subtype.val h), by
      rintro ⟨j | j, h⟩
      · exact ⟨j, rfl⟩
      · norm_num [signs] at h⟩
  exact (Fintype.card_congr E').symm.trans (Fintype.card_fin k)

set_option maxHeartbeats 8600000 in
/-- In a product chart with the signed transverse square
model, the two cubic critical points are nondegenerate
and have indices `k` and `k + 1`. -/
theorem morse_indices_of_cubic_pair_germs
    {k m : ℕ} (f : M → ℝ) (T : OpenPartialHomeomorph (P k m) M)
    (hT : ContMDiffOn (J (P k m)) (J (I → ℝ)) ∞ T T.source)
    (hTi : ContMDiffOn (J (I → ℝ)) (J (P k m)) ∞ T.symm T.target)
    {c τ : ℝ} (hτ : 0 < τ)
    (hPos : (Real.sqrt τ, (0 : E k × E m)) ∈ T.source)
    (hNeg : (-Real.sqrt τ, (0 : E k × E m)) ∈ T.source)
    (hGerm : ∀ t ∈ ({Real.sqrt τ, -Real.sqrt τ} : Set ℝ), f ∘ T =ᶠ[𝓝 (t, (0 : E k × E m))]
      fun z => c + z.1^3 / 3 - τ * z.1 + quadraticMorseFunction z.2) :
    let p := T (Real.sqrt τ, 0)
    let q := T (-Real.sqrt τ, 0)
    IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f p) 0).det ∧
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f q) 0).det ∧
      morseCriticalIndex (I := I) f p = k ∧ morseCriticalIndex (I := I) f q = k + 1 := by
  let D := cubicCoordinates k m
  let D' := D.toHomeomorph.toOpenPartialHomeomorph
  let T' := D'.trans T
  have hT' : ContMDiffOn (J (Option (S k m) → ℝ)) (J (I → ℝ)) ∞ T' T'.source :=
    hT.comp D.contDiff.contMDiff.contMDiffOn inter_subset_right
  have hT'i : ContMDiffOn (J (I → ℝ)) (J (Option (S k m) → ℝ)) ∞ T'.symm T'.target :=
    D.symm.contDiff.contMDiff.comp_contMDiffOn (hTi.mono inter_subset_left)
  have hPair (t : ℝ) (ht : t ∈ ({Real.sqrt τ, -Real.sqrt τ} : Set ℝ))
      (htT : (t, (0 : E k × E m)) ∈ T.source) (hSq : t^2 = τ) (htNZ : t ≠ 0) :
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f (T (t, 0))) 0).det ∧
        morseCriticalIndex (I := I) f (T (t, 0)) =
          {i | morseHessianMatrix (birthDeathHeight (signs k m) τ) (Pi.single none t) i i < 0}.ncard := by
    let x : Option (S k m) → ℝ := Pi.single none t
    have hD : D x = (t, 0) := cubicCoordinates_single k m t
    have hx : x ∈ T'.source := ⟨mem_univ _, by change D x ∈ T.source; rwa [hD]⟩
    let f₀ (z : Option (S k m) → ℝ) := c + birthDeathHeight (signs k m) τ z
    have hG : f ∘ T' =ᶠ[𝓝 x] f₀ := by
      have hCont : Tendsto D (𝓝 x) (𝓝 (t, (0 : E k × E m))) := hD ▸ D.continuous.continuousAt
      filter_upwards [hCont.eventually (hGerm t ht)] with v hv
      change f (T (D v)) = f₀ v
      change f (T (D v)) = c + (D v).1^3 / 3 - τ * (D v).1 + quadraticMorseFunction (D v).2 at hv
      have he := cubicCoordinates_model k m τ v
      change (D v).1^3 / 3 - τ * (D v).1 + quadraticMorseFunction (D v).2 =
        birthDeathHeight (signs k m) τ v at he
      dsimp [f₀]
      linarith
    have hZero : fderiv ℝ f₀ x = 0 := by
      change fderiv ℝ (fun z => c + birthDeathHeight (signs k m) τ z) x = 0
      rw [fderiv_const_add]
      apply (fderiv_birthDeathHeight_eq_zero_iff (signs k m) (signs_ne_zero k m) τ x).mpr
      exact ⟨by simpa [x] using hSq, fun i => by simp [x]⟩
    let d (i : Option (S k m)) := i.elim (2 * t) (fun j => 2 * signs k m j)
    have hM₀ : morseHessianMatrix (birthDeathHeight (signs k m) τ) x = diagonal d := by
      rw [morseHessianMatrix_birthDeathHeight]
      simp [d, x]
    have hM : morseHessianMatrix f₀ x = diagonal d := by
      have he : fderiv ℝ f₀ = fderiv ℝ (birthDeathHeight (signs k m) τ) := funext fun y =>
        fderiv_const_add c
      unfold morseHessianMatrix
      rw [he]
      exact hM₀
    have hD₀ (i : Option (S k m)) : d i ≠ 0 := by
      cases i with
      | none => exact mul_ne_zero two_ne_zero htNZ
      | some i => exact mul_ne_zero two_ne_zero (signs_ne_zero k m i)
    have hIndex := morseIndex_eq_of_diagonal_chart_germ f T' hT' hT'i hx f₀
      ((cubicModel_smooth k m c τ).contDiffAt.of_le (by simp)) hZero hG d hM hD₀
    have hTX : T' x = T (t, 0) := congrArg T hD
    rw [hTX] at hIndex
    refine ⟨hIndex.1, hIndex.2.trans (congrArg Set.ncard ?_)⟩
    ext i
    change d i < 0 ↔ morseHessianMatrix (birthDeathHeight (signs k m) τ) x i i < 0
    rw [hM₀, diagonal_apply_eq]
  have hS := Real.sqrt_pos.mpr hτ
  have hSq := Real.sq_sqrt hτ.le
  have hP₀ := hPair (Real.sqrt τ) (Or.inl rfl) hPos hSq hS.ne'
  have hN₀ := hPair (-Real.sqrt τ) (Or.inr rfl) hNeg (by simpa using hSq) (neg_ne_zero.mpr hS.ne')
  have hPCard : {i | morseHessianMatrix (birthDeathHeight (signs k m) τ)
      (Pi.single none (Real.sqrt τ)) i i < 0}.ncard = k := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact (birthDeathHeight_negative_directions_of_pos_axis (signs k m) τ _
      (by simpa using hS)).trans (negativeSigns_card k m)
  have hNCard : {i | morseHessianMatrix (birthDeathHeight (signs k m) τ)
      (Pi.single none (-Real.sqrt τ)) i i < 0}.ncard = k + 1 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact (birthDeathHeight_negative_directions_of_neg_axis (signs k m) τ
      (Pi.single none (-Real.sqrt τ)) (by simpa only [Pi.single_eq_same] using neg_neg_of_pos hS)).trans
      (congrArg (· + 1) (negativeSigns_card k m))
  exact ⟨hP₀.1, hN₀.1, hP₀.2.trans hPCard, hN₀.2.trans hNCard⟩

set_option maxHeartbeats 6000000 in
/-- Add exactly one nondegenerate critical pair with
adjacent indices in any open neighborhood of a regular
point. The perturbation preserves every closed band
whose boundary heights lie outside its chosen window. -/
theorem exists_morse_birth_of_prescribed_index_at_regular_point
    (f : M → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    {p : M} (hp : mfderiv (J (I → ℝ)) R f p ≠ 0)
    {O : Set M} (hO : IsOpen O) (hpO : p ∈ O) {a b : ℝ} (hpHeight : f p ∈ Ioo a b)
    {k m : ℕ} (hd : Fintype.card I = (k + m) + 1) :
    ∃ (g : M → ℝ) (K : Set M) (x y : M),
      ContMDiff (J (I → ℝ)) R ∞ g ∧ (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧
      IsCompact K ∧ K ⊆ O ∧ EqOn g f Kᶜ ∧ MapsTo f K (Ioo a b) ∧ MapsTo g K (Ioo a b) ∧
      a < g x ∧ g x < g y ∧ g y < b ∧
      {z | mfderiv (J (I → ℝ)) R g z = 0} = {z | mfderiv (J (I → ℝ)) R f z = 0} ∪ {x, y} ∧
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g x) 0).det ∧
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g y) 0).det ∧
      morseCriticalIndex (I := I) g x = k ∧ morseCriticalIndex (I := I) g y = k + 1 := by
  have hRank : finrank ℝ (E k) + finrank ℝ (E m) = k + m := by
    simp [E, finrank_euclideanSpace]
  obtain ⟨g, K, x, y, T, τ, hτ, hg, hCg, hK, hKO, hEq, hFK, hGK, hT, hTi, hX, hY, rfl, rfl, hxK, hyK, hOrder,
    hCrit, hGerm⟩ := exists_cubic_birth_at_regular_point f hf hCompact hp hO hpO hpHeight hd hRank
  have hIdx := morse_indices_of_cubic_pair_germs g T hT hTi hτ hX hY hGerm
  exact ⟨g, K, _, _, hg, hCg, hK, hKO, hEq, hFK, hGK, (hGK hxK).1,
    hOrder, (hGK hyK).2, hCrit, hIdx⟩

end

end Uniruledness.AbelianCover
