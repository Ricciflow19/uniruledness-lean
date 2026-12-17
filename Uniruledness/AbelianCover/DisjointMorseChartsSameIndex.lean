import Uniruledness.AbelianCover.SmoothMorseNormalForm
import Uniruledness.AbelianCover.FramedTubeShrink
import Uniruledness.AbelianCover.ProperMorseCriticalValuesOrderedByIndex

/-! A finite family of equal-index Morse critical points admits
disjoint diagonal charts with the same two Euclidean model spaces. -/

namespace Uniruledness.AbelianCover

open Function Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {ι I M : Type} [Finite ι] [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [NormalSpace M]

private abbrev Euc (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev J (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)

set_option maxHeartbeats 8800000 in
/-- Around distinct critical points of the same index, choose disjoint
Morse charts whose quadratic forms use identical Euclidean models. -/
theorem exists_disjoint_diagonal_morse_charts_with_fixed_models
    (E₀ V₀ : Type) [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    (f : M → ℝ) (hf : ContMDiff (J (I → ℝ)) (J ℝ) ∞ f)
    (p : ι → M) (hp : Injective p) (hDim : Fintype.card I = finrank ℝ E₀ + finrank ℝ V₀)
    (hCrit : ∀ i, mfderiv (J (I → ℝ)) (J ℝ) f (p i) = 0)
    (hMorse : ∀ i, IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f (p i)) 0).det)
    (hIndex : ∀ i, morseCriticalIndex (I := I) f (p i) = finrank ℝ E₀) :
    ∃ e : ι → OpenPartialHomeomorph M (E₀ × V₀),
      Pairwise (fun i j => Disjoint (e i).source (e j).source) ∧
      ∀ i, p i ∈ (e i).source ∧ e i (p i) = 0 ∧
        ContMDiffOn (J (I → ℝ)) (J (E₀ × V₀)) ∞ (e i) (e i).source ∧
        ContMDiffOn (J (E₀ × V₀)) (J (I → ℝ)) ∞ (e i).symm (e i).target ∧
        ∀ x ∈ (e i).source, f x = f (p i) + quadraticMorseFunction (e i x) := by
  have hSep : Pairwise fun i j => Disjoint ({p i} : Set M) {p j} :=
    fun i j hij => disjoint_singleton.mpr (hp.ne hij)
  obtain ⟨U, hU, hUDisj⟩ := exists_disjoint_open_neighborhoods_of_finite_closed_family
    (fun i => ({p i} : Set M)) (fun _ => isClosed_singleton) hSep
  have localChart (i : ι) :
      ∃ e : OpenPartialHomeomorph M (E₀ × V₀),
        e.source ⊆ U i ∧ p i ∈ e.source ∧ e (p i) = 0 ∧
        ContMDiffOn (J (I → ℝ)) (J (E₀ × V₀)) ∞ e e.source ∧
        ContMDiffOn (J (E₀ × V₀)) (J (I → ℝ)) ∞ e.symm e.target ∧
        ∀ x ∈ e.source, f x = f (p i) + quadraticMorseFunction (e x) := by
    let H := morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f (p i)) 0
    obtain ⟨hH, e, hP, hZero, hE, hEi, hQ⟩ :=
      exists_manifoldSmoothMorseNormalForm_with_signature f (p i) hf (hCrit i) (hMorse i)
    let E := EuclideanSpace ℝ {j : I // morseNegativeEigenvalue H hH j}
    let V := EuclideanSpace ℝ {j : I // ¬ morseNegativeEigenvalue H hH j}
    have hRankE : finrank ℝ E = finrank ℝ E₀ := (morseCriticalIndex_eq_finrank f (p i) hH).symm.trans (hIndex i)
    have hRankV : finrank ℝ V = finrank ℝ V₀ := by
      have hBoth : finrank ℝ E + finrank ℝ V = Fintype.card I := by
        change finrank ℝ (EuclideanSpace ℝ {j : I // morseNegativeEigenvalue H hH j}) +
          finrank ℝ (EuclideanSpace ℝ {j : I // ¬ morseNegativeEigenvalue H hH j}) = Fintype.card I
        rw [finrank_euclideanSpace, finrank_euclideanSpace, Fintype.card_subtype_compl]
        exact Nat.add_sub_of_le (Fintype.card_subtype_le (morseNegativeEigenvalue H hH))
      omega
    let A₀ : E ≃ₗᵢ[ℝ] Euc (finrank ℝ E₀) := by rw [← hRankE]; exact (stdOrthonormalBasis ℝ E).repr
    let B₀ : V ≃ₗᵢ[ℝ] Euc (finrank ℝ V₀) := by rw [← hRankV]; exact (stdOrthonormalBasis ℝ V).repr
    let A := A₀.trans (stdOrthonormalBasis ℝ E₀).repr.symm
    let B := B₀.trans (stdOrthonormalBasis ℝ V₀).repr.symm
    let D := A.toContinuousLinearEquiv.prodCongr B.toContinuousLinearEquiv
    let T := (e.trans D.toHomeomorph.toOpenPartialHomeomorph).restrOpen (U i) (hU i).1
    have hpU := (hU i).2 (mem_singleton (p i))
    have hTSource : T.source = e.source ∩ U i := by simp [T]
    have hTC (x : M) : T x = D (e x) := rfl
    have hForward : ContMDiffOn (J (I → ℝ)) (J (E₀ × V₀)) ∞ T T.source := by
      rw [hTSource]
      exact D.contDiff.contMDiff.comp_contMDiffOn (hE.mono inter_subset_left)
    have hBackward : ContMDiffOn (J (E₀ × V₀)) (J (I → ℝ)) ∞ T.symm T.target := by
      change ContMDiffOn (J (E₀ × V₀)) (J (I → ℝ)) ∞ (e.symm ∘ D.symm) T.target
      exact hEi.comp D.symm.contDiff.contMDiff.contMDiffOn (fun x hx => hx.1.2)
    refine ⟨T, hTSource.symm ▸ inter_subset_right, hTSource.symm ▸ ⟨hP, hpU⟩,
      by rw [hTC, hZero, map_zero], hForward, hBackward, ?_⟩
    intro x hx
    have hxE : x ∈ e.source := (show x ∈ e.source ∩ U i from hTSource ▸ hx).1
    rw [hQ x hxE, hTC]
    change f (p i) + (‖(e x).2‖ ^ 2 - ‖(e x).1‖ ^ 2) =
      f (p i) + (‖B (e x).2‖ ^ 2 - ‖A (e x).1‖ ^ 2)
    rw [B.norm_map, A.norm_map]
  choose e hSub hP hZero hE hEi hQ using localChart
  exact ⟨e, fun i j hij => (hUDisj hij).mono (hSub i) (hSub j),
    fun i => ⟨hP i, hZero i, hE i, hEi i, hQ i⟩⟩

/-- In particular, the coordinate models can be the standard
Euclidean spaces of the two Morse signatures. -/
theorem exists_disjoint_diagonal_morse_charts_same_index
    (f : M → ℝ) (hf : ContMDiff (J (I → ℝ)) (J ℝ) ∞ f)
    (p : ι → M) (hp : Injective p) {k l : ℕ} (hDim : Fintype.card I = k + l)
    (hCrit : ∀ i, mfderiv (J (I → ℝ)) (J ℝ) f (p i) = 0)
    (hMorse : ∀ i, IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f (p i)) 0).det)
    (hIndex : ∀ i, morseCriticalIndex (I := I) f (p i) = k) :
    ∃ e : ι → OpenPartialHomeomorph M (Euc k × Euc l),
      Pairwise (fun i j => Disjoint (e i).source (e j).source) ∧
      ∀ i, p i ∈ (e i).source ∧ e i (p i) = 0 ∧
        ContMDiffOn (J (I → ℝ)) (J (Euc k × Euc l)) ∞ (e i) (e i).source ∧
        ContMDiffOn (J (Euc k × Euc l)) (J (I → ℝ)) ∞ (e i).symm (e i).target ∧
        ∀ x ∈ (e i).source, f x = f (p i) + quadraticMorseFunction (e i x) := by
  have hDim' : Fintype.card I = finrank ℝ (Euc k) + finrank ℝ (Euc l) := by
    simpa [Euc] using hDim
  exact exists_disjoint_diagonal_morse_charts_with_fixed_models (Euc k) (Euc l) f hf p hp hDim'
    hCrit hMorse (fun i => (hIndex i).trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k)).symm)

end

end Uniruledness.AbelianCover
