import Uniruledness.AbelianCover.CompactManifoldCountableAvoidance

/-! Smooth general position on an open submanifold of a
compact smooth manifold, with the homotopy kept inside the
open submanifold. -/

namespace Uniruledness.AbelianCover

open Function Module Set Topology TopologicalSpace
open scoped ContDiff Manifold unitInterval

noncomputable section

variable {D F X M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace F X]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [T2Space M] [CompactSpace M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

set_option maxHeartbeats 6900000 in
/-- The countable avoidance homotopy restricts to an
open smoothly embedded part of a compact manifold. -/
theorem exists_homotopy_avoiding_countable_images_in_open_embedding
    (i : X → M) (hi : IsOpenEmbedding i) (hiSmooth : ContMDiff (Model F) (Model F) ∞ i)
    (f : C(D, X)) {K L : Set D} (hK : IsCompact K) (hL : IsCompact L)
    {G H : Set X} (hG : IsOpen G) (hH : IsOpen H) (hKG : MapsTo f K G) (hLH : MapsTo f L H)
    {ι : Type} [Countable ι] (n : ι → ℕ) (B : ∀ k, Opens (Euc (n k)))
    (j : ∀ k, B k → X) (hj : ∀ k, ContMDiff (Model (Euc (n k))) (Model F) ∞ (j k))
    (hDim : ∀ k, finrank ℝ D + n k < finrank ℝ F) :
    ∃ A : C(↥unitInterval × K, X),
      (∀ x : K, ∀ k y, A (1, x) ≠ j k y) ∧ (∀ x : K, A (0, x) = f x.val) ∧
      (∀ t x, A (t, x) ∈ G) ∧ ∀ t (x : K), x.val ∈ L → A (t, x) ∈ H := by
  let : Nonempty M := ⟨i (f 0)⟩
  let f' := (⟨i, hi.continuous⟩ : C(X, M)).comp f
  obtain ⟨g, J, _, hAvoid, hEnd, hMapG, hMapH⟩ :=
    exists_smooth_homotopy_avoiding_countable_images f' hK hL
      (hi.isOpenMap G hG) (hi.isOpenMap H hH)
      (fun x hx => mem_image_of_mem i (hKG hx)) (fun x hx => mem_image_of_mem i (hLH hx))
      n B (fun k => i ∘ j k) (fun k => hiSmooth.comp (hj k)) hDim
  let W (z : ↥unitInterval × K) : range i := ⟨J z, by
    obtain ⟨x, _, hx⟩ := hMapG z.1 z.2
    exact ⟨x, hx⟩⟩
  let E := hi.isEmbedding.toHomeomorph
  let A : C(↥unitInterval × K, X) :=
    ⟨E.symm ∘ W, E.symm.continuous.comp (J.continuous.subtype_mk _)⟩
  have hEq (z : ↥unitInterval × K) : i (A z) = J z :=
    congrArg Subtype.val (E.apply_symm_apply (W z))
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro x k y h
    apply hAvoid x k y
    exact (hEnd x).2.symm.trans ((hEq (1, x)).symm.trans (congrArg i h))
  · intro x
    exact hi.injective ((hEq (0, x)).trans (hEnd x).1)
  · intro t x
    obtain ⟨y, hy, heq⟩ := hMapG t x
    exact (hi.injective (heq.trans (hEq (t, x)).symm)) ▸ hy
  · intro t x hx
    obtain ⟨y, hy, heq⟩ := hMapH t x hx
    exact (hi.injective (heq.trans (hEq (t, x)).symm)) ▸ hy

/-- In a smoothly embedded open part of a compact
manifold, the complement of countably many smooth
images of smaller dimensions meets every nonempty open set. -/
theorem exists_mem_open_avoiding_countable_lower_dimensional_images
    (i : X → M) (hi : IsOpenEmbedding i) (hiSmooth : ContMDiff (Model F) (Model F) ∞ i)
    {G : Set X} (hG : IsOpen G) (hNonempty : G.Nonempty)
    {ι : Type} [Countable ι] (n : ι → ℕ) (B : ∀ k, Opens (Euc (n k)))
    (j : ∀ k, B k → X) (hj : ∀ k, ContMDiff (Model (Euc (n k))) (Model F) ∞ (j k))
    (hDim : ∀ k, n k < finrank ℝ F) :
    ∃ x ∈ G, ∀ k y, x ≠ j k y := by
  obtain ⟨x, hx⟩ := hNonempty
  let D := Euc 0
  let K : Set D := {0}
  let f : C(D, X) := ContinuousMap.const D x
  have hDim' (k : ι) : finrank ℝ D + n k < finrank ℝ F := by
    simpa [D, Euc] using hDim k
  obtain ⟨A, hAvoid, _, hAG, _⟩ :=
    exists_homotopy_avoiding_countable_images_in_open_embedding i hi hiSmooth
      f (isCompact_singleton (x := (0 : D))) (isCompact_empty (X := D)) hG isOpen_univ
      (fun _ _ => hx) (mapsTo_univ _ _) n B j hj hDim'
  let z : K := ⟨0, mem_singleton _⟩
  exact ⟨A (1, z), hAG 1 z, hAvoid z⟩

end

end Uniruledness.AbelianCover
