import Uniruledness.AbelianCover.FramedCircleFamilySurgeryCover
import Uniruledness.AbelianCover.FramedCircleTubeRetainedTransfer
import Uniruledness.AbelianCover.FramedTubeExteriorHomotopyGroups

/-! The common exterior of finitely many pairwise disjoint framed
circle tubes preserves the based homotopy groups in degrees whose
successor is below the codimension. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

variable {M ι N : Type} [Finite ι] [Fintype N] [Nonempty N] [DecidableEq N]
  [TopologicalSpace M] {n : ℕ} [ChartedSpace (Euc (n + 2)) M]

set_option maxHeartbeats 14000000 in
set_option synthInstance.maxHeartbeats 500000 in
/-- For a finite disjoint framed circle family, deleting all inner
tubes preserves every based homotopy group in the stated range. In
particular, it preserves second homotopy in a six-dimensional level. -/
theorem framedCircleFamilyExterior_homotopyGroup_bijective
    (hn : Fintype.card N + 1 < n + 1)
    (A : ι → FramedInteriorCircleTube (J n) M (n + 1))
    (hDisj : Pairwise (fun i j => Disjoint (A i).tube.target (A j).tube.target))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hRad : ∀ i, b < (A i).radius)
    (ρ : ι → M → ℝ) (hρ : ∀ i, Continuous (ρ i))
    (hRadius : ∀ i p v, ‖v‖ ≤ b → ρ i ((A i).tube (p, v)) = ‖v‖)
    (hBelow : ∀ i, ρ i ⁻¹' Iio b = (A i).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b))
    (hOff : ∀ i, EqOn (ρ i) (fun _ => b) (A i).tube.targetᶜ) :
    let U := circleFamilySurgeryExterior a hρ
    ∀ x : U,
      Bijective (homotopyGroupInducedMap (N := N) (x := x)
        (⟨Subtype.val, continuous_subtype_val⟩ : C(U, M)) rfl) := by
  classical
  intro U₀
  let := Fintype.ofFinite ι
  let U (s : Finset ι) : Opens M := circleFamilySurgeryExterior a (fun i : s => hρ i.val)
  let incl (s : Finset ι) : C(U s, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hFinite (s : Finset ι) : ∀ x : U s,
      Bijective (homotopyGroupInducedMap (N := N) (x := x) (incl s) rfl) := by
    induction s using Finset.induction_on with
    | empty =>
      let D : U ∅ ≃ₜ M := {
        toFun := Subtype.val
        invFun := fun x => ⟨x, fun i => (Finset.notMem_empty i.val i.property).elim⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk _ }
      intro x
      exact homotopyGroupInducedMap_homeomorph_bijective (N := N) D x
    | @insert i s hi hs =>
      let W := U s
      have hKeep : (A i).tube.target ⊆ W := by
        intro x hx j
        have hj : j.val ≠ i := fun he => hi (he ▸ j.property)
        change a < ρ j.val x
        rw [hOff j.val (fun h => disjoint_left.mp (hDisj (Ne.symm hj)) hx h)]
        exact hab
      obtain ⟨T, _, _, hRadT, hCoords⟩ :=
        exists_transferred_framed_interior_circle_tube_with_coordinates (A i) W hKeep (id : W → W)
          (fun _ => (Diffeomorph.refl (J n) W ∞ : W ≃ₘ^∞⟮J n, J n⟯ W).isLocalDiffeomorph _)
          (Homeomorph.refl W).isOpenEmbedding
      let σ : W → ℝ := ρ i ∘ Subtype.val
      have hσ : Continuous σ := (hρ i).comp continuous_subtype_val
      have hSrc : T.tube.source = (A i).tube.source := by rw [T.tube_source, (A i).tube_source, hRadT]
      have hRadiusT (p : Circle) (v : Euc (n + 1)) (hv : ‖v‖ ≤ b) : σ (T.tube (p, v)) = ‖v‖ := by
        have hz : (p, v) ∈ (A i).tube.source := (A i).tube_source.symm ▸
          ⟨mem_univ _, mem_ball_zero_iff.mpr (hv.trans_lt (hRad i))⟩
        obtain ⟨x, hx, he⟩ := hCoords (p, v) hz
        rw [he]
        change ρ i x.val = ‖v‖
        rw [hx]
        exact hRadius i p v hv
      have hBelowT : σ ⁻¹' Iio b = T.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b) := by
        ext x
        change x.val ∈ ρ i ⁻¹' Iio b ↔ _
        rw [hBelow i]
        constructor
        · rintro ⟨z, hz, he⟩
          have hz' : z ∈ (A i).tube.source := (A i).tube_source.symm ▸
            ⟨hz.1, ball_subset_ball (hRad i).le hz.2⟩
          obtain ⟨y, hy, hEq⟩ := hCoords z hz'
          exact ⟨z, hz, hEq.trans (Subtype.ext (hy.trans he))⟩
        · rintro ⟨z, hz, rfl⟩
          have hz' : z ∈ (A i).tube.source := (A i).tube_source.symm ▸
            ⟨hz.1, ball_subset_ball (hRad i).le hz.2⟩
          obtain ⟨y, hy, he⟩ := hCoords z hz'
          rw [he]
          exact ⟨z, hz, hy.symm⟩
      let P := {x : W | a < σ x}
      let D : U (insert i s) ≃ₜ P := {
        toFun x := ⟨⟨x.val, fun j => x.property ⟨j.val, Finset.mem_insert_of_mem j.property⟩⟩,
          x.property ⟨i, Finset.mem_insert_self _ _⟩⟩
        invFun x := ⟨x.val.val, fun j => by
          rcases Finset.mem_insert.mp j.property with he | hj
          · change a < ρ j.val x.val.val
            rw [he]
            exact x.property
          · exact x.val.property ⟨j.val, hj⟩⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun x => Subtype.ext (Subtype.ext rfl)
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
      intro x
      let t := min ((a + b) / 2) ((a + σ (D x).val) / 2)
      have hx : a < σ (D x).val := (D x).property
      have hat : a < t := lt_min (by linarith) (by linarith)
      have htb : t < b := (min_le_left _ _).trans_lt (by linarith)
      have hts : t ≤ σ (D x).val := (min_le_right _ _).trans (by linarith)
      have hTr : b < T.radius := hRadT.symm ▸ hRad i
      have hDim : Fintype.card N + 1 < Module.finrank ℝ (Euc (n + 1)) := by
        rw [finrank_euclideanSpace_fin]
        exact hn
      let j : C(P, W) := ⟨Subtype.val, continuous_subtype_val⟩
      let k : C(U (insert i s), P) := ⟨D, D.continuous⟩
      have hBij : Bijective (homotopyGroupInducedMap (N := N) (x := D x) j rfl) :=
        framedTube_radialExterior_homotopyGroup_bijective (N := N)
          T.tube ha hat htb hTr T.tube_source σ hσ hRadiusT hBelowT (D x) hts hDim
      change Bijective (homotopyGroupInducedMap (N := N) (x := x) ((incl s).comp (j.comp k)) rfl)
      rw [homotopyGroupInducedMap_comp (N := N) (j.comp k) (rfl : (j.comp k) x = (D x).val) (incl s) rfl,
        homotopyGroupInducedMap_comp (N := N) k (rfl : k x = D x) j rfl]
      exact (hs (D x).val).comp
        (hBij.comp (homotopyGroupInducedMap_homeomorph_bijective (N := N) D x))
  let Uall := circleFamilySurgeryExterior a hρ
  let D : Uall ≃ₜ U Finset.univ := {
    toFun := fun x => ⟨x.val, fun i => x.property i.val⟩
    invFun := fun x => ⟨x.val, fun i => x.property ⟨i, Finset.mem_univ _⟩⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext rfl
    continuous_toFun := continuous_subtype_val.subtype_mk _
    continuous_invFun := continuous_subtype_val.subtype_mk _ }
  intro x
  let j : C(Uall, U Finset.univ) := ⟨D, D.continuous⟩
  change Bijective (homotopyGroupInducedMap (N := N) (x := x) ((incl Finset.univ).comp j) rfl)
  rw [homotopyGroupInducedMap_comp (N := N) j (rfl : j x = D x) (incl Finset.univ) rfl]
  exact (hFinite Finset.univ (D x)).comp
    (homotopyGroupInducedMap_homeomorph_bijective (N := N) D x)

end

end Uniruledness.AbelianCover
