import Uniruledness.AbelianCover.FramedCircleFamilySurgeryCover
import Uniruledness.AbelianCover.FramedCircleTubeRetainedTransfer
import Uniruledness.AbelianCover.FramedTubeExteriorFundamentalGroup
import Uniruledness.AbelianCover.FramedTubeExteriorPaths

/-! Removing finitely many pairwise disjoint framed circle tubes
of codimension at least three preserves the fundamental group. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

variable {M ι : Type} [Finite ι] [TopologicalSpace M] [T2Space M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] {n : ℕ} [ChartedSpace (Euc (n + 2)) M]

local instance familyExteriorCircleDimension : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩
local instance familyExteriorNormalDimension : Fact (Module.finrank ℝ (Euc (n + 1)) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

set_option maxHeartbeats 14000000 in
set_option synthInstance.maxHeartbeats 500000 in
/-- The common exterior of finitely many disjoint framed circle tubes
is path connected and its actual inclusion induces an isomorphism on
fundamental groups. -/
theorem framedCircleFamilyExterior_fundamentalGroup_bijective
    (hn : 2 ≤ n) (q₀ : sphere (0 : Euc (n + 1)) 1)
    (A : ι → FramedInteriorCircleTube (J n) M (n + 1))
    (hDisj : Pairwise (fun i j => Disjoint (A i).tube.target (A j).tube.target))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hRad : ∀ i, b < (A i).radius)
    (ρ : ι → M → ℝ) (hρ : ∀ i, Continuous (ρ i))
    (hRadius : ∀ i p v, ‖v‖ ≤ b → ρ i ((A i).tube (p, v)) = ‖v‖)
    (hBelow : ∀ i, ρ i ⁻¹' Iio b = (A i).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b))
    (hOff : ∀ i, EqOn (ρ i) (fun _ => b) (A i).tube.targetᶜ) :
    let U := circleFamilySurgeryExterior a hρ
    PathConnectedSpace U ∧ ∀ x : U,
      Bijective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, M)) x) := by
  classical
  let := Fintype.ofFinite ι
  let U (s : Finset ι) : Opens M := circleFamilySurgeryExterior a (fun i : s => hρ i.val)
  let incl (s : Finset ι) : C(U s, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hFinite (s : Finset ι) : PathConnectedSpace (U s) ∧ ∀ x : U s,
      Bijective (FundamentalGroup.map (incl s) x) := by
    induction s using Finset.induction_on with
    | empty =>
      let D : U ∅ ≃ₜ M := {
        toFun := Subtype.val
        invFun := fun x => ⟨x, fun i => (Finset.notMem_empty i.val i.property).elim⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk _ }
      exact ⟨D.symm.pathConnectedSpace, fun x => fundamentalGroup_map_bijective_of_homotopyEquiv D.toHomotopyEquiv x⟩
    | @insert i s hi hs =>
      let W := U s
      let : PathConnectedSpace W := hs.1
      let : LocallyPathConnectedSpace W := W.isOpen.locallyPathConnectedSpace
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
      let t := (a + b) / 2
      have ht : t ∈ Ioo a b := by dsimp [t]; constructor <;> linarith
      have hTr : b < T.radius := hRadT.symm ▸ hRad i
      let z : Circle × Euc (n + 1) := (1, t • q₀.val)
      have hNorm : ‖z.2‖ = t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha.trans ht.1), mem_sphere_zero_iff_norm.mp q₀.property, mul_one]
      have hZ : a < σ (T.tube z) := by rw [hRadiusT z.1 z.2 (hNorm.trans_le ht.2.le), hNorm]; exact ht.1
      have hDim : 1 < Module.finrank ℝ (Euc (n + 1)) := by rw [finrank_euclideanSpace_fin]; omega
      have hP : PathConnectedSpace P := ⟨⟨⟨T.tube z, hZ⟩⟩, fun x y =>
        framedTube_radialExterior_joined T.tube ha ht.1 ht.2 hTr T.tube_source σ hσ hRadiusT hBelowT hDim
          x y (PathConnectedSpace.joined _ _)⟩
      let _ := hP
      refine ⟨D.symm.pathConnectedSpace, fun x => ?_⟩
      let j : C(P, W) := ⟨Subtype.val, continuous_subtype_val⟩
      let k : C(U (insert i s), P) := ⟨D, D.continuous⟩
      have hMap : incl (insert i s) = (incl s).comp (j.comp k) := ContinuousMap.ext (fun _ => rfl)
      have hBij : Bijective (FundamentalGroup.map j (D x)) :=
        framedTube_radialExterior_fundamentalGroup_bijective (m := 1) (J n) T.tube (by omega : 1 < n) q₀
          ha ht.1 ht.2 hTr T.tube_source σ hσ hRadiusT hBelowT (D x)
      rw [hMap, fundamentalGroup_map_comp', fundamentalGroup_map_comp']
      exact (hs.2 (D x).val).comp (hBij.comp (fundamentalGroup_map_bijective_of_homotopyEquiv D.toHomotopyEquiv x))
  let Uall := circleFamilySurgeryExterior a hρ
  let D : Uall ≃ₜ U Finset.univ := {
    toFun := fun x => ⟨x.val, fun i => x.property i.val⟩
    invFun := fun x => ⟨x.val, fun i => x.property ⟨i, Finset.mem_univ _⟩⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext rfl
    continuous_toFun := continuous_subtype_val.subtype_mk _
    continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let _ := (hFinite Finset.univ).1
  refine ⟨D.symm.pathConnectedSpace, fun x => ?_⟩
  let j : C(Uall, U Finset.univ) := ⟨D, D.continuous⟩
  have hMap : (⟨Subtype.val, continuous_subtype_val⟩ : C(Uall, M)) = (incl Finset.univ).comp j := rfl
  rw [hMap, fundamentalGroup_map_comp']
  exact ((hFinite Finset.univ).2 (D x)).comp (fundamentalGroup_map_bijective_of_homotopyEquiv D.toHomotopyEquiv x)

end

end Uniruledness.AbelianCover
