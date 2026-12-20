import Uniruledness.AbelianCover.SphereSumPreservingMarkedDisc
import Uniruledness.AbelianCover.UnframedTangentSphereThroughOpenEmbedding
import Uniruledness.AbelianCover.CircleSurgeryDualSphere

/-! The non-spin source supplies an exterior sphere that changes
the tangent framing obstruction of a dual sphere while leaving its
marked cap disk and single belt intersection fixed. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology.Homotopy

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev H (n : ℕ) := 𝓘(ℝ, Euc (n + 2))
private abbrev D := closedBall (0 : ℂ) 1
private abbrev Sphere (n : ℕ) := sphere (0 : Euc (n + 1)) 1

variable {M Y ι J : Type} [Finite ι] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [TopologicalSpace Y] [T2Space M] [SimplyConnectedSpace M]
  [LocallyPathConnectedSpace M] [T2Space Y] [CompactSpace Y] [Nonempty Y] {n : ℕ}
  [ChartedSpace (Euc (n + 2)) M] [IsManifold (H n) ∞ M]
  [ChartedSpace (Euc (n + 2)) Y] [IsManifold (H n) ∞ Y]
  {A : ι → FramedInteriorCircleTube (H n) M (n + 1)}
  {a b : ℝ} {ρ : ι → M → ℝ} {hρ : ∀ i, Continuous (ρ i)}

private abbrev Coord := EuclideanSpace ℝ J
private abbrev SpinAlg := CliffordAlgebra (negativeInnerProductForm (Coord (J := J)))
local instance framedDualSpinNormedGroup : NormedAddCommGroup (SpinAlg (J := J)) :=
  euclideanCliffordNormedGroup (Coord (J := J))
local instance framedDualSpinNormedSpace : NormedSpace ℝ (SpinAlg (J := J)) :=
  euclideanCliffordNormedSpace (Coord (J := J))

namespace FramedCircleFamilySurgeryCover

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 750000 in
/-- Over a simply connected non-spin source, choose the continuous
dual sphere of a framed circle surgery with trivial full tangent
framing obstruction. Adding an exterior sphere when necessary
preserves the exact cap disk and the unique belt point. -/
theorem exists_framed_continuous_dual_sphere
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (hOdd : HasUnframedTangentSphere (V := Euc (n + 2)) (W := M) J)
    (hDim : finrank ℝ (Euc (n + 2)) = Fintype.card J)
    (hJ : 3 ≤ Fintype.card J) (u : sphere (0 : Coord (J := J)) 1)
    (hn : 3 ≤ n) (ha : 0 < a) (hab : a < b) (hRad : ∀ i, b < (A i).radius)
    (hDisj : Pairwise (fun i j => Disjoint (A i).tube.target (A j).tube.target))
    (hRadius : ∀ i p v, ‖v‖ ≤ b → ρ i ((A i).tube (p, v)) = ‖v‖)
    (hBelow : ∀ i, ρ i ⁻¹' Iio b = (A i).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b))
    (hOff : ∀ i, EqOn (ρ i) (fun _ => b) (A i).tube.targetᶜ)
    (i : ι) (q : Sphere n) {r : ℝ} (har : a < r) (hrb : r < b) :
    ∃ (m : ℕ) (e : Y → Euc m) (F : C(OnePoint ℂ, Y)) (v : C(OnePoint ℂ, J → Euc m)),
      ContMDiff (H n) 𝓘(ℝ, Euc m) ∞ e ∧ IsClosedEmbedding e ∧
      (∀ x, Injective (mfderiv (H n) 𝓘(ℝ, Euc m) e x)) ∧
      (∀ z, Orthonormal ℝ (v z)) ∧
      (∀ z, Submodule.span ℝ (range (v z)) = (mvfderiv (H n) e (F z)).toLinearMap.range) ∧
      (∀ z : D, F (wallSphereDiskChart 0 z) = S.beltCrossingDisk q (ha.trans har) hrb i z) ∧
      F ((0 : ℂ) : OnePoint ℂ) = S.beltSphere (ha.trans hab) i q ∧
      ∀ j z w, F z = S.beltSphere (ha.trans hab) j w →
        j = i ∧ z = ((0 : ℂ) : OnePoint ℂ) ∧ w = q := by
  obtain ⟨F₀, hCap, hOut, hZero, hUnique⟩ := S.exists_dual_sphere_of_simplyConnected_source
    (by omega : 2 ≤ n) ha hab hRad hDisj hRadius hBelow hOff i q har hrb
  let x₀ := F₀ OnePoint.infty
  obtain ⟨m, e, he, heEmb, heImm⟩ := exists_embedding_euclidean_of_compact
    (I := H n) (M := Y)
  obtain ⟨P, hP⟩ := exists_based_tangent_projection_of_immersion (J := J) hDim e he heImm x₀
  let χ := P.secondHomotopySpinSign u hJ
  by_cases hEven : χ (Quotient.mk'' (onePointComplexGenLoop F₀ rfl)) = 1
  · obtain ⟨v, hv, hSpan⟩ := (P.sphereSpinSign_eq_one_iff_unbased_frame u hJ F₀ rfl).mp hEven
    exact ⟨m, e, F₀, v, he, heEmb, heImm, hv, fun z => (hSpan z).trans (hP _), hCap, hZero, hUnique⟩
  let U := circleFamilySurgeryExterior a hρ
  have hAtInf : F₀ OnePoint.infty ∈ range S.exterior := by
    let w : D := ⟨0, mem_closedBall_self zero_le_one⟩
    have hC : wallSphereDiskChart 1 w = OnePoint.infty := by
      change (if (0 : ℂ) = 0 then OnePoint.infty else (((0 : ℂ)⁻¹ : ℂ) : OnePoint ℂ)) = _
      rw [ite_eq_left rfl]
    exact hC ▸ hOut w
  obtain ⟨u₀, hu₀⟩ := hAtInf
  have hSurj := (framedCircleFamilyExterior_homotopyGroup_bijective (N := Fin 2)
    (by simpa using (show 3 < n + 1 by omega)) A hDisj ha hab hRad ρ hρ hRadius hBelow hOff u₀).surjective
  obtain ⟨z, hz, hOddZ⟩ := exists_unframed_tangent_sphere_through_openEmbedding
    hOdd hDim hDim hJ u U S.exterior S.exterior_local S.exterior_injective u₀ hSurj e he heEmb heImm
  let g : C(OnePoint ℂ, Y) := ⟨S.exterior ∘ z, S.exterior_local.contMDiff.continuous.comp z.continuous⟩
  have hg : g OnePoint.infty = x₀ := by change S.exterior (z OnePoint.infty) = _; rw [hz, hu₀]
  have hOddG : χ (Quotient.mk'' (onePointComplexGenLoop g hg)) ≠ 1 := by
    intro h
    obtain ⟨v, hv, hSpan⟩ := (P.sphereSpinSign_eq_one_iff_unbased_frame u hJ g hg).mp h
    exact hOddZ ⟨v, hv, fun w => (hSpan w).trans (hP _)⟩
  obtain ⟨F, hF, hDisc, hCases, hClass⟩ := exists_sphere_sum_preserving_marked_disc F₀ g
    (rfl : F₀ OnePoint.infty = x₀) hg
  have hMul (c d : Multiplicative (ZMod 2)) (hc : c ≠ 1) (hd : d ≠ 1) : c * d = 1 := by
    change c.toAdd + d.toAdd = (0 : ZMod 2)
    have h01 (v : ZMod 2) : v = 0 ∨ v = 1 := by
      fin_cases v
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hc' : c.toAdd = 1 := (h01 c.toAdd).resolve_left hc
    have hd' : d.toAdd = 1 := (h01 d.toAdd).resolve_left hd
    rw [hc', hd']
    decide
  have hFSpin : χ (Quotient.mk'' (onePointComplexGenLoop F hF)) = 1 := by
    let p₀ := onePointComplexGenLoop F₀ (rfl : F₀ OnePoint.infty = x₀)
    let q₀ := onePointComplexGenLoop g hg
    have hClass' : (Quotient.mk'' (onePointComplexGenLoop F hF) : HomotopyGroup (Fin 2) Y x₀) =
        Quotient.mk'' (GenLoop.transAt 1 p₀ q₀) := hClass
    have hProd := congrArg χ (HomotopyGroup.mul_spec (i := (1 : Fin 2)) (p := q₀) (q := p₀)).symm
    exact (congrArg χ hClass').trans (hProd.trans ((map_mul χ _ _).trans (hMul _ _ hOddG hEven)))
  obtain ⟨v, hv, hSpan⟩ := (P.sphereSpinSign_eq_one_iff_unbased_frame u hJ F hF).mp hFSpin
  have hCap' (w : D) : F (wallSphereDiskChart 0 w) = S.beltCrossingDisk q (ha.trans har) hrb i w :=
    (hDisc w.val (mem_closedBall_zero_iff.mp w.property)).trans (hCap w)
  have hZero' : F ((0 : ℂ) : OnePoint ℂ) = S.beltSphere (ha.trans hab) i q :=
    (hDisc 0 (by norm_num)).trans hZero
  refine ⟨m, e, F, v, he, heEmb, heImm, hv, fun w => (hSpan w).trans (hP _), hCap', hZero', ?_⟩
  intro j w v hw
  rcases hCases w with ⟨w', hE, hOrigin⟩ | ⟨w', hE⟩
  · obtain ⟨hj, hw', hv⟩ := hUnique j w' v (hE.symm.trans hw)
    exact ⟨hj, hOrigin hw', hv⟩
  · exact (S.beltSphere_not_mem_exterior ha (ha.trans hab) j v
      ⟨z w', hE.symm.trans hw⟩).elim

end FramedCircleFamilySurgeryCover

end

end Uniruledness.AbelianCover
