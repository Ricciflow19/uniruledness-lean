import Uniruledness.AbelianCover.SmoothRangeProjection
import Uniruledness.AbelianCover.ContinuousOrthonormalProjectionFrames
import Mathlib.Topology.VectorBundle.Basic

/-! Frames of the image of one continuous bundle embedding can be
lifted to the bundle and read in another Euclidean embedding. -/

namespace Uniruledness.AbelianCover

open Bundle ContinuousLinearMap Filter Function Module Set Submodule Topology
open scoped ContDiff Topology

noncomputable section

variable {D E G Y X : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace Y] [TopologicalSpace X]

/-- Continuity of the values on a fixed basis gives operator-norm
continuity for maps out of a finite-dimensional normed space. -/
theorem continuousAt_continuousLinearMap_of_basis
    {A : Y → D →L[ℝ] E} {y : Y}
    (h : ∀ i, ContinuousAt (fun z => A z (finBasis ℝ D i)) y) :
    ContinuousAt A y := by
  let b := finBasis ℝ D
  let L : (Fin (finrank ℝ D) → E) →ₗ[ℝ] (D →L[ℝ] E) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (b.constr ℝ).toLinearMap
  have hL : Continuous L := L.continuous_of_finiteDimensional
  have hEq : A = fun z => L (fun i => A z (b i)) := by
    funext z
    apply ContinuousLinearMap.coe_injective
    have he : (A z).toLinearMap = b.constr ℝ (fun i => A z (b i)) := by
      apply b.ext
      intro i
      exact (b.constr_basis ℝ (fun i => A z (b i)) i).symm
    exact he
  rw [hEq]
  exact hL.continuousAt.comp (continuousAt_pi.mpr h)

variable {V : X → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace D V)] [FiberBundle D V] [VectorBundle ℝ D V]

set_option maxHeartbeats 5500000 in
/-- A continuous vector in the range of an injective bundle map has
a continuous lift to the corresponding fiber of the bundle. -/
theorem continuous_totalSpace_lift_of_bundleEmbedding
    (j : ∀ x, V x →ₗ[ℝ] E) (hj : Continuous (fun v : TotalSpace D V => j v.proj v.2))
    (hInj : ∀ x, Injective (j x)) (f : C(Y, X)) (u : C(Y, E))
    (v : ∀ y, V (f y)) (hV : ∀ y, j (f y) (v y) = u y) :
    Continuous (fun y => TotalSpace.mk' D (f y) (v y)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  rw [FiberBundle.continuousAt_totalSpace D]
  refine ⟨f.continuous.continuousAt, ?_⟩
  let t := trivializationAt D V (f y)
  have hy : f y ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  let Q := EuclideanSpace ℝ (Fin (finrank ℝ D))
  let L : Q ≃L[ℝ] D := ContinuousLinearEquiv.ofFinrankEq (by simp [Q])
  let A (z : Y) : Q →L[ℝ] E :=
    ((j (f z)).comp ((t.symmL ℝ (f z)).comp L.toContinuousLinearMap).toLinearMap).toContinuousLinearMap
  have hBase : ∀ᶠ z in 𝓝 y, f z ∈ t.baseSet := f.continuous.continuousAt.eventually (t.open_baseSet.eventually_mem hy)
  have hA : ContinuousAt A y := by
    apply continuousAt_continuousLinearMap_of_basis
    intro i
    let q := finBasis ℝ Q i
    have hPair : ContinuousAt (fun z => (f z, L q)) y := f.continuous.continuousAt.prodMk continuousAt_const
    have ht : ContinuousAt t.toOpenPartialHomeomorph.symm (f y, L q) :=
      t.toOpenPartialHomeomorph.continuousAt_symm (t.mem_target.mpr hy)
    have hC : ContinuousAt (fun z =>
        (fun w : TotalSpace D V => j w.proj w.2) (t.toPartialEquiv.symm (f z, L q))) y :=
      hj.continuousAt.comp (ContinuousAt.comp (f := fun z : Y => (f z, L q))
        (g := t.toOpenPartialHomeomorph.symm) ht hPair)
    apply hC.congr_of_eventuallyEq
    filter_upwards [hBase] with z hz
    change j (f z) (t.symmL ℝ (f z) (L q)) =
      (fun w : TotalSpace D V => j w.proj w.2) (t.toPartialEquiv.symm (f z, L q))
    rw [t.symmL_apply hz]
    exact congrArg (fun w : TotalSpace D V => j w.proj w.2) (t.mk_symm hz (L q))
  have hInjA (z : Y) (hz : f z ∈ t.baseSet) : Injective (A z) := by
    change Injective (j (f z) ∘ t.symmL ℝ (f z) ∘ L)
    rw [← t.symm_continuousLinearEquivAt_eq hz]
    exact (hInj (f z)).comp ((t.continuousLinearEquivAt ℝ (f z) hz).symm.injective.comp L.injective)
  let B (z : Y) := euclideanGramLeftInverse (A z)
  have hB : ContinuousAt B y := by
    let a : (Q →L[ℝ] E) →L[ℝ] (E →L[ℝ] Q) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearIsometry.toContinuousLinearMap
    have hAd := a.continuous.continuousAt.comp hA
    have hGram : ContinuousAt (fun z => (A z).adjoint.comp (A z)) y := hAd.clm_comp hA
    have hInv := adjoint_comp_isInvertible_of_injective (A y) (hInjA y hy)
    have hInvCont : ContinuousAt (fun z => ((A z).adjoint.comp (A z)).inverse) y :=
      ContinuousAt.comp (f := fun z : Y => (A z).adjoint.comp (A z))
        (g := ContinuousLinearMap.inverse) (hInv.contDiffAt_map_inverse (n := ∞)).continuousAt hGram
    exact hInvCont.clm_comp hAd
  have hCoord : ContinuousAt (fun z => L (B z (u z))) y :=
    L.continuous.continuousAt.comp (hB.clm_apply u.continuous.continuousAt)
  apply hCoord.congr_of_eventuallyEq
  filter_upwards [hBase] with z hz
  let q := L.symm (t.continuousLinearMapAt ℝ (f z) (v z))
  have hEq : A z q = u z := by
    change j (f z) (t.symmL ℝ (f z) (L q)) = u z
    rw [show L q = t.continuousLinearMapAt ℝ (f z) (v z) from L.apply_symm_apply _,
      t.symmL_continuousLinearMapAt hz, hV]
  have hJ := hInjA z hz
  change (t (TotalSpace.mk' D (f z) (v z))).2 = L (B z (u z))
  rw [← hEq, show B z (A z q) = q from euclideanGramLeftInverse_apply_image _ hJ _,
    show L q = t.continuousLinearMapAt ℝ (f z) (v z) from L.apply_symm_apply _,
    t.continuousLinearMapAt_apply_of_mem ℝ hz]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 2500000 in
/-- An orthonormal frame of the range of a continuous bundle embedding
induces an orthonormal frame in any other continuous injective
Euclidean bundle model. -/
theorem exists_orthonormalFrame_transfer_bundleEmbedding
    (j : ∀ x, V x →ₗ[ℝ] E) (hj : Continuous (fun v : TotalSpace D V => j v.proj v.2))
    (hjInj : ∀ x, Injective (j x))
    (k : ∀ x, V x →ₗ[ℝ] G) (hk : Continuous (fun v : TotalSpace D V => k v.proj v.2))
    (hkInj : ∀ x, Injective (k x)) (f : C(Y, X))
    (b : C(Y, ι → E)) (hB : ∀ y, Orthonormal ℝ (b y))
    (hSpan : ∀ y, Submodule.span ℝ (range (b y)) = (j (f y)).range) :
    ∃ c : C(Y, ι → G), (∀ y, Orthonormal ℝ (c y)) ∧
      ∀ y, Submodule.span ℝ (range (c y)) = (k (f y)).range := by
  have hMem (y : Y) (i : ι) : b y i ∈ (j (f y)).range :=
    hSpan y ▸ Submodule.subset_span (mem_range_self i)
  choose v hv using hMem
  have hCont (i : ι) : Continuous (fun y => TotalSpace.mk' D (f y) (v y i)) :=
    continuous_totalSpace_lift_of_bundleEmbedding j hj hjInj f
      ⟨fun y => b y i, (continuous_apply i).comp b.continuous⟩ (fun y => v y i) (fun y => hv y i)
  have hLin (y : Y) : LinearIndependent ℝ (v y) := by
    have h : LinearIndependent ℝ (j (f y) ∘ v y) := by
      simpa only [Function.comp_def, hv] using (hB y).linearIndependent
    exact h.of_comp _
  have hFull (y : Y) : Submodule.span ℝ (range (v y)) = ⊤ := by
    have hMap : Submodule.map (j (f y)) (Submodule.span ℝ (range (v y))) = (j (f y)).range := by
      rw [Submodule.map_span, ← range_comp]
      simpa only [Function.comp_def, hv] using hSpan y
    apply top_unique
    intro w _
    obtain ⟨w', hw', hEq⟩ := hMap.symm ▸ (show j (f y) w ∈ (j (f y)).range from ⟨w, rfl⟩)
    exact hjInj (f y) hEq ▸ hw'
  let a : C(Y, ι → G) := ⟨fun y => k (f y) ∘ v y, continuous_pi fun i => hk.comp (hCont i)⟩
  have hA (y : Y) : LinearIndependent ℝ (a y) := by
    change LinearIndependent ℝ ((k (f y) : V (f y) → G) ∘ v y)
    have hKer : LinearMap.ker (k (f y)) = ⊥ := LinearMap.ker_eq_bot.mpr (hkInj (f y))
    exact (hLin y).map' (k (f y)) hKer
  let c : C(Y, ι → G) :=
    ⟨fun y => gramNormalizeFrame (a y), continuous_gramNormalizeFrame a.continuous hA⟩
  refine ⟨c, fun y => gramNormalizeFrame_orthonormal (hA y), ?_⟩
  intro y
  have ha : Submodule.span ℝ (range (a y)) = (k (f y)).range := by
    change Submodule.span ℝ (range (k (f y) ∘ v y)) = _
    rw [range_comp, ← Submodule.map_span, hFull, Submodule.map_top]
  change Submodule.span ℝ (range (gramNormalizeFrame (a y))) = _
  rw [gramNormalizeFrame_span (hA y), ha]

end

end Uniruledness.AbelianCover
