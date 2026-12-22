import Mathlib.Topology.Homotopy.Lifting

/-!
# Gluing functions whose differences are locally constant
-/

namespace Uniruledness.AbelianCover

open Bundle Filter Set
open scoped Topology

noncomputable section

variable {X A I : Type*} [TopologicalSpace X] [AddCommGroup A]

set_option backward.isDefEq.respectTransparency false in
private def locallyConstantDifferenceBundle [TopologicalSpace A] [DiscreteTopology A]
    (U : I → Set X) (hOpen : ∀ i, IsOpen (U i)) (hCover : ∀ x, ∃ i, x ∈ U i)
    (f : I → X → A)
    (hDiff : ∀ i j x, x ∈ U i ∩ U j →
      (fun y => f i y - f j y) =ᶠ[𝓝 x] fun _ => f i x - f j x) :
    FiberBundleCore I X A where
  baseSet := U
  isOpen_baseSet := hOpen
  indexAt x := (hCover x).choose
  mem_baseSet_at x := (hCover x).choose_spec
  coordChange i j x a := a + (f i x - f j x)
  coordChange_self i x _ a := by simp
  continuousOn_coordChange i j := by
    intro p hp
    have hNear := (hDiff i j p.1 hp.1).comp_tendsto continuousAt_fst
    have hSnd : ∀ᶠ q : X × A in 𝓝 p, q.2 = p.2 :=
      continuousAt_snd.eventually ((isOpen_discrete ({p.2} : Set A)).eventually_mem (mem_singleton p.2))
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [hNear, hSnd] with q hq hq'
    exact congrArg₂ (· + ·) hq' hq
  coordChange_comp i j k x _ a := by abel

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
/-- On a simply connected space, local functions with locally constant
differences glue up to locally constant corrections. The global function
can be given any specified value at a base point. -/
theorem exists_function_of_locallyConstant_differences [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X]
    (U : I → Set X) (hOpen : ∀ i, IsOpen (U i)) (hCover : ∀ x, ∃ i, x ∈ U i)
    (f : I → X → A)
    (hDiff : ∀ i j x, x ∈ U i ∩ U j →
      (fun y => f i y - f j y) =ᶠ[𝓝 x] fun _ => f i x - f j x)
    (o : X) (z : A) :
    ∃ g : X → A, g o = z ∧ ∀ i x, x ∈ U i →
      (fun y => g y - f i y) =ᶠ[𝓝 x] fun _ => g x - f i x := by
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  let B := locallyConstantDifferenceBundle U hOpen hCover f hDiff
  letI : TopologicalSpace B.TotalSpace := B.toTopologicalSpace
  letI : FiberBundle A B.Fiber := B.fiberBundle
  let e : B.TotalSpace := ⟨o, z - f (B.indexAt o) o⟩
  have hCov : IsCoveringMap (π A B.Fiber) := FiberBundle.isCoveringMap
  obtain ⟨s, ⟨hs₀, hs⟩, _⟩ := hCov.existsUnique_continuousMap_lifts
    (ContinuousMap.id X) o e rfl
  have hProj (x : X) : (s x).proj = x := congrFun hs x
  let g (x : X) : A := (show A from (s x).snd) + f (B.indexAt (s x).proj) (s x).proj
  refine ⟨g, ?_, fun i x hx => ?_⟩
  · change (show A from (s o).snd) + f (B.indexAt (s o).proj) (s o).proj = z
    rw [hs₀]
    change z - f (B.indexAt o) o + f (B.indexAt o) o = z
    exact sub_add_cancel _ _
  let T := B.localTriv i
  have hS : s x ∈ T.source := by
    change (s x).proj ∈ U i
    rwa [hProj]
  have hC : ContinuousAt (fun y => (T (s y)).2) x :=
    continuous_snd.continuousAt.comp
      ((T.continuousOn_toFun.continuousAt (T.open_source.mem_nhds hS)).comp s.continuous.continuousAt)
  have hVal (y : X) : (T (s y)).2 = g y - f i y := by
    change (show A from (s y).snd) + (f (B.indexAt (s y).proj) (s y).proj - f i (s y).proj) =
      ((show A from (s y).snd) + f (B.indexAt (s y).proj) (s y).proj) - f i y
    rw [show f i (s y).proj = f i y from congrArg (f i) (hProj y)]
    abel
  filter_upwards [hC.eventually ((isOpen_discrete ({(T (s x)).2} : Set A)).eventually_mem (mem_singleton _))]
    with y hy
  exact (hVal y).symm.trans ((mem_singleton_iff.mp hy).trans (hVal x))

end

end Uniruledness.AbelianCover
