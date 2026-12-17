import Uniruledness.AbelianCover.ManifoldLocalInverse

/-! Local invertibility along a fixed zero section from the vertical differential. -/

namespace Uniruledness.AbelianCover

open Filter Function Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {E V P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace P] [ChartedSpace E P] [IsManifold 𝓘(ℝ, E) ∞ P]

private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev ProductModel := (Model E).prod (Model V)

local instance zeroSectionProductChartedSpace : ChartedSpace (E × V) (P × V) :=
  inferInstanceAs (ChartedSpace (ModelProd E V) (P × V))

set_option backward.isDefEq.respectTransparency false in
private theorem hasMFDerivAt_zeroSection (p : P) :
    HasMFDerivAt (Model E) (ProductModel (E := E) (V := V)) (fun q : P => (q, (0 : V))) p
      (ContinuousLinearMap.inl ℝ E V) := by
  have hId : HasMFDerivAt (Model E) (Model E) (id : P → P) p (ContinuousLinearMap.id ℝ E) :=
    hasMFDerivAt_id p
  have hConst : HasMFDerivAt (Model E) (Model V) (fun _ : P => (0 : V)) p 0 :=
    hasMFDerivAt_const 0 p
  exact (hId.prodMk hConst).congr_mfderiv (ContinuousLinearMap.ext fun _ => rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem hasMFDerivAt_verticalFiber (p : P) (v : V) :
    HasMFDerivAt (Model V) (ProductModel (E := E) (V := V)) (fun w : V => (p, w)) v
      (ContinuousLinearMap.inr ℝ E V) := by
  have hId : HasMFDerivAt (Model V) (Model V) (id : V → V) v (ContinuousLinearMap.id ℝ V) :=
    hasMFDerivAt_id v
  have hConst : HasMFDerivAt (Model V) (Model E) (fun _ : V => p) v 0 :=
    hasMFDerivAt_const p v
  exact (hConst.prodMk hId).congr_mfderiv (ContinuousLinearMap.ext fun _ => rfl)

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The derivative of the vertical coordinate along a fiber equals
the vertical block of the full derivative. -/
theorem zeroSection_verticalDerivative_eq (F : P × V → P × V) (p : P)
    (hF : MDifferentiableAt (ProductModel (E := E) (V := V)) (ProductModel (E := E) (V := V)) F (p, 0))
    (v : V) :
    mfderiv (Model V) (Model V) (fun w => (F (p, w)).2) 0 v =
      (mfderiv (ProductModel (E := E) (V := V)) (ProductModel (E := E) (V := V)) F (p, 0) ((0 : E), v) : E × V).2 := by
  have hZ := HasMFDerivAt.comp (0 : V) hF.hasMFDerivAt (hasMFDerivAt_verticalFiber p 0)
  have hS := HasMFDerivAt.comp (0 : V)
    (hasMFDerivAt_snd (I := Model E) (I' := Model V) (F (p, 0))) hZ
  have hEq := congrArg (fun A : V →L[ℝ] V => A v) hS.mfderiv
  exact hEq

set_option maxHeartbeats 5800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A smooth map fixing the zero section is locally invertible there
if the vertical differential on its fibers is injective. -/
theorem isLocalDiffeomorphAt_fixedZeroSection_of_vertical
    (F : P × V → P × V) (p : P) {U : Set (P × V)}
    (hU : IsOpen U) (hp : (p, 0) ∈ U)
    (hSm : ContMDiffOn (ProductModel (E := E) (V := V)) (ProductModel (E := E) (V := V)) ∞ F U)
    (hZero : ∀ᶠ q in 𝓝 p, F (q, 0) = (q, 0))
    (hVert : Injective (mfderiv (Model V) (Model V) (fun v => (F (p, v)).2) 0)) :
    IsLocalDiffeomorphAt (ProductModel (E := E) (V := V)) (ProductModel (E := E) (V := V)) ∞ F (p, 0) := by
  have hP : IsManifold (ProductModel (E := E) (V := V)) ∞ (P × V) := IsManifold.prod P V
  letI : IsManifold (Model (E × V)) ∞ (P × V) :=
    (show ProductModel (E := E) (V := V) = Model (E × V) from modelWithCornersSelf_prod.symm) ▸ hP
  have hSm' : ContMDiffOn (Model (E × V)) (Model (E × V)) ∞ F U := by
    rw [show Model (E × V) = ProductModel (E := E) (V := V) from modelWithCornersSelf_prod]
    exact hSm
  let D : (E × V) →L[ℝ] (E × V) := mfderiv (ProductModel (E := E) (V := V)) (ProductModel (E := E) (V := V)) F (p, 0)
  have hFD := (hSm.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hInc (x : E) : D (x, 0) = (x, 0) := by
    let i (q : P) := (q, (0 : V))
    have hEq : F ∘ i =ᶠ[𝓝 p] i := hZero
    have hDer := HasMFDerivAt.comp p hFD.hasMFDerivAt (hasMFDerivAt_zeroSection (V := V) p)
    have hD := hDer.mfderiv
    rw [hEq.mfderiv_eq, (hasMFDerivAt_zeroSection (V := V) p).mfderiv] at hD
    exact (congrArg (fun A : E →L[ℝ] (E × V) => A x) hD).symm
  have hKernel (z : E × V) (hz : D z = 0) : z = 0 := by
    have hSum : z = (z.1, 0) + ((0 : E), z.2) := by ext <;> simp
    have hD : D (z.1, 0) + D ((0 : E), z.2) = 0 := by
      rw [← map_add, ← hSum, hz]
    rw [hInc] at hD
    have hz₂ : (D ((0 : E), z.2)).2 = 0 := by
      have h := congrArg (Prod.snd : E × V → V) hD
      change 0 + (D ((0 : E), z.2)).2 = 0 at h
      simpa only [zero_add] using h
    have hZ₂ : z.2 = 0 :=
      hVert ((zeroSection_verticalDerivative_eq F p hFD z.2).trans (hz₂.trans (map_zero _).symm))
    have hz₁ : D (z.1, 0) = 0 := by
      have h := hz
      change D (z.1, z.2) = 0 at h
      rwa [hZ₂] at h
    rw [hInc] at hz₁
    have hZ₁ : z.1 = 0 := congrArg (Prod.fst : E × V → E) hz₁
    exact Prod.ext hZ₁ hZ₂
  have hI : Injective D := by
    intro x y h
    apply sub_eq_zero.mp
    apply hKernel
    rw [map_sub, h, sub_self]
  let L := (LinearEquiv.ofBijective D.toLinearMap ⟨hI, LinearMap.injective_iff_surjective.mp hI⟩).toContinuousLinearEquiv
  have hL : D.IsInvertible := ⟨L, rfl⟩
  have hInv : (mfderiv (Model (E × V)) (Model (E × V)) F (p, 0)).IsInvertible := by
    rw [show Model (E × V) = ProductModel (E := E) (V := V) from modelWithCornersSelf_prod]
    exact hL
  rw [← show Model (E × V) = ProductModel (E := E) (V := V) from modelWithCornersSelf_prod]
  exact isLocalDiffeomorphAt_of_smooth_invertible F (p, 0) hU hp hSm' hInv

end

end Uniruledness.AbelianCover
