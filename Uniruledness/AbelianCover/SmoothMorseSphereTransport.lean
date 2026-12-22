import Uniruledness.AbelianCover.MorseConnectingLevelSpheres
import Mathlib.Geometry.Manifold.Instances.Sphere
import Uniruledness.AbelianCover.RegularLevelManifold

/-! Smoothness and immersion of the spherical sections after
rescaling the unit sphere and applying smooth chart maps. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D E X Y : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace D X]
  [TopologicalSpace Y] [ChartedSpace E Y]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)

set_option backward.isDefEq.respectTransparency false in
/-- If both directions of an open partial homeomorphism are
smooth, its differential is injective on its open source. -/
theorem mfderiv_injective_of_smooth_openPartialHomeomorph
    (S : OpenPartialHomeomorph X Y)
    (hS : ContMDiffOn (Model D) (Model E) ∞ S S.source)
    (hSi : ContMDiffOn (Model E) (Model D) ∞ S.symm S.target)
    {x : X} (hx : x ∈ S.source) :
    Injective (mfderiv (Model D) (Model E) S x) := by
  have hD := (hS.contMDiffAt (S.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hDi := (hSi.contMDiffAt (S.open_target.mem_nhds (S.map_source hx))).mdifferentiableAt (by simp)
  have hComp := mfderiv_comp x hDi hD
  have hEq : S.symm ∘ S =ᶠ[𝓝 x] (id : X → X) :=
    (S.open_source.eventually_mem hx).mono fun y hy => S.left_inv hy
  rw [hEq.mfderiv_eq, mfderiv_id] at hComp
  intro u v h
  have he := congrArg (fun w => mfderiv (Model E) (Model D) S.symm (S x) w) h
  have hEval (w : TangentSpace (Model D) x) :
      mfderiv (Model E) (Model D) S.symm (S x) (mfderiv (Model D) (Model E) S x w) = w :=
    (congrArg (fun L : D →L[ℝ] D => L w) hComp).symm
  exact (hEval u).symm.trans (he.trans (hEval v))

end

section Sphere

variable {A B : Type*}
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

omit [FiniteDimensional ℝ A] in
/-- Restricting a nonzero homothety to the unit sphere gives
a smooth immersed parametrization of the sphere of that radius. -/
theorem contMDiff_and_mfderiv_injective_scaled_unitSphere {n : ℕ}
    [Fact (finrank ℝ A = n + 1)] {r : ℝ} (hr : 0 < r) :
    let k (v : sphere (0 : A) 1) := r • v.val
    ContMDiff (𝓡 n) (Model A) ∞ k ∧
      ∀ v : sphere (0 : A) 1, Injective (mfderiv (𝓡 n) (Model A) k v) := by
  let L : A →L[ℝ] A := r • ContinuousLinearMap.id ℝ A
  have hL : Injective L := by
    intro x y h
    change r • x = r • y at h
    exact (smul_right_injective _ hr.ne') h
  have hLDer (a : A) : mfderiv (Model A) (Model A) L a = L := by
    rw [mfderiv_eq_fderiv, L.fderiv]
    ext v
    rfl
  have hLSm : ContMDiff (Model A) (Model A) ∞ L := L.contDiff.contMDiff
  have hC := contMDiff_coe_sphere (m := ∞) (n := n) (E := A)
  refine ⟨hLSm.comp hC, ?_⟩
  intro v
  have hComp := mfderiv_comp v
    ((hLSm v.val).mdifferentiableAt (by simp))
    ((hC v).mdifferentiableAt (by simp))
  change Injective (mfderiv (𝓡 n) (Model A) (L ∘ (Subtype.val : sphere (0 : A) 1 → A)) v)
  rw [hComp, hLDer]
  have hInj : Injective (mfderiv (𝓡 n) (Model A) (Subtype.val : sphere (0 : A) 1 → A) v) := by
    convert! injective_mvfderiv_subtypeVal_sphere (n := n) v
  exact hL.comp hInj

/-- A parametrization of an axis sphere followed by a smooth
partial diffeomorphism is smooth and immersed. The linear
map represents either of the two coordinate-axis inclusions. -/
theorem contMDiff_and_mfderiv_injective_transported_axisSphere
    {D P : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace P] [ChartedSpace D P]
    {n : ℕ} [Fact (finrank ℝ A = n + 1)] {r : ℝ} (hr : 0 < r)
    (L : A →L[ℝ] B) (hL : Injective L)
    (e : OpenPartialHomeomorph B P)
    (hE : ContMDiffOn (Model B) (Model D) ∞ e e.source)
    (hEi : ContMDiffOn (Model D) (Model B) ∞ e.symm e.target)
    (hDomain : ∀ v : sphere (0 : A) 1, L (r • v.val) ∈ e.source) :
    let k (v : sphere (0 : A) 1) := e (L (r • v.val))
    ContMDiff (𝓡 n) (Model D) ∞ k ∧
      ∀ v : sphere (0 : A) 1, Injective (mfderiv (𝓡 n) (Model D) k v) := by
  obtain ⟨hK, hKi⟩ := contMDiff_and_mfderiv_injective_scaled_unitSphere (A := A) (n := n) hr
  let g (v : sphere (0 : A) 1) := L (r • v.val)
  have hLSm : ContMDiff (Model A) (Model B) ∞ L := L.contDiff.contMDiff
  have hG : ContMDiff (𝓡 n) (Model B) ∞ g := hLSm.comp hK
  refine ⟨fun v => (hE.contMDiffAt (e.open_source.mem_nhds (hDomain v))).comp v (hG v), ?_⟩
  intro v
  have hGDer : Injective (mfderiv (𝓡 n) (Model B) g v) := by
    have hComp := mfderiv_comp v
      ((hLSm (r • v.val)).mdifferentiableAt (by simp))
      ((hK v).mdifferentiableAt (by simp))
    change Injective (mfderiv (𝓡 n) (Model B) (L ∘ fun v => r • (v : sphere (0 : A) 1).val) v)
    have hLDer : mfderiv (Model A) (Model B) L (r • v.val) = L := by
      rw [mfderiv_eq_fderiv, L.fderiv]
      ext w
      rfl
    rw [hComp, hLDer]
    exact hL.comp (hKi v)
  have hDiff := (hE.contMDiffAt (e.open_source.mem_nhds (hDomain v))).mdifferentiableAt (by simp)
  change Injective (mfderiv (𝓡 n) (Model D) (e ∘ g) v)
  rw [mfderiv_comp v hDiff ((hG v).mdifferentiableAt (by simp))]
  exact (mfderiv_injective_of_smooth_openPartialHomeomorph e hE hEi (hDomain v)).comp hGDer

/-- Scaling identifies the unit sphere with a sphere of any positive radius. -/
noncomputable def unitSphereScaleHomeomorph {r : ℝ} (hr : 0 < r) :
    sphere (0 : A) 1 ≃ₜ sphere (0 : A) r where
  toFun v := ⟨r • v.val, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mem_sphere_zero_iff_norm.mp v.property, mul_one])⟩
  invFun v := ⟨r⁻¹ • v.val, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      mem_sphere_zero_iff_norm.mp v.property, inv_mul_cancel₀ hr.ne'])⟩
  left_inv v := Subtype.ext (by
    change r⁻¹ • (r • v.val) = v.val
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul])
  right_inv v := Subtype.ext (by
    change r • (r⁻¹ • v.val) = v.val
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul])
  continuous_toFun := (continuous_subtype_val.const_smul r).subtype_mk _
  continuous_invFun := (continuous_subtype_val.const_smul r⁻¹).subtype_mk _

/-- The unit-sphere parametrization preserves the image of a
transported sphere and is a smooth immersion in the ambient manifold. -/
theorem exists_smooth_unitSphere_parametrization_of_transport
    {D P : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace P] [ChartedSpace D P]
    [T2Space P] {n : ℕ} [Fact (finrank ℝ A = n + 1)] {r : ℝ} (hr : 0 < r)
    {f : P → ℝ} {b : ℝ} (j : C(sphere (0 : A) r, {y : P // f y = b})) (hJ : IsClosedEmbedding j)
    (L : A →L[ℝ] B) (hL : Injective L) (e : OpenPartialHomeomorph B P)
    (hE : ContMDiffOn (Model B) (Model D) ∞ e e.source)
    (hEi : ContMDiffOn (Model D) (Model B) ∞ e.symm e.target)
    (hParam : ∀ v : sphere (0 : A) r, L v.val ∈ e.source ∧ (j v).val = e (L v.val)) :
    ∃ k : C(sphere (0 : A) 1, {y : P // f y = b}), IsClosedEmbedding k ∧ range k = range j ∧
      ContMDiff (𝓡 n) (Model D) ∞ (Subtype.val ∘ k) ∧
      ∀ v, Injective (mfderiv (𝓡 n) (Model D) (Subtype.val ∘ k) v) := by
  let ψ : sphere (0 : A) 1 ≃ₜ sphere (0 : A) r := unitSphereScaleHomeomorph hr
  let k := j.comp ⟨ψ, ψ.continuous⟩
  have hEq : Subtype.val ∘ k = fun v => e (L (r • v.val)) :=
    funext fun v => (hParam (ψ v)).2
  have hDomain (v : sphere (0 : A) 1) : L (r • v.val) ∈ e.source := (hParam (ψ v)).1
  obtain ⟨hK, hKi⟩ := contMDiff_and_mfderiv_injective_transported_axisSphere (n := n)
    hr L hL e hE hEi hDomain
  let : CompactSpace (sphere (0 : A) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hRange : range k = range j := ψ.surjective.range_comp j
  exact ⟨k, k.continuous.isClosedEmbedding (hJ.injective.comp ψ.injective), hRange,
    hEq.symm ▸ hK, hEq.symm ▸ hKi⟩

end Sphere

section RegularLevel

variable {I M A : Type*} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  {n d : ℕ} [Fact (finrank ℝ A = n + 1)] {f : M → ℝ} {b : ℝ}

omit [FiniteDimensional ℝ A] in
/-- Ambient smoothness and immersion descend to a regular-level atlas. -/
theorem RegularLevelAtlas.sphere_immersion_of_ambient (B : RegularLevelAtlas (I := I) f b d)
    (k : sphere (0 : A) 1 → {y : M // f y = b})
    (hK : ContMDiff (𝓡 n) (Model (I → ℝ)) ∞ (Subtype.val ∘ k))
    (hImm : ∀ v, Injective (mfderiv (𝓡 n) (Model (I → ℝ)) (Subtype.val ∘ k) v)) :
    letI := B.chartedSpace
    ContMDiff (𝓡 n) (Model (Fin d → ℝ)) ∞ k ∧
      ∀ v, Injective (mfderiv (𝓡 n) (Model (Fin d → ℝ)) k v) := by
  let := B.chartedSpace
  let := B.isManifold
  have hSm := (B.contMDiff_into_iff (𝓡 n) k).mpr hK
  refine ⟨hSm, fun v => ?_⟩
  have hComp := mfderiv_comp v ((B.contMDiff_subtype_val (k v)).mdifferentiableAt (by simp))
    ((hSm v).mdifferentiableAt (by simp))
  have hInj := hImm v
  rw [hComp] at hInj
  exact fun u w he => hInj (congrArg (fun z => mfderiv (Model (Fin d → ℝ)) (Model (I → ℝ))
    Subtype.val (k v) z) he)

end RegularLevel

end Uniruledness.AbelianCover
