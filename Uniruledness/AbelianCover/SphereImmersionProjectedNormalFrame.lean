import Uniruledness.AbelianCover.StableSphereNormalFrame
import Uniruledness.AbelianCover.SphereNormalizationDifferential

/-! The derivative of a smooth immersed sphere, read in an ambient
projection model, has the exact radial kernel of the stabilized
normal-frame theorem. -/

namespace Uniruledness.AbelianCover

open Bundle Function InnerProductSpace Metric Set Submodule
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

private abbrev D := EuclideanSpace ℝ (Fin 3)
private abbrev S := sphere (0 : D) 1
private abbrev CpxSphere := OnePoint ℂ

local instance sphereImmersionFinrank : Fact (Module.finrank ℝ D = 2 + 1) := ⟨by simp [D]⟩

variable {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace W] [ChartedSpace H W]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ W]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Read the differential of a sphere in a fiberwise linear model
of the ambient tangent bundle. The radial component of the source
is first removed. -/
def sphereProjectedDifferential
    {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {m : ℕ} [Fact (Module.finrank ℝ A = m + 1)]
    (p : sphere (0 : A) 1) (f : sphere (0 : A) 1 → W)
    (G : ∀ w : W, TangentSpace I w →ₗ[ℝ] F) (q : sphere (0 : A) 1) : A →L[ℝ] F :=
  ((G (f q)).comp ((mfderiv (𝓡 m) I f q).toLinearMap.comp
    (sphereTangentRetraction (m := m) p q).toLinearMap)).toContinuousLinearMap

set_option maxHeartbeats 4600000 in
/-- In a continuous ambient tangent model the projected differential
varies continuously in the operator norm. -/
theorem continuous_sphereProjectedDifferential
    {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {m : ℕ} [Fact (Module.finrank ℝ A = m + 1)]
    (p : sphere (0 : A) 1) {f : sphere (0 : A) 1 → W} (hf : ContMDiff (𝓡 m) I ∞ f)
    (G : ∀ w : W, TangentSpace I w →ₗ[ℝ] F)
    (hG : Continuous (fun v : TangentBundle I W => G v.proj v.2)) :
    Continuous (sphereProjectedDifferential (m := m) p f G) := by
  let L := sphereProjectedDifferential (m := m) p f G
  let b := Module.finBasis ℝ A
  let Ψ : (Fin (Module.finrank ℝ A) → F) →ₗ[ℝ] (A →L[ℝ] F) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (b.constr ℝ).toLinearMap
  have hColumn (j : Fin (Module.finrank ℝ A)) : Continuous (fun q => L q (b j)) := by
    let h := f ∘ sphereNormalize p
    let v (q : sphere (0 : A) 1) : TangentBundle 𝓘(ℝ, A) A := TotalSpace.mk' A q.val (b j)
    have hv : Continuous v := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, A)).symm.continuous.comp
      (continuous_subtype_val.prodMk continuous_const)
    have hD (q : sphere (0 : A) 1) : mfderiv 𝓘(ℝ, A) I h q.val =
        (mfderiv (𝓡 m) I f q).comp (sphereTangentRetraction (m := m) p q) := by
      have hNorm := sphereNormalize_contMDiffAt (m := m) p (ne_zero_of_mem_unit_sphere q)
      have hF : MDifferentiableAt (𝓡 m) I f (sphereNormalize p q.val) := by
        rw [sphereNormalize_of_mem]
        exact hf.mdifferentiableAt (by simp)
      rw [mfderiv_comp q.val hF (hNorm.mdifferentiableAt (by simp)), sphereNormalize_of_mem]
      rfl
    have hEq (q : sphere (0 : A) 1) : G ((tangentMap 𝓘(ℝ, A) I h (v q)).proj) (tangentMap 𝓘(ℝ, A) I h (v q)).2 =
        L q (b j) := by
      change G (f (sphereNormalize p q.val)) (mfderiv 𝓘(ℝ, A) I h q.val (b j)) = _
      rw [hD, sphereNormalize_of_mem]
      rfl
    rw [continuous_iff_continuousAt]
    intro q
    have hNorm := sphereNormalize_contMDiffAt (m := m) p (ne_zero_of_mem_unit_sphere q)
    have hH : ContMDiffAt 𝓘(ℝ, A) I ∞ h q.val := hf.contMDiffAt.comp q.val hNorm
    have hT : ContinuousAt (tangentMap 𝓘(ℝ, A) I h) (v q) :=
      (show ContMDiffAt 𝓘(ℝ, A) I ∞ h (v q).proj from hH).continuousAt_tangentMap (by simp)
    apply (hG.continuousAt.comp (hT.comp hv.continuousAt)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun x => (hEq x).symm)
  have h : Continuous (fun q : sphere (0 : A) 1 => Ψ (fun j => L q (b j))) :=
    Ψ.continuous_of_finiteDimensional.comp (continuous_pi hColumn)
  have hEq (q : sphere (0 : A) 1) : L q = Ψ (fun j => L q (b j)) := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro j
    symm
    exact b.constr_basis ℝ _ _
  simpa only [← hEq] using h

omit [IsManifold I ∞ W] [FiniteDimensional ℝ F] in
/-- At an immersion the radial line is the exact kernel of the
projected sphere differential. -/
theorem sphereProjectedDifferential_ker
    {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {m : ℕ} [Fact (Module.finrank ℝ A = m + 1)]
    (p : sphere (0 : A) 1) (f : sphere (0 : A) 1 → W) (G : ∀ w : W, TangentSpace I w →ₗ[ℝ] F) (q : sphere (0 : A) 1)
    (hG : Injective (G (f q))) (hf : Injective (mfderiv (𝓡 m) I f q)) :
    (sphereProjectedDifferential (m := m) p f G q).toLinearMap.ker = (ℝ ∙ q.val) := by
  rw [← sphereTangentRetraction_ker (m := m) p q]
  ext v
  change G (f q) (mfderiv (𝓡 m) I f q (sphereTangentRetraction p q v)) = 0 ↔
    sphereTangentRetraction p q v = 0
  rw [← (G (f q)).map_zero, hG.eq_iff, ← (mfderiv (𝓡 m) I f q).map_zero, hf.eq_iff]

omit [IsManifold I ∞ W] [FiniteDimensional ℝ F] in
/-- The projected derivative has the range of the actual sphere
tangent space in the ambient tangent model. -/
theorem sphereProjectedDifferential_range
    {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {m : ℕ} [Fact (Module.finrank ℝ A = m + 1)]
    (p : sphere (0 : A) 1) (f : sphere (0 : A) 1 → W) (G : ∀ w : W, TangentSpace I w →ₗ[ℝ] F) (q : sphere (0 : A) 1) :
    (sphereProjectedDifferential (m := m) p f G q).toLinearMap.range =
      ((mfderiv (𝓡 m) I f q).toLinearMap.range).map (G (f q)) := by
  have h := LinearMap.range_eq_top.mpr (sphereTangentRetraction_surjective (m := m) p q)
  change ((G (f q)).comp ((mfderiv (𝓡 m) I f q).toLinearMap.comp
    (sphereTangentRetraction (m := m) p q).toLinearMap)).range = _
  rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ h]


/-- Read the differential of a sphere in a fiberwise linear model
of the ambient tangent bundle. The radial component of the source
is first removed. -/
def sphereImmersionProjectedDifferential (p : S) (f : S → W)
    (G : ∀ w : W, TangentSpace I w →ₗ[ℝ] F) (q : S) : D →L[ℝ] F :=
  sphereProjectedDifferential (m := 2) p f G q

set_option maxHeartbeats 4600000 in
/-- In a continuous ambient tangent model the projected differential
varies continuously in the operator norm. -/
theorem continuous_sphereImmersionProjectedDifferential
    (p : S) {f : S → W} (hf : ContMDiff (𝓡 2) I ∞ f)
    (G : ∀ w : W, TangentSpace I w →ₗ[ℝ] F)
    (hG : Continuous (fun v : TangentBundle I W => G v.proj v.2)) :
    Continuous (sphereImmersionProjectedDifferential p f G) :=
  continuous_sphereProjectedDifferential (m := 2) p hf G hG

omit [IsManifold I ∞ W] [FiniteDimensional ℝ F] in
/-- At an immersion the radial line is the exact kernel of the
projected sphere differential. -/
theorem sphereImmersionProjectedDifferential_ker
    (p : S) (f : S → W) (G : ∀ w : W, TangentSpace I w →ₗ[ℝ] F) (q : S)
    (hG : Injective (G (f q))) (hf : Injective (mfderiv (𝓡 2) I f q)) :
    (sphereImmersionProjectedDifferential p f G q).toLinearMap.ker = (ℝ ∙ q.val) :=
  sphereProjectedDifferential_ker (m := 2) p f G q hG hf

omit [IsManifold I ∞ W] [FiniteDimensional ℝ F] in
/-- The projected derivative has the range of the actual sphere
tangent space in the ambient tangent model. -/
theorem sphereImmersionProjectedDifferential_range
    (p : S) (f : S → W) (G : ∀ w : W, TangentSpace I w →ₗ[ℝ] F) (q : S) :
    (sphereImmersionProjectedDifferential p f G q).toLinearMap.range =
      ((mfderiv (𝓡 2) I f q).toLinearMap.range).map (G (f q)) :=
  sphereProjectedDifferential_range (m := 2) p f G q

/-- A smooth immersed sphere with a framed ambient tangent
projection has a continuously framed projected normal bundle. -/
theorem sphereImmersion_has_projected_normal_frame
    {r : ℕ} (hr : 3 ≤ r) (p : S) {f : S → W} (hf : ContMDiff (𝓡 2) I ∞ f)
    (hImm : ∀ q, Injective (mfderiv (𝓡 2) I f q))
    (G : ∀ w : W, TangentSpace I w →ₗ[ℝ] F)
    (hG : Continuous (fun v : TangentBundle I W => G v.proj v.2))
    (hInj : ∀ w, Injective (G w))
    (u : C(CpxSphere, S))
    (frame : C(CpxSphere, Fin (r + 2) → F)) (hFrame : ∀ z, Orthonormal ℝ (frame z))
    (hSpan : ∀ z, Submodule.span ℝ (range (frame z)) = (G (f (u z))).range) :
    ∃ n : C(CpxSphere, Fin r → F), (∀ z, Orthonormal ℝ (n z)) ∧
      ∀ z, Submodule.span ℝ (range (n z)) =
        (G (f (u z))).range ⊓ (((mfderiv (𝓡 2) I f (u z)).toLinearMap.range).map (G (f (u z))))ᗮ := by
  let A : C(CpxSphere, D →L[ℝ] F) :=
    ⟨fun z => sphereImmersionProjectedDifferential p f G (u z),
      (continuous_sphereImmersionProjectedDifferential p hf G hG).comp u.continuous⟩
  have hKer (z : CpxSphere) : (A z).toLinearMap.ker = (ℝ ∙ (u z).val) :=
    sphereImmersionProjectedDifferential_ker p f G (u z) (hInj _) (hImm _)
  have hRange (z : CpxSphere) : (A z).toLinearMap.range ≤ Submodule.span ℝ (range (frame z)) := by
    rw [hSpan]
    rintro _ ⟨v, rfl⟩
    exact ⟨mfderiv (𝓡 2) I f (u z) (sphereTangentRetraction p (u z) v), rfl⟩
  obtain ⟨n, hn, hNSpan⟩ := onePointComplex_sphere_differential_normal_has_frame hr frame hFrame u A hKer hRange
  refine ⟨n, hn, fun z => ?_⟩
  have h := hNSpan z
  rw [h, hSpan]
  exact congrArg (fun V : Submodule ℝ F => (G (f (u z))).range ⊓ Vᗮ)
    (sphereImmersionProjectedDifferential_range p f G (u z))

end

end Uniruledness.AbelianCover
