import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! Polar coordinates on the actual punctured disk and sphere. -/

namespace Uniruledness.AbelianCover

open Metric Set
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev Sphere := sphere (0 : E) 1

open Classical in
private def normalizedSpherePoint (p₀ : Sphere (E := E)) (x : E) : Sphere (E := E) :=
  if hx : x = 0 then p₀ else
    ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)), inv_mul_cancel₀]
      exact (norm_pos_iff.mpr hx).ne')⟩

private theorem normalizedSpherePoint_of_ne (p₀ : Sphere (E := E)) {x : E} (hx : x ≠ 0) :
    (normalizedSpherePoint p₀ x : E) = ‖x‖⁻¹ • x := by
  simp [normalizedSpherePoint, hx]

/-- The logarithmic polar homeomorphism between a cylinder over the
actual unit sphere and the punctured ambient space. -/
def logarithmicPolarHomeomorph (p₀ : Sphere (E := E)) : OpenPartialHomeomorph (ℝ × Sphere (E := E)) E where
  toFun p := Real.exp p.1 • (p.2 : E)
  invFun x := (Real.log ‖x‖, normalizedSpherePoint p₀ x)
  source := univ
  target := {0}ᶜ
  map_source' := by
    rintro ⟨t, p⟩ _
    have hp : (p : E) ≠ 0 := by
      intro h
      have hNorm := norm_eq_of_mem_sphere p
      rw [h, norm_zero] at hNorm
      norm_num at hNorm
    simp [(Real.exp_pos t).ne', hp]
  map_target' := by simp
  left_inv' := by
    rintro ⟨t, p⟩ _
    have hNorm : ‖Real.exp t • (p : E)‖ = Real.exp t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t), norm_eq_of_mem_sphere p, mul_one]
    have hNe : Real.exp t • (p : E) ≠ 0 := by
      apply norm_pos_iff.mp
      rw [hNorm]
      exact Real.exp_pos t
    refine Prod.ext (by rw [hNorm, Real.log_exp]) (Subtype.ext ?_)
    rw [normalizedSpherePoint_of_ne p₀ hNe, hNorm, smul_smul, inv_mul_cancel₀ (Real.exp_pos t).ne', one_smul]
  right_inv' := by
    intro x hx
    have hx₀ : x ≠ 0 := by simpa using hx
    change Real.exp (Real.log ‖x‖) • (normalizedSpherePoint p₀ x : E) = x
    rw [normalizedSpherePoint_of_ne p₀ hx₀, Real.exp_log (norm_pos_iff.mpr hx₀), smul_smul,
      mul_inv_cancel₀ (norm_pos_iff.mpr hx₀).ne', one_smul]
  open_source := isOpen_univ
  open_target := isOpen_compl_singleton
  continuousOn_toFun :=
    ((Real.continuous_exp.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)).continuousOn
  continuousOn_invFun := by
    have hNorm (x : E) (hx : x ∈ ({0}ᶜ : Set E)) : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa using hx)
    have hR : ContinuousOn (fun x : E => Real.log ‖x‖) ({0}ᶜ : Set E) :=
      continuous_norm.continuousOn.log hNorm
    have hS : ContinuousOn (fun x : E => ‖x‖⁻¹ • x) ({0}ᶜ : Set E) :=
      (continuous_norm.continuousOn.inv₀ hNorm).smul continuousOn_id
    have hSphere : ContinuousOn (normalizedSpherePoint p₀) ({0}ᶜ : Set E) := by
      apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      exact hS.congr fun x hx => normalizedSpherePoint_of_ne p₀ (by simpa using hx)
    exact hR.prodMk hSphere

@[simp] theorem logarithmicPolarHomeomorph_source (p₀ : Sphere (E := E)) :
    (logarithmicPolarHomeomorph p₀).source = univ := rfl

@[simp] theorem logarithmicPolarHomeomorph_target (p₀ : Sphere (E := E)) :
    (logarithmicPolarHomeomorph p₀).target = {0}ᶜ := rfl

theorem norm_logarithmicPolarHomeomorph (p₀ : Sphere (E := E)) (t : ℝ) (p : Sphere (E := E)) :
    ‖logarithmicPolarHomeomorph p₀ (t, p)‖ = Real.exp t := by
  change ‖Real.exp t • (p : E)‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t), norm_eq_of_mem_sphere p, mul_one]

/-- A logarithmic radial interval corresponds exactly to the
Euclidean annulus between its endpoint radii. -/
theorem logarithmicPolarHomeomorph_image_annulus (p₀ : Sphere (E := E)) (a b : ℝ) :
    (logarithmicPolarHomeomorph p₀) '' (Ioo a b ×ˢ (univ : Set (Sphere (E := E)))) =
      {x : E | ‖x‖ ∈ Ioo (Real.exp a) (Real.exp b)} := by
  let e := logarithmicPolarHomeomorph p₀
  ext x
  constructor
  · rintro ⟨⟨t, p⟩, hp, rfl⟩
    change ‖e (t, p)‖ ∈ Ioo (Real.exp a) (Real.exp b)
    rw [show ‖e (t, p)‖ = Real.exp t from norm_logarithmicPolarHomeomorph p₀ t p]
    exact ⟨Real.exp_lt_exp.mpr hp.1.1, Real.exp_lt_exp.mpr hp.1.2⟩
  · intro hx
    have hx₀ : 0 < ‖x‖ := (Real.exp_pos a).trans hx.1
    have hxT : x ∈ e.target := by
      change x ∈ ({0}ᶜ : Set E)
      simpa using (norm_pos_iff.mp hx₀)
    refine ⟨e.symm x, ⟨?_, Set.mem_univ _⟩, e.right_inv hxT⟩
    change Real.log ‖x‖ ∈ Ioo a b
    exact ⟨(Real.lt_log_iff_exp_lt hx₀).mpr hx.1, (Real.log_lt_iff_lt_exp hx₀).mpr hx.2⟩

/-- Restrict the polar homeomorphism to an open radial strip. -/
def logarithmicPolarAnnulus (p₀ : Sphere (E := E)) (a b : ℝ) :=
  (logarithmicPolarHomeomorph p₀).restrOpen (Ioo a b ×ˢ (univ : Set (Sphere (E := E)))) (isOpen_Ioo.prod isOpen_univ)

@[simp] theorem logarithmicPolarAnnulus_source (p₀ : Sphere (E := E)) (a b : ℝ) :
    (logarithmicPolarAnnulus p₀ a b).source = Ioo a b ×ˢ univ := by
  rw [logarithmicPolarAnnulus, OpenPartialHomeomorph.restrOpen_source, logarithmicPolarHomeomorph_source, univ_inter]

@[simp] theorem logarithmicPolarAnnulus_target (p₀ : Sphere (E := E)) (a b : ℝ) :
    (logarithmicPolarAnnulus p₀ a b).target = {x : E | ‖x‖ ∈ Ioo (Real.exp a) (Real.exp b)} := by
  rw [← (logarithmicPolarAnnulus p₀ a b).image_source_eq_target, logarithmicPolarAnnulus_source]
  exact logarithmicPolarHomeomorph_image_annulus p₀ a b

section Smooth

variable [FiniteDimensional ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

omit [FiniteDimensional ℝ E] in
/-- Logarithmic polar coordinates are smooth on the native product of
the radial line and sphere. -/
theorem logarithmicPolarHomeomorph_contMDiff (p₀ : Sphere (E := E)) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) 𝓘(ℝ, E) ∞ (logarithmicPolarHomeomorph p₀) := by
  change ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) 𝓘(ℝ, E) ∞
    (fun p : ℝ × Sphere (E := E) => Real.exp p.1 • (p.2 : E))
  exact (Real.contDiff_exp.contMDiff.comp contMDiff_fst).smul
    ((contMDiff_coe_sphere (n := n)).comp contMDiff_snd)

private theorem normalizedSpherePoint_contMDiffOn (p₀ : Sphere (E := E)) :
    ContMDiffOn 𝓘(ℝ, E) (𝓡 n) ∞ (normalizedSpherePoint p₀) ({0}ᶜ : Set E) := by
  let h := normalizedSpherePoint p₀
  let S : Set E := {0}ᶜ
  have hC : ContinuousOn h S := (logarithmicPolarHomeomorph p₀).continuousOn_invFun.snd
  have hNorm (x : E) (hx : x ∈ S) : x ≠ 0 := by simpa [S] using hx
  have hD : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x => (h x : E)) S := by
    apply ContDiffOn.contMDiffOn
    intro x hx
    have hN := contDiffAt_norm (n := ∞) ℝ (hNorm x hx)
    have hDiff : ContDiffAt ℝ ∞ (fun y : E => ‖y‖⁻¹ • y) x :=
      (hN.inv (norm_ne_zero_iff.mpr (hNorm x hx))).smul contDiffAt_id
    exact hDiff.contDiffWithinAt.congr (fun y hy => normalizedSpherePoint_of_ne p₀ (hNorm y hy))
      (normalizedSpherePoint_of_ne p₀ (hNorm x hx))
  rw [contMDiffOn_iff_target]
  refine ⟨hC, ?_⟩
  intro p
  let v := -p
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n (ne_zero_of_mem_unit_sphere v)).repr
  have hStereo : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (U ∘ stereoToFun (v : E)) {x | ⟪(v : E), x⟫_ℝ ≠ 1} :=
    (U.contDiff.comp_contDiffOn contDiffOn_stereoToFun).contMDiffOn
  have hMaps : MapsTo (fun x => (h x : E)) (S ∩ h ⁻¹' (extChartAt (𝓡 n) p).source)
      {x | ⟪(v : E), x⟫_ℝ ≠ 1} := by
    intro x hx
    have hx' : h x ∈ (extChartAt (𝓡 n) p).source := hx.2
    have hSource : h x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source := by
      simpa only [extChartAt_source] using hx'
    have hNe : h x ≠ v := by
      change h x ∈ (stereographic' n v).source at hSource
      simpa only [stereographic'_source, mem_compl_iff, mem_singleton_iff] using hSource
    exact fun hEq => hNe ((sphere_ext_iff (h x) v).mpr (by rwa [real_inner_comm]))
  exact hStereo.comp (hD.mono inter_subset_left) hMaps

/-- On the punctured space, the inverse polar coordinates are smooth
as a map into the native cylinder manifold. -/
theorem logarithmicPolarHomeomorph_symm_contMDiffOn (p₀ : Sphere (E := E)) :
    ContMDiffOn 𝓘(ℝ, E) ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ∞ (logarithmicPolarHomeomorph p₀).symm
      (logarithmicPolarHomeomorph p₀).target := by
  have hLog : ContDiffOn ℝ ∞ (fun x : E => Real.log ‖x‖) ({0}ᶜ : Set E) := by
    intro x hx
    have hNe : x ≠ 0 := by simpa using hx
    exact ((Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hNe)).comp x (contDiffAt_norm ℝ hNe)).contDiffWithinAt
  exact hLog.contMDiffOn.prodMk (normalizedSpherePoint_contMDiffOn (n := n) p₀)

end Smooth

end

end Uniruledness.AbelianCover
