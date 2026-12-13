import Mathlib.Algebra.Category.Ring.Limits
import Uniruledness.AbelianCover.HolomorphicCotangentPresheaf

/-!
# The sheaf of holomorphic functions on a complex atlas
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite TopologicalSpace
open scoped Topology

noncomputable section

variable {M I : Type} [TopologicalSpace M] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℂ V]
variable (c : I → OpenPartialHomeomorph M V)

private def chartFunction (U : Opens M) (f : U → ℂ) (i : I) (x : V) : ℂ := by
  classical
  exact if hx : x ∈ cotangentChartDomain c U i then f ⟨(c i).symm x, hx.2⟩ else 0

private theorem chartFunction_apply {U : Opens M} (f : U → ℂ) (i : I) (x : V)
    (hx : x ∈ cotangentChartDomain c U i) :
    chartFunction c U f i x = f ⟨(c i).symm x, hx.2⟩ := by
  classical
  exact dite_eq_left hx

set_option backward.isDefEq.respectTransparency false in
/-- Holomorphic functions on an open set, equipped with their
pointwise complex algebra structure. -/
def holomorphicFunctions (U : Opens M) : Subalgebra ℂ (U → ℂ) where
  carrier := {f | ∀ i, DifferentiableOn ℂ (chartFunction c U f i) (cotangentChartDomain c U i)}
  mul_mem' := by
    intro f g hf hg i
    apply ((hf i).mul (hg i)).congr
    intro x hx
    simp only [Pi.mul_apply]
    rw [chartFunction_apply c (f * g) i x hx, chartFunction_apply c f i x hx, chartFunction_apply c g i x hx]
    rfl
  add_mem' := by
    intro f g hf hg i
    apply ((hf i).add (hg i)).congr
    intro x hx
    simp only [Pi.add_apply]
    rw [chartFunction_apply c (f + g) i x hx, chartFunction_apply c f i x hx, chartFunction_apply c g i x hx]
    rfl
  zero_mem' := by
    intro i
    apply (differentiableOn_const (c := (0 : ℂ))).congr
    exact fun x hx => chartFunction_apply c 0 i x hx
  one_mem' := by
    intro i
    apply (differentiableOn_const (c := (1 : ℂ))).congr
    exact fun x hx => chartFunction_apply c 1 i x hx
  algebraMap_mem' a := by
    intro i
    apply (differentiableOn_const (c := a)).congr
    exact fun x hx => chartFunction_apply c (algebraMap ℂ (U → ℂ) a) i x hx

/-- Restriction of holomorphic functions to a smaller open set is a
homomorphism of complex algebras. -/
def holomorphicFunctionsRestrict {U W : Opens M} (h : U ≤ W) :
    holomorphicFunctions c W →ₐ[ℂ] holomorphicFunctions c U where
  toFun f := ⟨fun x => f.val ⟨x.val, h x.property⟩, by
    intro i
    apply ((f.property i).mono (cotangentChartDomain_mono c h i)).congr
    intro x hx
    rw [chartFunction_apply c _ i x hx,
      chartFunction_apply c _ i x (cotangentChartDomain_mono c h i hx)]⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- The complex algebra of holomorphic functions on open sets,
regarded as a presheaf of commutative rings. -/
def holomorphicFunctionRingPresheaf : (Opens M)ᵒᵖ ⥤ CommRingCat where
  obj U := CommRingCat.of (holomorphicFunctions c (unop U))
  map f := CommRingCat.ofHom (holomorphicFunctionsRestrict c (leOfHom f.unop)).toRingHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The complex vector spaces of holomorphic functions on open sets. -/
def holomorphicFunctionModulePresheaf : (Opens M)ᵒᵖ ⥤ ModuleCat ℂ where
  obj U := ModuleCat.of ℂ (holomorphicFunctions c (unop U))
  map f := ModuleCat.ofHom (holomorphicFunctionsRestrict c (leOfHom f.unop)).toLinearMap
  map_id _ := rfl
  map_comp _ _ := rfl

set_option maxHeartbeats 5200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem holomorphicFunction_existsUnique_gluing {J : Type} (U : J → Opens M)
    (s : ∀ j, holomorphicFunctions c (U j))
    (hS : ∀ i j,
      holomorphicFunctionsRestrict c (show U i ⊓ U j ≤ U i from inf_le_left) (s i) =
        holomorphicFunctionsRestrict c (show U i ⊓ U j ≤ U j from inf_le_right) (s j)) :
    ∃! f : holomorphicFunctions c (iSup U),
      ∀ j, holomorphicFunctionsRestrict c (le_iSup U j) f = s j := by
  classical
  let W := iSup U
  have hCover (x : W) : ∃ j, x.val ∈ U j := Opens.mem_iSup.mp x.property
  have hAgree (i j : J) (x : M) (hi : x ∈ U i) (hj : x ∈ U j) :
      (s i).val ⟨x, hi⟩ = (s j).val ⟨x, hj⟩ :=
    congrArg (fun f : holomorphicFunctions c (U i ⊓ U j) => f.val ⟨x, hi, hj⟩) (hS i j)
  let f (x : W) := (s (hCover x).choose).val ⟨x.val, (hCover x).choose_spec⟩
  have hLocal (j : J) (x : M) (hx : x ∈ U j) :
      f ⟨x, (le_iSup U j) hx⟩ = (s j).val ⟨x, hx⟩ :=
    hAgree (hCover ⟨x, (le_iSup U j) hx⟩).choose j x (hCover ⟨x, (le_iSup U j) hx⟩).choose_spec hx
  have hf : f ∈ holomorphicFunctions c W := by
    intro i x hx
    obtain ⟨j, hj⟩ := hCover ⟨(c i).symm x, hx.2⟩
    have hJ : x ∈ cotangentChartDomain c (U j) i := ⟨hx.1, hj⟩
    have hNear : chartFunction c W f i =ᶠ[𝓝 x] chartFunction c (U j) (s j).val i := by
      filter_upwards [(cotangentChartDomain_open c (U j) i).eventually_mem hJ] with y hy
      rw [chartFunction_apply c f i y (cotangentChartDomain_mono c (le_iSup U j) i hy),
        chartFunction_apply c (s j).val i y hy]
      exact hLocal j ((c i).symm y) hy.2
    have hD := ((s j).property i x hJ).differentiableAt ((cotangentChartDomain_open c (U j) i).mem_nhds hJ)
    exact (hD.congr_of_eventuallyEq hNear).differentiableWithinAt
  let u : holomorphicFunctions c W := ⟨f, hf⟩
  have hu (j : J) : holomorphicFunctionsRestrict c (le_iSup U j) u = s j := by
    apply Subtype.ext
    funext x
    exact hLocal j x.val x.property
  refine ⟨u, hu, ?_⟩
  intro v hv
  apply Subtype.ext
  funext x
  obtain ⟨j, hj⟩ := hCover x
  exact congrArg (fun a : holomorphicFunctions c (U j) => a.val ⟨x.val, hj⟩) ((hv j).trans (hu j).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The open-set algebra of holomorphic functions satisfies the sheaf axiom. -/
def holomorphicFunctionRingSheaf : TopCat.Sheaf CommRingCat (TopCat.of M) :=
  ⟨holomorphicFunctionRingPresheaf c,
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
      (by
        intro J U s h
        exact holomorphicFunction_existsUnique_gluing c U (fun j => s j) (fun i j => h i j))⟩

set_option backward.isDefEq.respectTransparency false in
/-- The analytic structure sheaf regarded as a sheaf of complex vector spaces. -/
def holomorphicFunctionModuleSheaf : TopCat.Sheaf (ModuleCat ℂ) (TopCat.of M) :=
  ⟨holomorphicFunctionModulePresheaf c,
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
      (by
        intro J U s h
        exact holomorphicFunction_existsUnique_gluing c U (fun j => s j) (fun i j => h i j))⟩

/-- For the identity atlas of a complex vector space, a function on an
open set is holomorphic exactly when a representative on the ambient
space is complex differentiable there. -/
theorem mem_holomorphicFunctions_identity_iff (U : Opens V) (f : U → ℂ) (g : V → ℂ)
    (hg : ∀ x : U, g x.val = f x) :
    f ∈ holomorphicFunctions (fun _ : Unit => OpenPartialHomeomorph.refl V) U ↔
      DifferentiableOn ℂ g U := by
  let c₀ (_ : Unit) := OpenPartialHomeomorph.refl V
  have hDom (i : Unit) : cotangentChartDomain c₀ U i = (U : Set V) := by
    change Set.univ ∩ id ⁻¹' (U : Set V) = _
    simp
  have hChart (i : Unit) : Set.EqOn (chartFunction c₀ U f i) g (U : Set V) := by
    intro x hx
    have h : x ∈ cotangentChartDomain c₀ U i := (hDom i).symm ▸ hx
    rw [chartFunction_apply c₀ f i x h]
    exact (hg ⟨x, hx⟩).symm
  constructor
  · intro h
    have hD : DifferentiableOn ℂ (chartFunction c₀ U f ()) (cotangentChartDomain c₀ U ()) := h ()
    rw [hDom] at hD
    exact hD.congr (hChart ()).symm
  · intro h i
    change DifferentiableOn ℂ (chartFunction c₀ U f i) (cotangentChartDomain c₀ U i)
    rw [hDom]
    exact h.congr (hChart i)

end

end Uniruledness.AbelianCover
