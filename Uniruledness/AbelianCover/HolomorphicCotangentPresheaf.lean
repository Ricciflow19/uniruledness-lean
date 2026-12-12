import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Uniruledness.AbelianCover.HolomorphicAtlasDeRhamTwo

/-!
# Holomorphic cotangent sections in a complex atlas
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite Set TopologicalSpace
open scoped Topology

universe u

noncomputable section

variable {M V I : Type u} [TopologicalSpace M]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  (c : I → OpenPartialHomeomorph M V)

private abbrev Covector := V →L[ℂ] ℂ

/-- The part of an open set visible in the model space of a chart. -/
def cotangentChartDomain (U : Opens M) (i : I) : Set V :=
  (c i).target ∩ (c i).symm ⁻¹' (U : Set M)

omit [NormedSpace ℂ V] in
theorem cotangentChartDomain_mono {U W : Opens M} (h : U ≤ W) (i : I) :
    cotangentChartDomain c U i ⊆ cotangentChartDomain c W i := fun _ hx => ⟨hx.1, h hx.2⟩

omit [NormedSpace ℂ V] in
theorem cotangentChartDomain_open (U : Opens M) (i : I) :
    IsOpen (cotangentChartDomain c U i) := by
  exact (c i).symm.continuousOn.isOpen_inter_preimage (c i).open_target U.isOpen

private abbrev Coefficients (U : Opens M) := ∀ i : I, cotangentChartDomain c U i → Covector (V := V)

private def zeroExtension (U : Opens M) (ω : Coefficients c U) (i : I) (x : V) : Covector (V := V) := by
  classical
  exact if h : x ∈ cotangentChartDomain c U i then ω i ⟨x, h⟩ else 0

private theorem zeroExtension_apply (U : Opens M) (ω : Coefficients c U) (i : I)
    (x : V) (hx : x ∈ cotangentChartDomain c U i) : zeroExtension c U ω i x = ω i ⟨x, hx⟩ :=
  dite_eq_left hx

omit [NormedSpace ℂ V] in
private theorem overlap_mem (U : Opens M) (i j : I) (x : V)
    (hx : x ∈ cotangentChartDomain c U i) (hj : (c i).symm x ∈ (c j).source) :
    c j ((c i).symm x) ∈ cotangentChartDomain c U j := by
  refine ⟨(c j).map_source hj, ?_⟩
  change (c j).symm (c j ((c i).symm x)) ∈ U
  rw [(c j).left_inv hj]
  exact hx.2

private theorem zeroExtension_add (U : Opens M) (ω η : Coefficients c U) (i : I) :
    zeroExtension c U (ω + η) i = zeroExtension c U ω i + zeroExtension c U η i := by
  funext x
  classical
  by_cases h : x ∈ cotangentChartDomain c U i
  · simp [zeroExtension, h]
  · simp [zeroExtension, h]

private theorem zeroExtension_smul (U : Opens M) (a : ℂ) (ω : Coefficients c U) (i : I) :
    zeroExtension c U (a • ω) i = a • zeroExtension c U ω i := by
  funext x
  classical
  by_cases h : x ∈ cotangentChartDomain c U i
  · simp [zeroExtension, h]
  · change zeroExtension c U (a • ω) i x = a • zeroExtension c U ω i x
    simp only [zeroExtension, dite_eq_right h]
    ext y
    change (0 : ℂ) = a * 0
    rw [mul_zero]

/-- Compatible holomorphic covectors on an open set. Coefficients are
stored only on the portion of each chart that belongs to the open set. -/
def holomorphicCotangentSections (U : Opens M) : Submodule ℂ (Coefficients c U) where
  carrier := {ω |
    (∀ i, DifferentiableOn ℂ (zeroExtension c U ω i) (cotangentChartDomain c U i)) ∧
      ∀ i j x (hx : x ∈ cotangentChartDomain c U i) (hj : (c i).symm x ∈ (c j).source),
        ω i ⟨x, hx⟩ =
          (ω j ⟨c j ((c i).symm x), overlap_mem c U i j x hx hj⟩).comp
            (fderiv ℂ ((c i).symm.trans (c j)) x)}
  zero_mem' := by
    refine ⟨fun i => ?_, fun i j x hx hj => ?_⟩
    · have h : zeroExtension c U 0 i = 0 := by
        funext x
        classical
        by_cases hx : x ∈ cotangentChartDomain c U i <;> simp [zeroExtension, hx]
      rw [h]
      exact differentiableOn_const (c := (0 : V →L[ℂ] ℂ))
    · exact (ContinuousLinearMap.zero_comp _).symm
  add_mem' := by
    intro ω η hω hη
    refine ⟨fun i => ?_, fun i j x hx hj => ?_⟩
    · rw [zeroExtension_add]
      exact (hω.1 i).add (hη.1 i)
    · change ω i ⟨x, hx⟩ + η i ⟨x, hx⟩ = _
      rw [hω.2 i j x hx hj, hη.2 i j x hx hj]
      rfl
  smul_mem' := by
    intro a ω hω
    refine ⟨fun i => ?_, fun i j x hx hj => ?_⟩
    · rw [zeroExtension_smul]
      exact (hω.1 i).const_smul a
    · change a • ω i ⟨x, hx⟩ = _
      rw [hω.2 i j x hx hj]
      rfl


/-- Chart coefficients of a holomorphic cotangent section, extended
by zero outside the part of the chart in its open set. -/
def holomorphicCotangentCoordinates (U : Opens M) (b : holomorphicCotangentSections c U)
    (i : I) : V → V →L[ℂ] ℂ :=
  zeroExtension c U b.val i

theorem holomorphicCotangentCoordinates_apply (U : Opens M) (b : holomorphicCotangentSections c U)
    (i : I) (x : V) (hx : x ∈ cotangentChartDomain c U i) :
    holomorphicCotangentCoordinates c U b i x = b.val i ⟨x, hx⟩ :=
  zeroExtension_apply c U b.val i x hx

theorem holomorphicCotangentCoordinates_differentiableOn
    (U : Opens M) (b : holomorphicCotangentSections c U) (i : I) :
    DifferentiableOn ℂ (holomorphicCotangentCoordinates c U b i) (cotangentChartDomain c U i) :=
  b.property.1 i

theorem holomorphicCotangentCoordinates_chartChange
    (U : Opens M) (b : holomorphicCotangentSections c U) (i j : I) (x : V)
    (hx : x ∈ cotangentChartDomain c U i) (hj : (c i).symm x ∈ (c j).source) :
    holomorphicCotangentCoordinates c U b i x =
      (holomorphicCotangentCoordinates c U b j (c j ((c i).symm x))).comp
        (fderiv ℂ ((c i).symm.trans (c j)) x) := by
  rw [holomorphicCotangentCoordinates_apply c U b i x hx,
    holomorphicCotangentCoordinates_apply c U b j _ (overlap_mem c U i j x hx hj)]
  exact b.property.2 i j x hx hj

/-- A compatible family of holomorphic chart covectors gives a cotangent section. -/
def holomorphicCotangentSectionOfCoefficients (U : Opens M) (ω : I → V → V →L[ℂ] ℂ)
    (hω : ∀ i, DifferentiableOn ℂ (ω i) (cotangentChartDomain c U i))
    (hCompat : ∀ i j x, x ∈ cotangentChartDomain c U i → (c i).symm x ∈ (c j).source →
      ω i x = (ω j (c j ((c i).symm x))).comp (fderiv ℂ ((c i).symm.trans (c j)) x)) :
    holomorphicCotangentSections c U :=
  let v : Coefficients c U := fun i x => ω i x.val
  ⟨v, ⟨fun i => (hω i).congr (fun x hx => zeroExtension_apply c U v i x hx),
    fun i j x hx hj => hCompat i j x hx hj⟩⟩


/-- Multiplication by compatible holomorphic scalar functions preserves
holomorphic cotangent sections. -/
def holomorphicCotangentSection_smul (U : Opens M) (f : I → V → ℂ)
    (hf : ∀ i, DifferentiableOn ℂ (f i) (cotangentChartDomain c U i))
    (hCompat : ∀ i j x, x ∈ cotangentChartDomain c U i → (c i).symm x ∈ (c j).source →
      f i x = f j (c j ((c i).symm x)))
    (ω : holomorphicCotangentSections c U) : holomorphicCotangentSections c U := by
  let v : Coefficients c U := fun i x => f i x.val • ω.val i x
  refine ⟨v, ⟨?_, ?_⟩⟩
  · intro i
    apply ((hf i).smul (ω.property.1 i)).congr
    intro x hx
    change zeroExtension c U v i x = f i x • zeroExtension c U ω.val i x
    rw [zeroExtension_apply c U v i x hx, zeroExtension_apply c U ω.val i x hx]
  · intro i j x hx hj
    change f i x • ω.val i ⟨x, hx⟩ =
      (f j (c j ((c i).symm x)) •
        ω.val j ⟨c j ((c i).symm x), overlap_mem c U i j x hx hj⟩).comp
        (fderiv ℂ ((c i).symm.trans (c j)) x)
    rw [hCompat i j x hx hj, ω.property.2 i j x hx hj]
    rfl

/-- Restriction of holomorphic covectors to a smaller open set. -/
def holomorphicCotangentRestrict {U W : Opens M} (h : U ≤ W) :
    holomorphicCotangentSections c W →ₗ[ℂ] holomorphicCotangentSections c U where
  toFun ω :=
    let r : Coefficients c U := fun i x => ω.val i ⟨x.val, cotangentChartDomain_mono c h i x.property⟩
    ⟨r, by
      refine ⟨fun i => ?_, fun i j x hx hj => ?_⟩
      · apply ((ω.property.1 i).mono (cotangentChartDomain_mono c h i)).congr
        intro x hx
        rw [zeroExtension_apply c U r i x hx,
          zeroExtension_apply c W ω.val i x (cotangentChartDomain_mono c h i hx)]
      · exact ω.property.2 i j x (cotangentChartDomain_mono c h i hx) hj⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The analytic cotangent presheaf on the complex point space. -/
def holomorphicCotangentPresheaf : (Opens M)ᵒᵖ ⥤ ModuleCat ℂ where
  obj U := ModuleCat.of ℂ (holomorphicCotangentSections c (unop U))
  map f := ModuleCat.ofHom (holomorphicCotangentRestrict c (leOfHom f.unop))
  map_id _ := rfl
  map_comp _ _ := rfl


set_option maxHeartbeats 5300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Local holomorphic covectors glue uniquely when they agree on overlaps. -/
theorem holomorphicCotangentPresheaf_isSheaf :
    TopCat.Presheaf.IsSheaf (X := TopCat.of M) (holomorphicCotangentPresheaf c) := by
  classical
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro J U sf hCompat
  let S := iSup U
  let w (a : J) : holomorphicCotangentSections c (U a) := sf a
  have hCover (i : I) (x : cotangentChartDomain c S i) :
      ∃ a : J, x.val ∈ cotangentChartDomain c (U a) i := by
    have hm : (c i).symm x.val ∈ (iSup U) := x.property.2
    rw [Opens.mem_iSup] at hm
    obtain ⟨a, ha⟩ := hm
    exact ⟨a, ⟨x.property.1, ha⟩⟩
  have hAgree (a b : J) (i : I) (x : V)
      (ha : x ∈ cotangentChartDomain c (U a) i) (hb : x ∈ cotangentChartDomain c (U b) i) :
      (w a).val i ⟨x, ha⟩ = (w b).val i ⟨x, hb⟩ := by
    have h : holomorphicCotangentRestrict c (inf_le_left : U a ⊓ U b ≤ U a) (w a) =
        holomorphicCotangentRestrict c (inf_le_right : U a ⊓ U b ≤ U b) (w b) := hCompat a b
    have hx : x ∈ cotangentChartDomain c (U a ⊓ U b) i := ⟨ha.1, ha.2, hb.2⟩
    exact congrArg (fun q : holomorphicCotangentSections c (U a ⊓ U b) => q.val i ⟨x, hx⟩) h
  let v (i : I) (x : cotangentChartDomain c S i) : Covector (V := V) :=
    (w (hCover i x).choose).val i ⟨x.val, (hCover i x).choose_spec⟩
  have hLocal (i : I) (x : V) (a : J) (ha : x ∈ cotangentChartDomain c (U a) i) :
      v i ⟨x, cotangentChartDomain_mono c (le_iSup U a) i ha⟩ = (w a).val i ⟨x, ha⟩ := by
    let x' : cotangentChartDomain c S i := ⟨x, cotangentChartDomain_mono c (le_iSup U a) i ha⟩
    exact hAgree (hCover i x').choose a i x (hCover i x').choose_spec ha
  have hv : v ∈ holomorphicCotangentSections c S := by
    refine ⟨?_, ?_⟩
    · intro i x hx
      let x' : cotangentChartDomain c S i := ⟨x, hx⟩
      let a := (hCover i x').choose
      have ha : x ∈ cotangentChartDomain c (U a) i := (hCover i x').choose_spec
      have hd := ((w a).property.1 i x ha).differentiableAt
        ((cotangentChartDomain_open c (U a) i).mem_nhds ha)
      have he : zeroExtension c S v i =ᶠ[𝓝 x] zeroExtension c (U a) (w a).val i := by
        filter_upwards [(cotangentChartDomain_open c (U a) i).eventually_mem ha] with y hy
        rw [zeroExtension_apply c S v i y (cotangentChartDomain_mono c (le_iSup U a) i hy),
          zeroExtension_apply c (U a) (w a).val i y hy]
        exact hLocal i y a hy
      exact (hd.congr_of_eventuallyEq he).differentiableWithinAt
    · intro i j x hx hj
      let x' : cotangentChartDomain c S i := ⟨x, hx⟩
      let a := (hCover i x').choose
      have ha : x ∈ cotangentChartDomain c (U a) i := (hCover i x').choose_spec
      let y := c j ((c i).symm x)
      have hy : y ∈ cotangentChartDomain c (U a) j := overlap_mem c (U a) i j x ha hj
      rw [hLocal i x a ha, hLocal j y a hy]
      exact (w a).property.2 i j x ha hj
  let S₀ : holomorphicCotangentSections c S := ⟨v, hv⟩
  have hGluing (a : J) : holomorphicCotangentRestrict c (le_iSup U a) S₀ = w a := by
    apply Subtype.ext
    funext i x
    exact hLocal i x.val a x.property
  refine ⟨S₀, hGluing, ?_⟩
  intro S₁ h₁
  apply Subtype.ext
  funext i x
  let a := (hCover i x).choose
  let xa : cotangentChartDomain c (U a) i := ⟨x.val, (hCover i x).choose_spec⟩
  have hh : holomorphicCotangentRestrict c (le_iSup U a) S₁ =
      holomorphicCotangentRestrict c (le_iSup U a) S₀ := (h₁ a).trans (hGluing a).symm
  exact congrArg (fun q : holomorphicCotangentSections c (U a) => q.val i xa) hh

/-- The analytic cotangent sheaf with its usual chart transformations. -/
def holomorphicCotangentSheaf : TopCat.Sheaf (ModuleCat ℂ) (TopCat.of M) :=
  ⟨holomorphicCotangentPresheaf c, holomorphicCotangentPresheaf_isSheaf c⟩

end

end Uniruledness.AbelianCover
