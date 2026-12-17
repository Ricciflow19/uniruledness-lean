import Uniruledness.AbelianCover.NormalizationAnalyticFunctionVertexAssembly

/-!
# Vertexwise splitting of the analytic function direct image
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite Set TopologicalSpace TopCat.Presheaf Uniruledness.AppendixA

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev Y := toricComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev c (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose.chart
private abbrev f := normalizationComplexProjectionTopCat
private abbrev P := normalizationAnalyticFunctionDirectImage.obj
private abbrev c₀ (_ : Unit) := OpenPartialHomeomorph.refl V

/-- The inverse image of an open set in the affine coordinates of a vertex. -/
def toricVertexCoordinateOpen (i : MaximalChart) (U : Opens Y) : Opens V :=
  ⟨toricComplexVertexMap i ⁻¹' (U : Set Y), U.isOpen.preimage (toricComplexVertexMap_openEmbedding i).continuous⟩

theorem toricVertexCoordinateOpen_mono (i : MaximalChart) :
    Monotone (toricVertexCoordinateOpen i) := fun _ _ h _ hx => h hx

private abbrev Coeff (i : MaximalChart) (U : Opens Y) :=
  holomorphicFunctions c₀ (toricVertexCoordinateOpen i U)

private def coefficientExtend {i : MaximalChart} {U : Opens Y} (g : Coeff i U) (z : V) : ℂ := by
  classical
  exact if hz : z ∈ toricVertexCoordinateOpen i U then g.val ⟨z, hz⟩ else 0

private theorem coefficientExtend_apply {i : MaximalChart} {U : Opens Y} (g : Coeff i U)
    (z : toricVertexCoordinateOpen i U) : coefficientExtend g z.val = g.val z :=
  dite_eq_left z.property

private theorem coefficientExtend_differentiableOn {i : MaximalChart} {U : Opens Y} (g : Coeff i U) :
    DifferentiableOn ℂ (coefficientExtend g) (toricVertexCoordinateOpen i U) :=
  (mem_holomorphicFunctions_identity_iff _ g.val (coefficientExtend g)
    (coefficientExtend_apply g)).mp g.property

private abbrev Eigenspace {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter) (U : Opens Y) :=
  (normalizationAnalyticFunctionCharacterPresheaf (complexCubeRootParameterOfPrimitive hξ) ξ a).obj (op U)

private theorem vertex_mem {i : MaximalChart} {U : Opens Y} {q : Z} {z : V}
    (hq : normalizationComplexProjection q = toricComplexVertexMap i z) (h : q ∈ f.frameHom U) :
    z ∈ toricVertexCoordinateOpen i U := by
  change toricComplexVertexMap i z ∈ U
  rw [← hq]
  exact h

private theorem vertex_projection_coordinate {i : MaximalChart} {U : Opens Y}
    (hU : U ≤ toricAnalyticVertexOpen i) (q : f.frameHom U) :
    normalizationComplexProjection q.val =
      toricComplexVertexMap i (toricComplexVertexChart i (normalizationComplexProjection q.val)) :=
  ((toricComplexVertexChart i).left_inv (hU q.property)).symm

private abbrev assemble (i : MaximalChart) (a : CoverCharacter)
    (U : Opens Y) (hU : U ≤ toricAnalyticVertexOpen i) (g : Coeff i U) :=
  normalizationAnalyticFunctionVertexAssembly i a U hU (coefficientExtend g) (coefficientExtend_differentiableOn g)

private theorem assemble_eval (i : MaximalChart) (a : CoverCharacter) (U : Opens Y)
    (hU : U ≤ toricAnalyticVertexOpen i) (g : Coeff i U) (z : V) (q : f.frameHom U)
    (hq : normalizationComplexProjection q.val = toricComplexVertexMap i z) :
    (assemble i a U hU g).val q =
      normalizationVertexCharacterFrameValue i z q.val hq a * g.val ⟨z, vertex_mem hq q.property⟩ :=
  (normalizationAnalyticFunctionVertexAssembly_apply i a U hU _ _ z q hq).trans
    (congrArg (normalizationVertexCharacterFrameValue i z q.val hq a * ·)
      (coefficientExtend_apply g ⟨z, vertex_mem hq q.property⟩))

set_option maxHeartbeats 11500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem assemble_eigen {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (i : MaximalChart)
    (a : CoverCharacter) (U : Opens Y) (hU : U ≤ toricAnalyticVertexOpen i) (g : Coeff i U)
    (σ : CoverCharacter) :
    (normalizationAnalyticFunctionCharacterDeck (complexCubeRootParameterOfPrimitive hξ) σ).app
      (op U) (assemble i a U hU g) = cubicDeckWeight ξ a σ • assemble i a U hU g := by
  let d := ((normalizationComplexDeckCharacterEquiv (complexCubeRootParameterOfPrimitive hξ)).symm σ).toMul
  apply Subtype.ext
  funext (q : f.frameHom U)
  let z := toricComplexVertexChart i (normalizationComplexProjection q.val)
  have hq := vertex_projection_coordinate hU q
  have hd := normalizationComplexDeck_proj d q.val
  have hdq : normalizationComplexProjection (d • q.val) = toricComplexVertexMap i z := hd.trans hq
  have hU' : d • q.val ∈ f.frameHom U := normalizationDeck_mapsTo_toricPreimage d U q.property
  change (assemble i a U hU g).val ⟨d • q.val, hU'⟩ =
    cubicDeckWeight ξ a σ * (assemble i a U hU g).val q
  let t := g.val ⟨z, vertex_mem hq q.property⟩
  have he : normalizationVertexCharacterFrameValue i z (d • q.val) hdq a =
      cubicDeckWeight ξ a σ * normalizationVertexCharacterFrameValue i z q.val hq a :=
    normalizationVertexCharacterFrameValue_eigen hξ i z q.val hq a σ
  calc
    _ = normalizationVertexCharacterFrameValue i z (d • q.val) hdq a * t :=
      assemble_eval i a U hU g z ⟨d • q.val, hU'⟩ hdq
    _ = cubicDeckWeight ξ a σ * (normalizationVertexCharacterFrameValue i z q.val hq a * t) := by
      rw [he, mul_assoc]
    _ = _ := congrArg (cubicDeckWeight ξ a σ * ·) (assemble_eval i a U hU g z q hq).symm

set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
private def vertexCharacterLinearEquiv {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (i : MaximalChart)
    (a : CoverCharacter) (U : Opens Y) (hU : U ≤ toricAnalyticVertexOpen i) :
    Coeff i U ≃ₗ[ℂ] Eigenspace hξ a U := by
  let L : Coeff i U →ₗ[ℂ] Eigenspace hξ a U :=
    { toFun := fun g => ⟨assemble i a U hU g, assemble_eigen hξ i a U hU g⟩
      map_add' := by
        intro g h
        apply Subtype.ext
        apply Subtype.ext
        funext q
        let z := toricComplexVertexChart i (normalizationComplexProjection q.val)
        have hq := vertex_projection_coordinate hU q
        change (assemble i a U hU (g + h)).val q =
          (assemble i a U hU g).val q + (assemble i a U hU h).val q
        rw [assemble_eval i a U hU (g + h) z q hq,
          assemble_eval i a U hU g z q hq, assemble_eval i a U hU h z q hq]
        exact mul_add _ _ _
      map_smul' := by
        intro s g
        apply Subtype.ext
        apply Subtype.ext
        funext q
        let z := toricComplexVertexChart i (normalizationComplexProjection q.val)
        have hq := vertex_projection_coordinate hU q
        change (assemble i a U hU (s • g)).val q = s * (assemble i a U hU g).val q
        rw [assemble_eval i a U hU (s • g) z q hq, assemble_eval i a U hU g z q hq]
        exact mul_left_comm _ _ _ }
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro g h hEq
    have hA : assemble i a U hU g = assemble i a U hU h := congrArg Subtype.val hEq
    have he : EqOn (coefficientExtend g) (coefficientExtend h) (toricVertexCoordinateOpen i U) := by
      apply normalizationVertexCharacterCoefficient_eqOn i a U (coefficientExtend_differentiableOn g)
        (coefficientExtend_differentiableOn h)
      intro z hz q hq
      have hqU : q ∈ f.frameHom U := by
        change normalizationComplexProjection q ∈ U
        rw [hq]
        exact hz
      rw [← normalizationAnalyticFunctionVertexAssembly_apply i a U hU
        (coefficientExtend g) (coefficientExtend_differentiableOn g) z ⟨q, hqU⟩ hq,
        ← normalizationAnalyticFunctionVertexAssembly_apply i a U hU
        (coefficientExtend h) (coefficientExtend_differentiableOn h) z ⟨q, hqU⟩ hq]
      exact congrArg (fun b : holomorphicFunctions c (f.frameHom U) => b.val ⟨q, hqU⟩) hA
    apply Subtype.ext
    funext z
    exact (coefficientExtend_apply g z).symm.trans ((he z.property).trans (coefficientExtend_apply h z))
  · intro b
    have hb (σ : CoverCharacter) :
        (normalizationAnalyticFunctionCharacterDeck (complexCubeRootParameterOfPrimitive hξ) σ).app
          (op U) b.val = cubicDeckWeight ξ a σ • b.val := b.property σ
    obtain ⟨g, hg, hgEq⟩ := normalizationAnalyticFunctionCharacter_exists_vertexCoefficient hξ a U b.val hb i
    let e : Coeff i U := ⟨fun z => g z.val,
      (mem_holomorphicFunctions_identity_iff _ _ g (fun _ => rfl)).mpr hg⟩
    refine ⟨e, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    funext q
    let z := toricComplexVertexChart i (normalizationComplexProjection q.val)
    have hq := vertex_projection_coordinate hU q
    change (assemble i a U hU e).val q = b.val.val q
    rw [assemble_eval i a U hU e z q hq]
    exact (hgEq z (vertex_mem hq q.property) q.val hq).symm

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Over every open in a vertex, the actual function direct image is
linearly equivalent to one copy of the base holomorphic functions per
deck character. -/
def normalizationAnalyticFunctionVertexEquiv {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3)
    (i : MaximalChart) (U : Opens Y) (hU : U ≤ toricAnalyticVertexOpen i) :
    (CoverCharacter → Coeff i U) ≃ₗ[ℂ] P.obj (op U) :=
  (LinearEquiv.piCongrRight (fun a => vertexCharacterLinearEquiv hξ i a U hU)).trans
    (LinearEquiv.ofBijective (modulePresheafFamilyAssembly P
      (normalizationAnalyticFunctionCharacterPresheaf (complexCubeRootParameterOfPrimitive hξ) ξ)
      (normalizationAnalyticFunctionCharacterInclusion (complexCubeRootParameterOfPrimitive hξ) ξ)
      (op U))
      (normalizationAnalyticFunctionCharacterAssembly_bijective (complexCubeRootParameterOfPrimitive hξ) hξ (op U)))

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the splitting map is the character frame sum. -/
theorem normalizationAnalyticFunctionVertexEquiv_apply {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3)
    (i : MaximalChart) (U : Opens Y) (hU : U ≤ toricAnalyticVertexOpen i)
    (g : CoverCharacter → Coeff i U) (z : V) (q : f.frameHom U)
    (hq : normalizationComplexProjection q.val = toricComplexVertexMap i z) :
    (normalizationAnalyticFunctionVertexEquiv hξ i U hU g).val q =
      ∑ a, normalizationVertexCharacterFrameValue i z q.val hq a * (g a).val ⟨z, vertex_mem hq q.property⟩ := by
  have hSum : normalizationAnalyticFunctionVertexEquiv hξ i U hU g =
      ∑ a, assemble i a U hU (g a) := by
    simp only [normalizationAnalyticFunctionVertexEquiv, LinearEquiv.trans_apply,
      LinearEquiv.ofBijective_apply, modulePresheafFamilyAssembly, linearFamilyAssembly_apply]
    rfl
  let ev : holomorphicFunctions c (f.frameHom U) →ₗ[ℂ] ℂ :=
    { toFun := fun b => b.val q, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change ev (normalizationAnalyticFunctionVertexEquiv hξ i U hU g) = _
  rw [hSum, map_sum]
  exact Finset.sum_congr rfl (fun a _ => assemble_eval i a U hU (g a) z q hq)

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The scalar splitting commutes with every restriction within one
toric vertex. -/
theorem normalizationAnalyticFunctionVertexEquiv_restrict {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3)
    (i : MaximalChart) {U W : Opens Y} (h : U ≤ W) (hW : W ≤ toricAnalyticVertexOpen i)
    (g : CoverCharacter → Coeff i W) :
    P.map (homOfLE h).op (normalizationAnalyticFunctionVertexEquiv hξ i W hW g) =
      normalizationAnalyticFunctionVertexEquiv hξ i U (h.trans hW)
        (fun a => holomorphicFunctionsRestrict c₀ (toricVertexCoordinateOpen_mono i h) (g a)) := by
  apply Subtype.ext
  funext (q : f.frameHom U)
  let r : f.frameHom W := ⟨q.val, h q.property⟩
  let z := toricComplexVertexChart i (normalizationComplexProjection q.val)
  have hq := vertex_projection_coordinate (h.trans hW) q
  change (normalizationAnalyticFunctionVertexEquiv hξ i W hW g).val r = _
  rw [normalizationAnalyticFunctionVertexEquiv_apply hξ i W hW g z r hq,
    normalizationAnalyticFunctionVertexEquiv_apply hξ i U _ _ z q hq]
  rfl

end

end Uniruledness.AbelianCover
