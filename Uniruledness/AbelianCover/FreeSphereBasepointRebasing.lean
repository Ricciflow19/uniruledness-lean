import Uniruledness.AbelianCover.SphereBasepointTransport

/-! A based two-sphere can change basepoint along a path by a free
homotopy. The construction uses a square collar on which the entire
boundary follows the same path, then descends through the quotient
that collapses that boundary. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped unitInterval OnePoint

noncomputable section

private abbrev Q := Fin 2 → I
private def clamp (x : ℝ) : I := projIcc 0 1 zero_le_one x
private theorem continuous_clamp : Continuous clamp := continuous_projIcc (h := zero_le_one)

variable {M : Type*} [TopologicalSpace M] {x y : M}

set_option maxHeartbeats 6500000 in
/-- The rebased square is freely homotopic to the original square
through maps whose values are constant over the entire boundary
at each time. -/
theorem squareRebase_freeHomotopy_constant_boundary
    (g : GenLoop (Fin 2) M y) (γ : Path x y) :
    ∃ H : g.val.Homotopy (squareRebase g γ).val,
      ∀ t z w, z ∈ Cube.boundary (Fin 2) → w ∈ Cube.boundary (Fin 2) → H (t, z) = H (t, w) := by
  let g₀ : C(Q, M) := ⟨fun z => g (squarePad 1 z),
    g.val.continuous.comp (continuous_squarePad.comp (continuous_const.prodMk continuous_id))⟩
  let H₀ : g.val.Homotopy g₀ :=
    { toFun := fun z => g (squarePad z.1 z.2)
      continuous_toFun := g.val.continuous.comp continuous_squarePad
      map_zero_left := fun z => congrArg g (squarePad_zero z)
      map_one_left := fun _ => rfl }
  let h (z : I × Q) := if 1 ≤ squareCollarDepth z.2 then g (squarePad 1 z.2)
    else γ (clamp (1 - z.1.val + z.1.val * squareCollarDepth z.2))
  have hCont : Continuous h := by
    have ht : Continuous (fun z : I × Q => z.1.val) := continuous_subtype_val.comp continuous_fst
    have hArg : Continuous (fun z : I × Q => 1 - z.1.val + z.1.val * squareCollarDepth z.2) :=
      (continuous_const.sub ht).add (ht.mul (continuous_squareCollarDepth.comp continuous_snd))
    apply (g₀.continuous.comp continuous_snd).if_le
      (γ.continuous.comp (continuous_clamp.comp hArg))
      continuous_const (continuous_squareCollarDepth.comp continuous_snd)
    intro z hz
    change (1 : ℝ) = squareCollarDepth z.2 at hz
    have hDepth := squarePad_one_mem_boundary_of_depth_le (z := z.2) hz.ge
    change g (squarePad 1 z.2) = γ (clamp (1 - z.1.val + z.1.val * squareCollarDepth z.2))
    rw [← hz, show 1 - z.1.val + z.1.val * 1 = 1 by ring]
    rw [show clamp 1 = 1 from projIcc_right _, γ.target]
    exact GenLoop.boundary g _ hDepth
  have hZero (z : Q) : h (0, z) = g₀ z := by
    change (if 1 ≤ squareCollarDepth z then g (squarePad 1 z)
      else γ (clamp (1 - 0 + 0 * squareCollarDepth z))) = g (squarePad 1 z)
    split_ifs with hz
    · rfl
    · rw [show (1 : ℝ) - 0 + 0 * squareCollarDepth z = 1 by ring,
        show clamp 1 = 1 from projIcc_right _, γ.target]
      exact (GenLoop.boundary g _ (squarePad_one_mem_boundary_of_depth_le (le_of_not_ge hz))).symm
  have hOne (z : Q) : h (1, z) = squareRebase g γ z := by
    change (if (1 : ℝ) ≤ squareCollarDepth z then g (squarePad 1 z)
      else γ (clamp (1 - 1 + 1 * squareCollarDepth z))) =
      if 1 ≤ squareCollarDepth z then g (squarePad 1 z) else γ (clamp (squareCollarDepth z))
    rw [show (1 : ℝ) - 1 + 1 * squareCollarDepth z = squareCollarDepth z by ring]
  let H₁ : g₀.Homotopy (squareRebase g γ).val :=
    ⟨⟨h, hCont⟩, hZero, hOne⟩
  have hBoundary₀ (t : I) (z : Q) (hz : z ∈ Cube.boundary (Fin 2)) : H₀ (t, z) = y :=
    GenLoop.boundary g _ (squarePad_mem_boundary t hz)
  have hBoundary₁ (t : I) (z : Q) (hz : z ∈ Cube.boundary (Fin 2)) :
      H₁ (t, z) = γ (clamp (1 - t.val)) := by
    change h (t, z) = _
    simp only [h, squareCollarDepth_zero_of_boundary hz, mul_zero, add_zero]
    rw [ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0)]
  refine ⟨H₀.trans H₁, fun t z w hz hw => ?_⟩
  rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact (hBoundary₀ _ z hz).trans (hBoundary₀ _ w hw).symm
  · exact (hBoundary₁ _ z hz).trans (hBoundary₁ _ w hw).symm

set_option maxHeartbeats 9000000 in
/-- A homotopy of square representatives which is constant on
the entire boundary at each time descends to a free homotopy of
their quotient spheres. -/
theorem onePointComplexSphereOfGenLoop_homotopic_of_boundarySweep
    (f : GenLoop (Fin 2) M x) (g : GenLoop (Fin 2) M y)
    (H : f.val.Homotopy g.val)
    (hBoundary : ∀ t z w, z ∈ Cube.boundary (Fin 2) → w ∈ Cube.boundary (Fin 2) →
      H (t, z) = H (t, w)) :
    (onePointComplexSphereOfGenLoop f).Homotopic (onePointComplexSphereOfGenLoop g) := by
  let S := I × I
  let k : C(S, Q) := ⟨fun z => ![z.1, z.2], by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd⟩
  let c := unitSquareOnePointComplex
  let P : C(I × S, I × OnePoint ℂ) :=
    ⟨fun z => (z.1, c z.2), continuous_fst.prodMk (c.continuous.comp continuous_snd)⟩
  have hSurj : Surjective P := by
    rintro ⟨t, x⟩
    obtain ⟨z, rfl⟩ := unitSquareOnePointComplex_surjective x
    exact ⟨(t, z), rfl⟩
  have hQuot : IsQuotientMap P :=
    P.continuous.isClosedMap.isQuotientMap P.continuous hSurj
  let H' : C(I × S, M) := H.toContinuousMap.comp
    ⟨fun z => (z.1, k z.2), continuous_fst.prodMk (k.continuous.comp continuous_snd)⟩
  have hK (z : S) (hz : c z = ∞) : k z ∈ Cube.boundary (Fin 2) := by
    rcases z with ⟨s, t⟩
    rcases (unitSquareOnePointComplex_eq_infty_iff (s, t)).mp hz with h | h | h | h
    · exact ⟨0, Or.inl h⟩
    · exact ⟨0, Or.inr h⟩
    · exact ⟨1, Or.inl h⟩
    · exact ⟨1, Or.inr h⟩
  have hFactor : FactorsThrough H' P := by
    rintro ⟨t, z⟩ ⟨s, w⟩ he
    have ht : t = s := congrArg Prod.fst he
    subst s
    have he' : c z = c w := congrArg Prod.snd he
    by_cases hf : c z = ∞
    · exact hBoundary t (k z) (k w) (hK z hf) (hK w (he'.symm.trans hf))
    · have hzw := unitSquareOnePointComplex_eq_of_ne_infty he' hf
      subst w
      rfl
  let F := hQuot.lift H' hFactor
  have hF := hQuot.lift_comp H' hFactor
  refine ⟨⟨F, ?_, ?_⟩⟩
  · intro x
    obtain ⟨z, rfl⟩ := unitSquareOnePointComplex_surjective x
    have he := ContinuousMap.congr_fun hF (0, z)
    change F (0, c z) = H (0, k z) at he
    change F (0, c z) = onePointComplexSphereOfGenLoop f (c z)
    rw [he, H.apply_zero, onePointComplexSphereOfGenLoop_apply_square]
    rfl
  · intro x
    obtain ⟨z, rfl⟩ := unitSquareOnePointComplex_surjective x
    have he := ContinuousMap.congr_fun hF (1, z)
    change F (1, c z) = H (1, k z) at he
    change F (1, c z) = onePointComplexSphereOfGenLoop g (c z)
    rw [he, H.apply_one, onePointComplexSphereOfGenLoop_apply_square]
    rfl

/-- A continuous two-sphere can be freely homotoped so that
its value at infinity is any prescribed point joined by a path. -/
theorem exists_homotopic_sphere_with_prescribed_basepoint
    (f : C(OnePoint ℂ, M)) (γ : Path x (f ∞)) :
    ∃ g : C(OnePoint ℂ, M), g ∞ = x ∧ f.Homotopic g := by
  let p := onePointComplexGenLoop f rfl
  let q := squareRebase p γ
  obtain ⟨H, hH⟩ := squareRebase_freeHomotopy_constant_boundary p γ
  have hF : onePointComplexSphereOfGenLoop p = f := by
    ext z
    obtain ⟨w, rfl⟩ := unitSquareOnePointComplex_surjective z
    rw [onePointComplexSphereOfGenLoop_apply_square]
    rfl
  exact ⟨onePointComplexSphereOfGenLoop q, onePointComplexSphereOfGenLoop_apply_infty q,
    hF ▸ onePointComplexSphereOfGenLoop_homotopic_of_boundarySweep p q H hH⟩

end

end Uniruledness.AbelianCover
