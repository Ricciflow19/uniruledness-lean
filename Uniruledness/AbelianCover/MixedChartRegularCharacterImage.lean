import Uniruledness.AbelianCover.MixedChartCotangentCharacterExpansion

/-!
# Rational images of the regular mixed-chart character forms
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential
open scoped BigOperators

universe u

noncomputable section

variable {K A L : Type u} [Field K] [CommRing A] [IsDomain A] [Field L]
variable [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L]

set_option maxHeartbeats 7500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The rational images of the regular forms satisfying a mixed
character condition are exactly the span of the residue generators. -/
theorem mixedChartRegularCharacterImage_iff (a r : Fin 3 → A) (J : Finset (Fin 3))
    {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (c : CoverCharacter)
    (b : Module.Basis (Fin 3) (CubicRootAlgebra a) Ω[CubicRootAlgebra a⁄K])
    (hb : ∀ i, b i = D K (CubicRootAlgebra a) (mixedChartAffineCoordinates A a r J i))
    (φ : CubicRootAlgebra a →ₐ[K] L)
    (hφ : ∀ z : A, φ (algebraMap A (CubicRootAlgebra a) z) = algebraMap A L z)
    (η : Ω[L⁄K]) :
    (∃ x : Ω[CubicRootAlgebra a⁄K],
      (∀ i, cotangentOfAlgHom ((cubicRootCoordinateScale a hξ i).restrictScalars K) x =
        algebraMap K (CubicRootAlgebra a) (ξ ^ (c i).val) • x) ∧ cotangentOfAlgHom φ x = η) ↔
      η ∈ Submodule.span A (Set.range (fun i =>
        cotangentOfAlgHom φ (mixedChartCharacterDifferential (K := K) a r J
          (fun j => ⟨(c j).val, ZMod.val_lt _⟩) i))) := by
  let F := cotangentOfAlgHom φ
  let D' (i : Fin 3) := cotangentOfAlgHom ((cubicRootCoordinateScale a hξ i).restrictScalars K)
  let w (i : Fin 3) := algebraMap K (CubicRootAlgebra a) (ξ ^ (c i).val)
  let E (x : Ω[CubicRootAlgebra a⁄K]) : Prop := ∀ i, D' i x = w i • x
  let g (i : Fin 3) := mixedChartCharacterDifferential (K := K) a r J
    (fun j => ⟨(c j).val, ZMod.val_lt _⟩) i
  have hGen (i : Fin 3) : E (g i) := by
    apply (mixedChartCotangentCharacter_iff a r J hξ b hb c (g i)).mpr
    intro j
    have hgi : g i = cubicRootMonomialBasis a (mixedCotangentCoefficientCharacter J c i) • b i := by
      rw [hb i]
      exact mixedChartCharacterDifferential_eq_basisTerm a r J c i
    rw [hgi, map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self]
    by_cases hij : i = j
    · subst j
      exact ⟨1, by simp⟩
    · exact ⟨0, by simp [Ne.symm hij]⟩
  have hAP (t : A) (x : Ω[CubicRootAlgebra a⁄K]) :
      algebraMap A (CubicRootAlgebra a) t • x = t • x :=
    IsScalarTower.algebraMap_smul (CubicRootAlgebra a) t x
  have hF (t : A) (x : Ω[CubicRootAlgebra a⁄K]) : F (t • x) = t • F x := by
    calc
      _ = F (algebraMap A (CubicRootAlgebra a) t • x) := congrArg F (hAP t x).symm
      _ = φ (algebraMap A (CubicRootAlgebra a) t) • F x := cotangentOfAlgHom_smul φ _ _
      _ = _ := by rw [hφ]; exact IsScalarTower.algebraMap_smul L t (F x)
  have hD (i : Fin 3) (t : A) (x : Ω[CubicRootAlgebra a⁄K]) :
      D' i (t • x) = t • D' i x := by
    let p := cubicRootCoordinateScale a hξ i
    calc
      _ = D' i (algebraMap A (CubicRootAlgebra a) t • x) := congrArg (D' i) (hAP t x).symm
      _ = p (algebraMap A (CubicRootAlgebra a) t) • D' i x :=
        cotangentOfAlgHom_smul (p.restrictScalars K) _ _
      _ = _ := by rw [p.commutes]; exact hAP t (D' i x)
  have hComm (i : Fin 3) (t : A) (x : Ω[CubicRootAlgebra a⁄K]) :
      t • (w i • x) = w i • (t • x) := by
    let t' := algebraMap A (CubicRootAlgebra a) t
    calc
      t • (w i • x) = t' • (w i • x) := (hAP t (w i • x)).symm
      _ = (t' * w i) • x := (mul_smul t' (w i) x).symm
      _ = (w i * t') • x := congrArg (fun z : CubicRootAlgebra a => z • x) (mul_comm t' (w i))
      _ = w i • (t' • x) := mul_smul (w i) t' x
      _ = w i • (t • x) := congrArg (fun y : Ω[CubicRootAlgebra a⁄K] => w i • y) (hAP t x)
  let W : Submodule A Ω[L⁄K] :=
    { carrier := {y | ∃ x, E x ∧ F x = y}
      zero_mem' := ⟨0, fun _ => by simp, F.map_zero⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, fun i => by
          rw [map_add, hx i, hy i]
          exact (smul_add (w i) x y).symm, F.map_add x y⟩
      smul_mem' := by
        rintro t _ ⟨x, hx, rfl⟩
        exact ⟨t • x, fun i => by rw [hD, hx i]; exact hComm i t x, hF t x⟩ }
  change η ∈ W ↔ η ∈ Submodule.span A (Set.range (F ∘ g))
  constructor
  · intro hη
    change ∃ x, E x ∧ F x = η at hη
    obtain ⟨x, hx, rfl⟩ := hη
    obtain ⟨z, hz⟩ := mixedChartCotangentCharacter_exists_expansion a r J hξ b hb c x hx
    change x = ∑ i, z i • g i at hz
    rw [hz, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [hF]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro hη
    have hSpan : Submodule.span A (Set.range (F ∘ g)) ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨g i, hGen i, rfl⟩
    exact hSpan hη

end

end Uniruledness.AbelianCover
