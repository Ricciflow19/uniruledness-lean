import Uniruledness.AbelianCover.ScalarEulerLengthAssociativity

/-!
# Symmetry of two-scalar Euler lengths
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The cokernel length of scalar multiplication on a quotient
is the length of the module modulo the original submodule and scalar image. -/
theorem scalarQuotientCokernel_length (a : R) (B : Submodule R M) :
    Module.length R ((M ⧸ B) ⧸ (scalarEnd a : (M ⧸ B) →ₗ[R] (M ⧸ B)).range) =
      Module.length R (M ⧸ ((scalarEnd a : M →ₗ[R] M).range ⊔ B)) := by
  let e : M →ₗ[R] M := scalarEnd a
  let t : (M ⧸ B) →ₗ[R] (M ⧸ B) := scalarEnd a
  let P := e.range
  let f := B.mkQ
  have hRangeQ : t.range = P.map f := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨b,rfl⟩ := B.mkQ_surjective x
      exact ⟨e b,⟨b,rfl⟩,by change B.mkQ (a • b) = a • B.mkQ b; rw [map_smul]⟩
    · rintro ⟨x,⟨b,rfl⟩,rfl⟩
      exact ⟨B.mkQ b,by change a • B.mkQ b = B.mkQ (a • b); rw [map_smul]⟩
  have h := submoduleIntervalLength_map f P (⊤ : Submodule R M)
  have hTop : Submodule.map f (⊤ : Submodule R M) = ⊤ := by
    rw [Submodule.map_top]
    exact LinearMap.range_eq_top.mpr B.mkQ_surjective
  rw [show f.ker = B from Submodule.ker_mkQ B,hTop,← hRangeQ] at h
  simp only [submoduleIntervalLength_top] at h
  exact h.symm

/-- For injective scalar multiplication on the ambient module, the
kernel on a quotient has the length of the intersection of the original
submodule and scalar image modulo the scalar multiples of that submodule. -/
theorem scalarQuotientKernel_length_of_injective (a : R) (B : Submodule R M)
    (ha : Function.Injective (scalarEnd a : M →ₗ[R] M)) :
    Module.length R (scalarEnd a : (M ⧸ B) →ₗ[R] (M ⧸ B)).ker =
      submoduleIntervalLength (B.map (scalarEnd a : M →ₗ[R] M))
        (B ⊓ (scalarEnd a : M →ₗ[R] M).range) := by
  let e : M →ₗ[R] M := scalarEnd a
  let t : (M ⧸ B) →ₗ[R] (M ⧸ B) := scalarEnd a
  let W := B.comap e
  let P := e.range
  let f := B.mkQ
  have hKerQ : t.ker = W.map f := by
    ext y
    constructor
    · intro hy
      obtain ⟨b,rfl⟩ := B.mkQ_surjective y
      have he : B.mkQ (e b) = 0 := by
        change t (B.mkQ b) = 0 at hy
        change B.mkQ (a • b) = 0
        rw [map_smul]
        exact hy
      have hb : e b ∈ B := (Submodule.Quotient.mk_eq_zero B).mp he
      exact ⟨b,hb,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      change a • B.mkQ x = 0
      rw [← map_smul]
      exact (Submodule.Quotient.mk_eq_zero B).mpr hx
  have hMapW : W.map e = B ⊓ P := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,⟨y,rfl⟩⟩
    · rintro ⟨hx,⟨y,rfl⟩⟩
      exact ⟨y,hx,rfl⟩
  have h := submoduleIntervalLength_map f (⊥ : Submodule R M) W
  rw [show f.ker = B from Submodule.ker_mkQ B,bot_sup_eq,Submodule.map_bot,
    ← hKerQ,submoduleIntervalLength_bot] at h
  have he := submoduleIntervalLength_map e B W
  rw [LinearMap.ker_eq_bot.mpr ha,sup_bot_eq,hMapW] at he
  exact h.symm.trans he

/-- The scalar image of the coefficient ring as a module over itself
is the principal ideal of the scalar. -/
theorem scalarEnd_range_ring (a : R) : (scalarEnd a : R →ₗ[R] R).range = Ideal.span {a} := by
  ext x
  change (∃ y : R, a*y = x) ↔ x ∈ Ideal.span {a}
  constructor
  · rintro ⟨y,rfl⟩
    exact Ideal.mem_span_singleton'.mpr ⟨y,mul_comm _ _⟩
  · intro hx
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact ⟨y,mul_comm _ _⟩

/-- Applying scalar multiplication to a principal ideal gives
the principal ideal of the product. -/
theorem scalarEnd_map_span_singleton (a b : R) :
    Submodule.map (scalarEnd a : R →ₗ[R] R) (Ideal.span {b} : Submodule R R) =
      (Ideal.span {a*b} : Submodule R R) := by
  ext x
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton'.mp hy
    change a * (z*b) = x at he
    apply Ideal.mem_span_singleton'.mpr
    refine ⟨z,?_⟩
    rw [← he]
    ring
  · intro hx
    obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton'.mp hx
    refine ⟨z*b,Ideal.mem_span_singleton'.mpr ⟨z,rfl⟩,?_⟩
    change a * (z*b) = z*(a*b)
    ring

/-- The Euler length of one nonzero scalar on the quotient by another
is symmetric in the two scalars of a domain. -/
theorem scalarEulerLength_comm_principalQuotients [IsDomain R]
    (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
    scalarEulerLength (M := R ⧸ Ideal.span {b}) a =
      scalarEulerLength (M := R ⧸ Ideal.span {a}) b := by
  have ha' : Function.Injective (scalarEnd a : R →ₗ[R] R) := fun _ _ h => mul_left_cancel₀ ha h
  have hb' : Function.Injective (scalarEnd b : R →ₗ[R] R) := fun _ _ h => mul_left_cancel₀ hb h
  rw [scalarEulerLength,scalarEulerLength,scalarQuotientCokernel_length,scalarQuotientCokernel_length,
    scalarQuotientKernel_length_of_injective _ _ ha',scalarQuotientKernel_length_of_injective _ _ hb']
  have har := scalarEnd_range_ring a
  have hbr := scalarEnd_range_ring b
  have hab := scalarEnd_map_span_singleton a b
  have hba := scalarEnd_map_span_singleton b a
  rw [har,hbr,hab,hba,sup_comm (Ideal.span {a}) (Ideal.span {b}),
    inf_comm (Ideal.span {b}) (Ideal.span {a}),mul_comm a b]

end

end Uniruledness.AbelianCover
