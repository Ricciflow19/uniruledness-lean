import Uniruledness.AbelianCover.SubmoduleIntervalLength

/-!
# Euler length of multiplication by a scalar
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Multiplication by a fixed scalar as a linear endomorphism. -/
def scalarEnd (a : R) : M →ₗ[R] M := a • LinearMap.id

@[simp]
theorem scalarEnd_apply (a : R) (x : M) : scalarEnd a x = a • x := rfl

/-- The difference of the finite lengths of the cokernel and kernel
of multiplication by a scalar. -/
def scalarEulerLength (a : R) : ℤ :=
  (Module.length R (M ⧸ (scalarEnd a : M →ₗ[R] M).range)).toNat -
    ((Module.length R (scalarEnd a : M →ₗ[R] M).ker).toNat : ℤ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- For scalar multiplication on a module, a submodule and its
quotient, the alternating length balance holds without a finiteness
assumption. -/
theorem scalarLengthBalance (a : R) (B : Submodule R M) :
    Module.length R (B ⧸ (scalarEnd a : B →ₗ[R] B).range) +
        Module.length R ((M ⧸ B) ⧸ (scalarEnd a : (M ⧸ B) →ₗ[R] (M ⧸ B)).range) +
        Module.length R (scalarEnd a : M →ₗ[R] M).ker =
      Module.length R (M ⧸ (scalarEnd a : M →ₗ[R] M).range) +
        Module.length R (scalarEnd a : B →ₗ[R] B).ker +
        Module.length R (scalarEnd a : (M ⧸ B) →ₗ[R] (M ⧸ B)).ker := by
  let e : M →ₗ[R] M := scalarEnd a
  let d : B →ₗ[R] B := scalarEnd a
  let t : (M ⧸ B) →ₗ[R] (M ⧸ B) := scalarEnd a
  let P := e.range
  let Q := B.map e
  let K := e.ker
  let W := B.comap e
  let Z := B ⊓ P
  let U := P ⊔ B
  let I := B ⊓ K
  let L := B ⊔ K
  have hQB : Q ≤ B := by
    rintro _ ⟨x,hx,rfl⟩
    exact B.smul_mem a hx
  have hQP : Q ≤ P := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  have hQZ : Q ≤ Z := le_inf hQB hQP
  have hBW : B ≤ W := fun x hx => B.smul_mem a hx
  have hKW : K ≤ W := by
    intro x hx
    change e x = 0 at hx
    change e x ∈ B
    rw [hx]
    exact B.zero_mem
  have hLW : L ≤ W := sup_le hBW hKW
  have hRangeB : d.range = Q.comap B.subtype := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y.val,y.property,rfl⟩
    · rintro ⟨y,hy,he⟩
      exact ⟨⟨y,hy⟩,Subtype.ext he⟩
  have hKerB : d.ker = K.comap B.subtype := by
    ext x
    exact Subtype.ext_iff
  let f := B.mkQ
  have hRangeQ : t.range = P.map f := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨b,rfl⟩ := B.mkQ_surjective x
      exact ⟨e b,⟨b,rfl⟩,by change B.mkQ (a • b) = a • B.mkQ b; rw [map_smul]⟩
    · rintro ⟨x,⟨b,rfl⟩,rfl⟩
      exact ⟨B.mkQ b,by change a • B.mkQ b = B.mkQ (a • b); rw [map_smul]⟩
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
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx
  have hMapW : W.map e = Z := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,⟨y,rfl⟩⟩
    · rintro ⟨hx,⟨y,rfl⟩⟩
      exact ⟨y,hx,rfl⟩
  have hCB : Module.length R (B ⧸ d.range) = submoduleIntervalLength Q B := by
    rw [hRangeB]
    rfl
  have hCM : Module.length R (M ⧸ e.range) = submoduleIntervalLength P ⊤ :=
    (submoduleIntervalLength_top P).symm
  have hKM : Module.length R e.ker = submoduleIntervalLength ⊥ K :=
    (submoduleIntervalLength_bot K).symm
  have hKB : Module.length R d.ker = submoduleIntervalLength ⊥ I := by
    have h := submoduleIntervalLength_map B.subtype (⊥ : Submodule R B) d.ker
    rw [LinearMap.ker_eq_bot.mpr Subtype.val_injective,bot_sup_eq,Submodule.map_bot,
      hKerB,Submodule.map_comap_subtype,submoduleIntervalLength_bot] at h
    rw [hKerB]
    exact h
  have hCQ : Module.length R ((M ⧸ B) ⧸ t.range) = submoduleIntervalLength U ⊤ := by
    have h := submoduleIntervalLength_map f P (⊤ : Submodule R M)
    have hTop : Submodule.map f (⊤ : Submodule R M) = ⊤ := by
      rw [Submodule.map_top]
      exact LinearMap.range_eq_top.mpr B.mkQ_surjective
    rw [show f.ker = B from Submodule.ker_mkQ B,
      hTop,← hRangeQ] at h
    simp only [submoduleIntervalLength_top] at h ⊢
    exact h.symm
  have hKQ : Module.length R t.ker = submoduleIntervalLength B W := by
    have h := submoduleIntervalLength_map f (⊥ : Submodule R M) W
    rw [show f.ker = B from Submodule.ker_mkQ B,bot_sup_eq,Submodule.map_bot,
      ← hKerQ,submoduleIntervalLength_bot] at h
    exact h.symm
  have h1 := submoduleIntervalLength_add Q Z B hQZ inf_le_left
  have h2 := submoduleIntervalLength_add P U (⊤ : Submodule R M) le_sup_left le_top
  have h3 : submoduleIntervalLength P U = submoduleIntervalLength Z B := by
    rw [submoduleIntervalLength_sup_right]
    change submoduleIntervalLength P B = submoduleIntervalLength (B ⊓ P) B
    rw [inf_comm B P,submoduleIntervalLength_inf_right]
  have h4 := submoduleIntervalLength_add (⊥ : Submodule R M) I K bot_le inf_le_right
  have h5 : submoduleIntervalLength I K = submoduleIntervalLength B L := by
    rw [submoduleIntervalLength_sup_right]
    exact submoduleIntervalLength_inf_right B K
  have h6 := submoduleIntervalLength_add B L W le_sup_left hLW
  have h7 : submoduleIntervalLength L W = submoduleIntervalLength Q Z := by
    have h := submoduleIntervalLength_map e B W
    rw [hMapW] at h
    exact h
  change Module.length R (B ⧸ d.range) + Module.length R ((M ⧸ B) ⧸ t.range) +
      Module.length R e.ker = Module.length R (M ⧸ e.range) + Module.length R d.ker +
      Module.length R t.ker
  rw [hCB,hCQ,hKM,hCM,hKB,hKQ,h1,h2,h3,h4,h5,h6,h7]
  ac_rfl

end

end Uniruledness.AbelianCover
