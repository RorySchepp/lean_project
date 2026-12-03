import UnDi.Proof.Parity

/-!
# Denominator exponents

Bian–Selinger, Definition 2.4. For `t ∈ 𝔻[i]`, a natural number `k` is a *denominator
exponent* for `t` if `γ^k t ∈ ℤ[i]`; the least such `k` is the *least denominator exponent*
`lde_γ(t)`. For a vector or matrix, `k` is a denominator exponent if it is one for all entries.

We regard `ℤ[i]` as a subset of `ℂ` via `GaussianInt.toComplex`, and write `γc = 1 + i ∈ ℂ`
for the image of `γ`.

Main results:
* `exists_isDenomExp`: every `t ∈ 𝔻[i]` has a denominator exponent;
* `lde_spec`, `lde_le`, `isDenomExp_iff_lde_le`: `lde t` is the least one;
* `gOdd_of_lde_pos`: if `k = lde t > 0` then `γ^k t` is odd (remark after Definition 2.4);
* the same for families of entries (vectors, matrices): `ldeFam`, with
  `ldeFam_eq_sup`: the lde of a vector is the maximum of the ldes of its entries.
-/

namespace UnDi

open Complex GaussianInt

/-- `γ = 1 + i`, as a complex number. -/
abbrev γc : ℂ := toComplex γ

theorem γc_eq : γc = 1 + I := by
  change toComplex ⟨1, 1⟩ = 1 + I
  rw [toComplex_def']
  simp

theorem γc_ne_zero : γc ≠ 0 := by
  rw [γc_eq]; intro h; simpa using congrArg Complex.re h

theorem γc_sq : γc ^ 2 = 2 * I := by
  rw [γc_eq]; ring_nf; rw [I_sq]; ring

/-- `z ∈ ℂ` is a Gaussian integer. -/
def IsGaussInt (z : ℂ) : Prop := ∃ x : GaussianInt, toComplex x = z

/-- Definition 2.4: `k` is a *denominator exponent* for `t` if `γ^k t ∈ ℤ[i]`. -/
def IsDenomExp (k : ℕ) (t : ℂ) : Prop := IsGaussInt (γc ^ k * t)

theorem IsDenomExp.succ {k : ℕ} {t : ℂ} (h : IsDenomExp k t) : IsDenomExp (k + 1) t := by
  obtain ⟨x, hx⟩ := h
  exact ⟨γ * x, by rw [map_mul, hx, pow_succ]; ring⟩

theorem IsDenomExp.mono {k l : ℕ} {t : ℂ} (h : IsDenomExp k t) (hkl : k ≤ l) :
    IsDenomExp l t := by
  induction hkl with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- Every element of `𝔻[i]` has a denominator exponent: if `t = (a + b i)/2^k`, then
`γ^{2k} t = i^k (a + b i)`. -/
theorem exists_isDenomExp {t : ℂ} (ht : t ∈ Di) : ∃ k, IsDenomExp k t := by
  obtain ⟨a, b, k, rfl⟩ := mem_Di_iff.mp ht
  refine ⟨2 * k, ig ^ k * ⟨a, b⟩, ?_⟩
  rw [map_mul, map_pow, toComplex_def', pow_mul, γc_sq, mul_pow]
  simp only [ig, toComplex_def']
  field_simp
  push_cast
  ring

theorem isDenomExp_zero_iff {t : ℂ} : IsDenomExp 0 t ↔ IsGaussInt t := by
  simp [IsDenomExp]

/-! ## Least denominator exponent of a single element -/

open Classical in
/-- Definition 2.4: the *least denominator exponent* `lde_γ(t)` (defined to be `0` if `t` has
no denominator exponent, which only happens for `t ∉ 𝔻[i]`). -/
noncomputable def lde (t : ℂ) : ℕ :=
  if h : ∃ k, IsDenomExp k t then Nat.find h else 0

theorem lde_spec {t : ℂ} (ht : t ∈ Di) : IsDenomExp (lde t) t := by
  classical
  have h := exists_isDenomExp ht
  unfold lde
  split_ifs
  exact Nat.find_spec h

theorem lde_le {k : ℕ} {t : ℂ} (h : IsDenomExp k t) : lde t ≤ k := by
  classical
  have h' : ∃ k, IsDenomExp k t := ⟨k, h⟩
  unfold lde
  split_ifs
  exact Nat.find_min' h' h

theorem isDenomExp_iff_lde_le {k : ℕ} {t : ℂ} (ht : t ∈ Di) : IsDenomExp k t ↔ lde t ≤ k :=
  ⟨lde_le, (lde_spec ht).mono⟩

theorem lde_eq_zero_iff {t : ℂ} (ht : t ∈ Di) : lde t = 0 ↔ IsGaussInt t := by
  rw [← isDenomExp_zero_iff, isDenomExp_iff_lde_le ht, Nat.le_zero]

/-- If `γ^{k+1} t = γ x` with `x ∈ ℤ[i]`, then `k` is a denominator exponent for `t`. -/
theorem IsDenomExp.of_γ_dvd {k : ℕ} {t : ℂ} {x : GaussianInt}
    (hx : toComplex x = γc ^ (k + 1) * t) (hdvd : γ ∣ x) : IsDenomExp k t := by
  obtain ⟨y, rfl⟩ := hdvd
  refine ⟨y, mul_left_cancel₀ γc_ne_zero ?_⟩
  rw [← map_mul, hx, pow_succ]
  ring

/-- Remark after Definition 2.4: if `k = lde_γ(t) > 0`, then `γ^k t` is odd. -/
theorem gOdd_of_lde_pos {t : ℂ} (hk : 0 < lde t) {x : GaussianInt}
    (hx : toComplex x = γc ^ lde t * t) : gOdd x := by
  intro hdvd
  obtain ⟨k, hk'⟩ := Nat.exists_eq_add_of_lt hk
  rw [zero_add] at hk'
  rw [hk'] at hx
  have := lde_le (IsDenomExp.of_γ_dvd hx hdvd)
  omega

/-! ## Families of entries: vectors and matrices -/

section Fam

variable {ι : Type*}

/-- `k` is a denominator exponent for a family `v` (e.g. a vector or matrix) if it is one
for every entry. -/
def IsDenomExpFam (k : ℕ) (v : ι → ℂ) : Prop := ∀ j, IsDenomExp k (v j)

theorem IsDenomExpFam.mono {k l : ℕ} {v : ι → ℂ} (h : IsDenomExpFam k v) (hkl : k ≤ l) :
    IsDenomExpFam l v := fun j => (h j).mono hkl

theorem exists_isDenomExpFam [Finite ι] {v : ι → ℂ} (hv : ∀ j, v j ∈ Di) :
    ∃ k, IsDenomExpFam k v := by
  cases nonempty_fintype ι
  refine ⟨Finset.univ.sup fun j => lde (v j), fun j => (lde_spec (hv j)).mono ?_⟩
  exact Finset.le_sup (f := fun j => lde (v j)) (Finset.mem_univ j)

open Classical in
/-- The least denominator exponent of a family of entries (e.g. a vector or matrix). -/
noncomputable def ldeFam (v : ι → ℂ) : ℕ :=
  if h : ∃ k, IsDenomExpFam k v then Nat.find h else 0

theorem ldeFam_spec [Finite ι] {v : ι → ℂ} (hv : ∀ j, v j ∈ Di) :
    IsDenomExpFam (ldeFam v) v := by
  classical
  have h := exists_isDenomExpFam hv
  unfold ldeFam
  split_ifs
  exact Nat.find_spec h

theorem ldeFam_le {k : ℕ} {v : ι → ℂ} (h : IsDenomExpFam k v) : ldeFam v ≤ k := by
  classical
  have h' : ∃ k, IsDenomExpFam k v := ⟨k, h⟩
  unfold ldeFam
  split_ifs
  exact Nat.find_min' h' h

theorem isDenomExpFam_iff_ldeFam_le [Finite ι] {k : ℕ} {v : ι → ℂ} (hv : ∀ j, v j ∈ Di) :
    IsDenomExpFam k v ↔ ldeFam v ≤ k :=
  ⟨ldeFam_le, (ldeFam_spec hv).mono⟩

theorem isDenomExpFam_iff_forall_lde_le {k : ℕ} {v : ι → ℂ} (hv : ∀ j, v j ∈ Di) :
    IsDenomExpFam k v ↔ ∀ j, lde (v j) ≤ k :=
  forall_congr' fun j => isDenomExp_iff_lde_le (hv j)

/-- The least denominator exponent of a family is the maximum of those of its entries. -/
theorem ldeFam_eq_sup [Fintype ι] {v : ι → ℂ} (hv : ∀ j, v j ∈ Di) :
    ldeFam v = Finset.univ.sup fun j => lde (v j) := by
  apply le_antisymm
  · apply ldeFam_le
    rw [isDenomExpFam_iff_forall_lde_le hv]
    exact fun j => Finset.le_sup (f := fun j => lde (v j)) (Finset.mem_univ j)
  · apply Finset.sup_le
    intro j _
    exact (isDenomExpFam_iff_forall_lde_le hv).mp (ldeFam_spec hv) j

theorem lde_le_ldeFam [Finite ι] {v : ι → ℂ} (hv : ∀ j, v j ∈ Di) (j : ι) :
    lde (v j) ≤ ldeFam v :=
  (isDenomExpFam_iff_forall_lde_le hv).mp (ldeFam_spec hv) j

end Fam

/-- The least denominator exponent of a matrix: that of the family of all its entries. -/
noncomputable abbrev ldeMat {m : Type*} (M : Matrix m m ℂ) : ℕ :=
  ldeFam fun p : m × m => M p.1 p.2

end UnDi
