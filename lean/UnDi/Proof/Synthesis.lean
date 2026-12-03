import UnDi.Proof.RowOps

/-!
# The exact synthesis algorithm

Bian–Selinger, §2.3: Corollary 2.8, Lemmas 2.11–2.12, Corollary 2.13, Algorithm 2.14,
Definition 2.15 and Theorem 2.16.

For `M ∈ U_n(𝔻[i])` with `M ≠ I`:
* the *pivot column* `pivot M` is the rightmost column where `M` differs from `I`;
* `pk M` is the least denominator exponent `k` of the pivot column `v`;
* `oddSet M` is the set of indices of odd entries of `γ^k v`;
* `level M = (p, k, m)` with `m = |oddSet M|` (Definition 2.15), and `level I = (0, 0, 0)`.

The *syllable* `syl M` is the word chosen in step 3 of Algorithm 2.14:
* (a) if `k = 0`: by Lemma 2.7 the pivot column has a unique non-zero entry `v_m = i^{e'}`;
  the syllable is `i_[m]^e` if `m = p` and `X_[m,p] i_[m]^e` otherwise, where `i^e i^{e'} = 1`
  (Corollary 2.8);
* (b) if `k > 0`: let `j < l` be the indices of the first two odd entries of `γ^k v`; the
  syllable is `K†_[j,l] i_[l]^q` from Lemma 2.10.

The main fact is `syl_level_lt`: applying the syllable strictly decreases the level in the
lexicographic order. The *normal word* `normal M` (Definition 3.3) is then defined by
well-founded recursion on the level, and Theorem 2.16 states `⟦normal M⟧ · M = I`.
-/

namespace UnDi

open Complex GaussianInt Matrix

variable {n : ℕ}

local notation "Mat" n => Matrix (Fin n) (Fin n) ℂ

/-! ## The pivot column -/

/-- Column `c` of `M` is the standard basis vector `e_c`. -/
def ColStd (M : Mat n) (c : Fin n) : Prop := ∀ r, M r c = (1 : Mat n) r c

open Classical in
/-- The columns where `M` differs from the identity. -/
noncomputable def nonStd (M : Mat n) : Finset (Fin n) :=
  Finset.univ.filter fun c => ¬ ColStd M c

theorem eq_one_of_colStd {M : Mat n} (h : ∀ c, ColStd M c) : M = 1 := by
  ext r c; exact h c r

theorem nonStd_nonempty {M : Mat n} (h : M ≠ 1) : (nonStd M).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  apply h
  apply eq_one_of_colStd
  intro c
  by_contra hc
  have : c ∈ nonStd M := by simp [nonStd, hc]
  simp [hne] at this

/-- The *pivot column* of `M ≠ I`: the rightmost column where `M` differs from `I`. -/
noncomputable def pivot (M : Mat n) (h : M ≠ 1) : Fin n :=
  (nonStd M).max' (nonStd_nonempty h)

theorem not_colStd_pivot {M : Mat n} (h : M ≠ 1) : ¬ ColStd M (pivot M h) := by
  have := Finset.max'_mem (nonStd M) (nonStd_nonempty h)
  simp only [nonStd, Finset.mem_filter] at this
  exact this.2

theorem colStd_of_pivot_lt {M : Mat n} (h : M ≠ 1) {c : Fin n} (hc : pivot M h < c) :
    ColStd M c := by
  by_contra hc'
  have : c ∈ nonStd M := by simp [nonStd, hc']
  exact absurd (Finset.le_max' _ c this) (not_le.mpr hc)

theorem pivot_le_of {M : Mat n} (h : M ≠ 1) {p : Fin n} (hp : ∀ c, p < c → ColStd M c) :
    pivot M h ≤ p := by
  by_contra hlt
  exact not_colStd_pivot h (hp _ (not_le.mp hlt))

/-- Below the pivot, the pivot column of a unitary matrix is zero. -/
theorem entry_eq_zero_of_pivot_lt {M : Mat n} (hM : M ∈ U n) (h : M ≠ 1) {r : Fin n}
    (hr : pivot M h < r) : M r (pivot M h) = 0 :=
  entry_eq_zero_of_col_eq hM.1 (ne_of_gt hr) (colStd_of_pivot_lt h hr)

theorem le_pivot_of_ne_zero {M : Mat n} (hM : M ∈ U n) (h : M ≠ 1) {r : Fin n}
    (hr : M r (pivot M h) ≠ 0) : r ≤ pivot M h := by
  by_contra hlt
  exact hr (entry_eq_zero_of_pivot_lt hM h (not_le.mp hlt))

/-! ## The level (Definition 2.15) -/

/-- The least denominator exponent `k` of the pivot column. -/
noncomputable def pk (M : Mat n) (h : M ≠ 1) : ℕ := ldeFam fun r => M r (pivot M h)

open Classical in
/-- The indices of the odd entries of `γ^k v`, where `v` is the pivot column. -/
noncomputable def oddSet (M : Mat n) (h : M ≠ 1) : Finset (Fin n) :=
  Finset.univ.filter fun r => OddAt (pk M h) (M r (pivot M h))

theorem mem_oddSet {M : Mat n} {h : M ≠ 1} {r : Fin n} :
    r ∈ oddSet M h ↔ OddAt (pk M h) (M r (pivot M h)) := by
  simp [oddSet]

/-- Definition 2.15: the *level* `(p, k, m)` of `M`. -/
noncomputable def level (M : Mat n) : ℕ × ℕ × ℕ :=
  if h : M = 1 then (0, 0, 0) else ((pivot M h).val, pk M h, (oddSet M h).card)

/-- The lexicographic order on `ℕ³`. -/
abbrev LevelLT : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))

theorem level_of_ne_one {M : Mat n} (h : M ≠ 1) :
    level M = ((pivot M h).val, pk M h, (oddSet M h).card) := by
  rw [level]; simp [h]

theorem not_oddAt_zero (k : ℕ) : ¬ OddAt k 0 := by
  rintro ⟨x, hx, hodd⟩
  rw [mul_zero, ← map_zero toComplex] at hx
  rw [toComplex_injective hx] at hodd
  exact hodd (dvd_zero _)

theorem ne_zero_of_oddAt {k : ℕ} {t : ℂ} (h : OddAt k t) : t ≠ 0 := by
  rintro rfl; exact not_oddAt_zero k h

theorem le_pivot_of_mem_oddSet {M : Mat n} (hM : M ∈ U n) (h : M ≠ 1) {r : Fin n}
    (hr : r ∈ oddSet M h) : r ≤ pivot M h :=
  le_pivot_of_ne_zero hM h (ne_zero_of_oddAt (mem_oddSet.mp hr))

theorem not_oddAt_of_isDenomExp_pred {k : ℕ} {t : ℂ} (ht : t ∈ Di) (hk : 0 < k)
    (h : IsDenomExp (k - 1) t) : ¬ OddAt k t := by
  intro hodd
  have := (oddAt_iff_lde_eq ht hk (h.mono (Nat.sub_le k 1))).mp hodd
  have := lde_le h
  omega

/-! ## Case (a): `k = 0` (Corollary 2.8) -/

section Zero

variable {M : Mat n} (hM : M ∈ U n) (h : M ≠ 1) (hk : pk M h = 0)
include hM hk

theorem pivot_col_gauss (r : Fin n) : IsGaussInt (M r (pivot M h)) := by
  have hs := ldeFam_spec (v := fun r => M r (pivot M h)) fun r => hM.2 r _
  rw [← pk, hk] at hs
  exact isDenomExp_zero_iff.mp (hs r)

theorem exists_unit_entry :
    ∃ m, (∀ j, j ≠ m → M j (pivot M h) = 0) ∧ ∃ e < 4, M m (pivot M h) = I ^ e :=
  unitVec_gauss (unitVec_col hM.1 _) (pivot_col_gauss hM h hk)

/-- The index `m` of the unique non-zero entry of the pivot column. -/
noncomputable def zM : Fin n := (exists_unit_entry hM h hk).choose

/-- The exponent `e'` with `v_m = i^{e'}`. -/
noncomputable def zE' : ℕ := (exists_unit_entry hM h hk).choose_spec.2.choose

/-- The exponent `e` with `i^e i^{e'} = 1`. -/
noncomputable def zE : ℕ := (4 - zE' hM h hk) % 4

theorem zM_spec_zero : ∀ j, j ≠ zM hM h hk → M j (pivot M h) = 0 :=
  (exists_unit_entry hM h hk).choose_spec.1

theorem zE'_lt : zE' hM h hk < 4 := (exists_unit_entry hM h hk).choose_spec.2.choose_spec.1

theorem zM_spec_eq : M (zM hM h hk) (pivot M h) = I ^ zE' hM h hk :=
  (exists_unit_entry hM h hk).choose_spec.2.choose_spec.2

theorem I_pow_zE_mul : I ^ zE hM h hk * M (zM hM h hk) (pivot M h) = 1 := by
  rw [zM_spec_eq hM h hk, zE, ← pow_add]
  have := zE'_lt hM h hk
  interval_cases zE' hM h hk <;> norm_num [pow_succ]

theorem zM_le_pivot : zM hM h hk ≤ pivot M h := by
  apply le_pivot_of_ne_zero hM h
  rw [zM_spec_eq hM h hk]
  exact pow_ne_zero _ I_ne_zero

/-- The syllable of case (a): `i_[m]^e` if `m = p`, and `X_[m,p] i_[m]^e` if `m < p`. -/
noncomputable def sylZero : FreeMonoid (Gen n) :=
  if hmp : zM hM h hk < pivot M h then
    Word.X (zM hM h hk) (pivot M h) hmp * Word.i (zM hM h hk) ^ zE hM h hk
  else Word.i (zM hM h hk) ^ zE hM h hk

theorem sylZero_mul_apply (r c : Fin n) :
    (interp n (sylZero hM h hk) * M) r c =
      if zM hM h hk < pivot M h then
        (if r = zM hM h hk then M (pivot M h) c
         else if r = pivot M h then I ^ zE hM h hk * M (zM hM h hk) c else M r c)
      else (if r = zM hM h hk then I ^ zE hM h hk * M (zM hM h hk) c else M r c) := by
  unfold sylZero
  by_cases hmp : zM hM h hk < pivot M h
  · simp only [hmp, ↓reduceDIte, ↓reduceIte, map_mul, map_pow, interp_of, Matrix.mul_assoc,
      X_mul_apply, i_pow_mul_apply]
    by_cases hr1 : r = zM hM h hk <;> by_cases hr2 : r = pivot M h <;>
      simp [hr1, hr2, hmp.ne']
  · simp only [hmp, ↓reduceDIte, ↓reduceIte, map_pow, interp_of, i_pow_mul_apply]

/-- After the syllable of case (a), the pivot column is `e_p`. -/
theorem sylZero_colStd_pivot : ColStd (interp n (sylZero hM h hk) * M) (pivot M h) := by
  intro r
  have h1 := I_pow_zE_mul hM h hk
  have h0 := zM_spec_zero hM h hk
  rw [sylZero_mul_apply]
  split_ifs with hmp hr1 hr2 hr3
  · rw [h0 _ hmp.ne', Matrix.one_apply_ne (by rw [hr1]; exact hmp.ne)]
  · rw [hr2, h1, Matrix.one_apply_eq]
  · rw [h0 r hr1, Matrix.one_apply_ne hr2]
  · have : zM hM h hk = pivot M h := le_antisymm (zM_le_pivot hM h hk) (not_lt.mp hmp)
    rw [hr3, h1, this, Matrix.one_apply_eq]
  · rw [h0 r hr3, Matrix.one_apply_ne]
    have : zM hM h hk = pivot M h := le_antisymm (zM_le_pivot hM h hk) (not_lt.mp hmp)
    rw [← this]; exact hr3

/-- The syllable of case (a) does not change the columns to the right of the pivot. -/
theorem sylZero_colStd_right {c : Fin n} (hc : pivot M h < c) :
    ColStd (interp n (sylZero hM h hk) * M) c := by
  have hstd := colStd_of_pivot_lt h hc
  have hm := zM_le_pivot hM h hk
  intro r
  rw [sylZero_mul_apply]
  split_ifs with hmp hr1 hr2 hr3 <;> simp only [hstd _, Matrix.one_apply] <;>
    split_ifs <;> simp_all <;> subst_vars <;> exact absurd hc (by simp_all [not_lt.mpr])

end Zero

/-! ## Case (b): `k > 0` (Lemma 2.10) -/

section Pos

variable {M : Mat n} (hM : M ∈ U n) (h : M ≠ 1) (hk : 0 < pk M h)
include hM hk

theorem oddSet_even : Even (oddSet M h).card := by
  have := even_card_oddAt (unitVec_col hM.1 (pivot M h)) (fun r => hM.2 r _) hk
  convert this using 2
  ext r
  simp [mem_oddSet, pk]

theorem oddSet_nonempty : (oddSet M h).Nonempty := by
  have hD : ∀ r, M r (pivot M h) ∈ Di := fun r => hM.2 r _
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨pivot M h, Finset.mem_univ _⟩
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup _ hne fun r => lde (M r (pivot M h))
  rw [← ldeFam_eq_sup hD] at hr
  refine ⟨r, mem_oddSet.mpr ?_⟩
  rw [oddAt_iff_lde_eq (hD r) hk (ldeFam_spec hD r)]
  exact hr.symm

theorem two_le_card_oddSet : 2 ≤ (oddSet M h).card := by
  have h1 := (oddSet_nonempty hM h hk).card_pos
  obtain ⟨m, hm⟩ := oddSet_even hM h hk
  omega

/-- The index `j` of the first odd entry. -/
noncomputable def pj : Fin n := (oddSet M h).min' (oddSet_nonempty hM h hk)

theorem pj_mem : pj hM h hk ∈ oddSet M h := Finset.min'_mem _ _

theorem erase_pj_nonempty : ((oddSet M h).erase (pj hM h hk)).Nonempty := by
  rw [← Finset.card_pos, Finset.card_erase_of_mem (pj_mem hM h hk)]
  have := two_le_card_oddSet hM h hk
  omega

/-- The index `l` of the second odd entry. -/
noncomputable def pl : Fin n := ((oddSet M h).erase (pj hM h hk)).min' (erase_pj_nonempty hM h hk)

theorem pl_mem_erase : pl hM h hk ∈ (oddSet M h).erase (pj hM h hk) := Finset.min'_mem _ _

theorem pl_mem : pl hM h hk ∈ oddSet M h := Finset.mem_of_mem_erase (pl_mem_erase hM h hk)

theorem pj_lt_pl : pj hM h hk < pl hM h hk :=
  lt_of_le_of_ne (Finset.min'_le _ _ (pl_mem hM h hk))
    (Finset.ne_of_mem_erase (pl_mem_erase hM h hk)).symm

/-- The property required of `q` in Lemma 2.10. -/
def QProp (q : ℕ) : Prop :=
  IsDenomExp (pk M h - 1)
      (κbar * (M (pj hM h hk) (pivot M h) + I ^ q * M (pl hM h hk) (pivot M h))) ∧
    IsDenomExp (pk M h - 1)
      (κbar * (M (pj hM h hk) (pivot M h) - I ^ q * M (pl hM h hk) (pivot M h)))

open Classical in
/-- The exponent `q ∈ {0,1}` of Lemma 2.10. -/
noncomputable def pq : ℕ := if QProp hM h hk 0 then 0 else 1

theorem pq_spec : QProp hM h hk (pq hM h hk) := by
  obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_lt hk
  rw [zero_add] at hk'
  have hj := mem_oddSet.mp (pj_mem hM h hk)
  have hl := mem_oddSet.mp (pl_mem hM h hk)
  rw [hk'] at hj hl
  obtain ⟨q, hq, hP⟩ := row_operation_core hj hl
  have hP' : QProp hM h hk q := by
    unfold QProp; rw [hk', Nat.add_sub_cancel]; exact hP
  unfold pq
  split_ifs with h0
  · exact h0
  · interval_cases q
    · exact absurd hP' h0
    · exact hP'

/-- The syllable of case (b): `K†_[j,l] i_[l]^q`. -/
noncomputable def sylPos : FreeMonoid (Gen n) := sylK (pj_lt_pl hM h hk) (pq hM h hk)

theorem sylPos_mul_apply (r c : Fin n) :
    (interp n (sylPos hM h hk) * M) r c =
      if r = pj hM h hk then
        κbar * (M (pj hM h hk) c + I ^ pq hM h hk * M (pl hM h hk) c)
      else if r = pl hM h hk then
        κbar * (M (pj hM h hk) c - I ^ pq hM h hk * M (pl hM h hk) c)
      else M r c :=
  sylK_mul_apply _ _ _ _ _

/-- The syllable of case (b) does not change the columns to the right of the pivot. -/
theorem sylPos_colStd_right {c : Fin n} (hc : pivot M h < c) :
    ColStd (interp n (sylPos hM h hk) * M) c := by
  have hstd := colStd_of_pivot_lt h hc
  have hj : pj hM h hk ≠ c :=
    (lt_of_le_of_lt (le_pivot_of_mem_oddSet hM h (pj_mem hM h hk)) hc).ne
  have hl : pl hM h hk ≠ c :=
    (lt_of_le_of_lt (le_pivot_of_mem_oddSet hM h (pl_mem hM h hk)) hc).ne
  intro r
  rw [sylPos_mul_apply, hstd, hstd, Matrix.one_apply_ne hj, Matrix.one_apply_ne hl]
  split_ifs with h1 h2
  · rw [h1, Matrix.one_apply_ne hj]; ring
  · rw [h2, Matrix.one_apply_ne hl]; ring
  · exact hstd r

/-- After the syllable of case (b), `k` is still a denominator exponent of the pivot column. -/
theorem sylPos_isDenomExp (r : Fin n) :
    IsDenomExp (pk M h) ((interp n (sylPos hM h hk) * M) r (pivot M h)) := by
  have hspec := ldeFam_spec (v := fun r => M r (pivot M h)) fun r => hM.2 r _
  have hq := pq_spec hM h hk
  rw [sylPos_mul_apply]
  split_ifs
  · exact hq.1.mono (Nat.sub_le _ _)
  · exact hq.2.mono (Nat.sub_le _ _)
  · exact hspec r

open Classical in
/-- After the syllable of case (b), the odd entries form a proper subset of the old ones. -/
theorem sylPos_oddAt_ssubset (hM' : interp n (sylPos hM h hk) * M ∈ U n) :
    (Finset.univ.filter fun r =>
        OddAt (pk M h) ((interp n (sylPos hM h hk) * M) r (pivot M h))) ⊂ oddSet M h := by
  classical
  have hq := pq_spec hM h hk
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨pj hM h hk, pj_mem hM h hk, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine not_oddAt_of_isDenomExp_pred (hM'.2 _ _) hk ?_
    rw [sylPos_mul_apply]
    simp only [↓reduceIte]
    exact hq.1
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    have hjl := (pj_lt_pl hM h hk).ne
    by_cases h1 : r = pj hM h hk
    · subst h1
      refine absurd hr (not_oddAt_of_isDenomExp_pred (hM'.2 _ _) hk ?_)
      rw [sylPos_mul_apply]
      simp only [↓reduceIte]
      exact hq.1
    by_cases h2 : r = pl hM h hk
    · subst h2
      refine absurd hr (not_oddAt_of_isDenomExp_pred (hM'.2 _ _) hk ?_)
      rw [sylPos_mul_apply]
      simp only [hjl.symm, ↓reduceIte]
      exact hq.2
    rw [sylPos_mul_apply] at hr
    simp only [h1, h2, ↓reduceIte] at hr
    exact mem_oddSet.mpr hr

end Pos

/-! ## The level decreases (Theorem 2.16, termination) -/

theorem levelLT_zero {a b c : ℕ} (h : 0 < a ∨ 0 < b ∨ 0 < c) : LevelLT (0, 0, 0) (a, b, c) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))
    · exact Prod.Lex.right _ (Prod.Lex.left _ _ hb)
  · exact Prod.Lex.left _ _ ha

theorem oddAt_zero_I_pow {e : ℕ} (he : e < 4) : OddAt 0 (I ^ e) := by
  refine ⟨ig ^ e, by rw [map_pow, toComplex_ig, pow_zero, one_mul], ?_⟩
  interval_cases e <;> decide

/-- Level comparison in case (a). -/
theorem level_lt_case_zero {M M' : Mat n} (hM : M ∈ U n) (h : M ≠ 1) (hk : pk M h = 0)
    (hright : ∀ c, pivot M h < c → ColStd M' c) (hp : ColStd M' (pivot M h)) :
    LevelLT (level M') (level M) := by
  rw [level_of_ne_one h]
  by_cases h' : M' = 1
  · rw [level]
    simp only [h', ↓reduceDIte]
    refine levelLT_zero (Or.inr (Or.inr (Finset.card_pos.mpr ⟨zM hM h hk, ?_⟩)))
    rw [mem_oddSet, hk, zM_spec_eq hM h hk]
    exact oddAt_zero_I_pow (zE'_lt hM h hk)
  · rw [level_of_ne_one h']
    apply Prod.Lex.left
    have hle := pivot_le_of h' hright
    have hne : pivot M' h' ≠ pivot M h := fun heq => not_colStd_pivot h' (heq ▸ hp)
    exact lt_of_le_of_ne hle (Fin.val_injective.ne hne)

open Classical in
/-- Level comparison in case (b). -/
theorem level_lt_case_pos {M M' : Mat n} (h : M ≠ 1) (hk : 0 < pk M h)
    (hright : ∀ c, pivot M h < c → ColStd M' c)
    (hden : ∀ r, IsDenomExp (pk M h) (M' r (pivot M h)))
    (hsub : (Finset.univ.filter fun r => OddAt (pk M h) (M' r (pivot M h))) ⊂ oddSet M h) :
    LevelLT (level M') (level M) := by
  rw [level_of_ne_one h]
  by_cases h' : M' = 1
  · rw [level]
    simp only [h', ↓reduceDIte]
    exact levelLT_zero (Or.inr (Or.inl hk))
  rw [level_of_ne_one h']
  have hle := pivot_le_of h' hright
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Prod.Lex.left _ _ hlt
  have hkle : pk M' h' ≤ pk M h := by
    unfold pk; rw [heq]; exact ldeFam_le hden
  rw [show (pivot M' h').val = (pivot M h).val by rw [heq]]
  rcases lt_or_eq_of_le hkle with hklt | hkeq
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ hklt)
  apply Prod.Lex.right
  rw [hkeq]
  apply Prod.Lex.right
  have : oddSet M' h' = Finset.univ.filter fun r => OddAt (pk M h) (M' r (pivot M h)) := by
    ext r; simp [mem_oddSet, hkeq, heq]
  rw [this]
  exact Finset.card_lt_card hsub

/-! ## Algorithm 2.14 -/

/-- The syllable `S⃗` chosen in step 3 of Algorithm 2.14. -/
noncomputable def syl (M : Mat n) (hM : M ∈ U n) (h : M ≠ 1) : FreeMonoid (Gen n) :=
  if hk : pk M h = 0 then sylZero hM h hk else sylPos hM h (Nat.pos_of_ne_zero hk)

/-- Applying the syllable strictly decreases the level (proof of Theorem 2.16). -/
theorem syl_level_lt {M : Mat n} (hM : M ∈ U n) (h : M ≠ 1) :
    LevelLT (level (interp n (syl M hM h) * M)) (level M) := by
  have hM' : interp n (syl M hM h) * M ∈ U n := mul_mem_U (interp_mem_U _) hM
  unfold syl at hM' ⊢
  split_ifs at hM' ⊢ with hk
  · exact level_lt_case_zero hM h hk (fun c hc => sylZero_colStd_right hM h hk hc)
      (sylZero_colStd_pivot hM h hk)
  · have hk' := Nat.pos_of_ne_zero hk
    exact level_lt_case_pos h hk' (fun c hc => sylPos_colStd_right hM h hk' hc)
      (sylPos_isDenomExp hM h hk') (sylPos_oddAt_ssubset hM h hk' hM')

open Classical in
/-- The *normal word* of `M` (Definition 3.3): the concatenation `N_m ⋯ N_1` of the
syllables produced by Algorithm 2.14 on input `M`. -/
noncomputable def normal (M : Mat n) : FreeMonoid (Gen n) :=
  if h : M ∈ U n ∧ M ≠ 1 then normal (interp n (syl M h.1 h.2) * M) * syl M h.1 h.2 else 1
termination_by level M
decreasing_by exact syl_level_lt h.1 h.2

/-- **Theorem 2.16.** Algorithm 2.14 is correct: `⟦normal M⟧ · M = I`. -/
theorem normal_spec (M : Mat n) (hM : M ∈ U n) : interp n (normal M) * M = 1 := by
  rw [normal]
  split_ifs with h
  · rw [map_mul, Matrix.mul_assoc]
    exact normal_spec _ (mul_mem_U (interp_mem_U _) hM)
  · have : M = 1 := by
      by_contra h1; exact h ⟨hM, h1⟩
    simp [this]
termination_by level M
decreasing_by exact syl_level_lt hM (fun h1 => by simp_all)

/-- **Lemma 2.12** (matrix decomposition): for `M ∈ U_n(𝔻[i])` there is a product `G` of
one- and two-level matrices of types `X`, `K†` and `i` with `G M = I`. -/
theorem matrix_decomposition {M : Mat n} (hM : M ∈ U n) :
    ∃ w : FreeMonoid (Gen n), interp n w * M = 1 :=
  ⟨normal M, normal_spec M hM⟩

/-! ## Corollary 2.13 -/

/-- Every word has an inverse word, using `X⁻¹ = X`, `K⁻¹ = K⁷` and `i⁻¹ = i³`. -/
theorem exists_inv_word (w : FreeMonoid (Gen n)) : ∃ u, interp n u * interp n w = 1 := by
  induction w using FreeMonoid.inductionOn with
  | one => exact ⟨1, by simp⟩
  | of g =>
    cases g with
    | X j l hjl =>
      refine ⟨Word.X j l hjl, ?_⟩
      have := rel_sound (Rel.r2 hjl)
      rw [map_pow, map_one, sq] at this
      exact this
    | K j l hjl =>
      refine ⟨Word.K j l hjl ^ 7, ?_⟩
      have := rel_sound (Rel.r3 hjl)
      rw [map_pow, map_one] at this
      rw [map_pow, ← pow_succ]
      exact this
    | i j =>
      refine ⟨Word.i j ^ 3, ?_⟩
      have := rel_sound (Rel.r1 (n := n) j)
      rw [map_pow, map_one] at this
      rw [map_pow, ← pow_succ]
      exact this
  | mul x y hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    refine ⟨v * u, ?_⟩
    rw [map_mul, map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (interp n u), hu,
      Matrix.one_mul, hv]

/-- **Corollary 2.13** (generation): every element of `U_n(𝔻[i])` is the value of a word. -/
theorem mem_range_of_mem_U {M : Mat n} (hM : M ∈ U n) : M ∈ Set.range (interp n) := by
  obtain ⟨u, hu⟩ := exists_inv_word (normal M)
  refine ⟨u, ?_⟩
  calc interp n u = interp n u * (interp n (normal M) * M) := by
        rw [normal_spec M hM, Matrix.mul_one]
    _ = M := by rw [← Matrix.mul_assoc, hu, Matrix.one_mul]

/-- **Corollary 2.13.** The generators generate exactly `U_n(𝔻[i])`. -/
theorem range_interp : Set.range (interp n) = U n :=
  Set.Subset.antisymm (by rintro _ ⟨w, rfl⟩; exact interp_mem_U w)
    fun _ hM => mem_range_of_mem_U hM

end UnDi
