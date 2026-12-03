import UnDi.Statement.Generators

/-!
# The relations `ℛ` (Figure 1)

Bian–Selinger, Figure 1. A word `x₁ ⋯ xₘ` is written `x₁ * ⋯ * xₘ`, and `ε` is `1`.
As in the paper, in each relation the indices are distinct, and whenever `X_[a,b]` or `K_[a,b]`
appears we have `a < b`. Each constructor takes exactly the hypotheses needed for this; any
other inequalities between indices follow from these.

The constructors are named `r1`, …, `r19` after the equation numbers in the paper.
-/

namespace UnDi

open Word

variable {n : ℕ}

/-- The relations of Figure 1 of Bian–Selinger. -/
inductive Rel (n : ℕ) : FreeMonoid (Gen n) → FreeMonoid (Gen n) → Prop where
  /-- (1) `i_[j]⁴ ∼ ε` -/
  | r1 (j : Fin n) :
      Rel n (i j ^ 4) 1
  /-- (2) `X_[j,k]² ∼ ε` -/
  | r2 {j k : Fin n} (hjk : j < k) :
      Rel n (X j k hjk ^ 2) 1
  /-- (3) `K_[j,k]⁸ ∼ ε` -/
  | r3 {j k : Fin n} (hjk : j < k) :
      Rel n (K j k hjk ^ 8) 1
  /-- (4) `i_[j] i_[k] ∼ i_[k] i_[j]` -/
  | r4 {j k : Fin n} (hjk : j ≠ k) :
      Rel n (i j * i k) (i k * i j)
  /-- (5) `i_[j] X_[k,l] ∼ X_[k,l] i_[j]` -/
  | r5 {j k l : Fin n} (hkl : k < l) (hjk : j ≠ k) (hjl : j ≠ l) :
      Rel n (i j * X k l hkl) (X k l hkl * i j)
  /-- (6) `i_[j] K_[k,l] ∼ K_[k,l] i_[j]` -/
  | r6 {j k l : Fin n} (hkl : k < l) (hjk : j ≠ k) (hjl : j ≠ l) :
      Rel n (i j * K k l hkl) (K k l hkl * i j)
  /-- (7) `X_[j,k] X_[l,m] ∼ X_[l,m] X_[j,k]` -/
  | r7 {j k l m : Fin n} (hjk : j < k) (hlm : l < m)
      (hjl : j ≠ l) (hjm : j ≠ m) (hkl : k ≠ l) (hkm : k ≠ m) :
      Rel n (X j k hjk * X l m hlm) (X l m hlm * X j k hjk)
  /-- (8) `X_[j,k] K_[l,m] ∼ K_[l,m] X_[j,k]` -/
  | r8 {j k l m : Fin n} (hjk : j < k) (hlm : l < m)
      (hjl : j ≠ l) (hjm : j ≠ m) (hkl : k ≠ l) (hkm : k ≠ m) :
      Rel n (X j k hjk * K l m hlm) (K l m hlm * X j k hjk)
  /-- (9) `K_[j,k] K_[l,m] ∼ K_[l,m] K_[j,k]` -/
  | r9 {j k l m : Fin n} (hjk : j < k) (hlm : l < m)
      (hjl : j ≠ l) (hjm : j ≠ m) (hkl : k ≠ l) (hkm : k ≠ m) :
      Rel n (K j k hjk * K l m hlm) (K l m hlm * K j k hjk)
  /-- (10) `i_[k] X_[j,k] ∼ X_[j,k] i_[j]` -/
  | r10 {j k : Fin n} (hjk : j < k) :
      Rel n (i k * X j k hjk) (X j k hjk * i j)
  /-- (11) `X_[k,l] X_[j,k] ∼ X_[j,k] X_[j,l]` -/
  | r11 {j k l : Fin n} (hjk : j < k) (hkl : k < l) :
      Rel n (X k l hkl * X j k hjk) (X j k hjk * X j l (hjk.trans hkl))
  /-- (12) `X_[j,l] X_[k,l] ∼ X_[k,l] X_[j,k]` -/
  | r12 {j k l : Fin n} (hjk : j < k) (hkl : k < l) :
      Rel n (X j l (hjk.trans hkl) * X k l hkl) (X k l hkl * X j k hjk)
  /-- (13) `K_[k,l] X_[j,k] ∼ X_[j,k] K_[j,l]` -/
  | r13 {j k l : Fin n} (hjk : j < k) (hkl : k < l) :
      Rel n (K k l hkl * X j k hjk) (X j k hjk * K j l (hjk.trans hkl))
  /-- (14) `K_[j,l] X_[k,l] ∼ X_[k,l] K_[j,k]` -/
  | r14 {j k l : Fin n} (hjk : j < k) (hkl : k < l) :
      Rel n (K j l (hjk.trans hkl) * X k l hkl) (X k l hkl * K j k hjk)
  /-- (15) `K_[j,k] i_[k]² ∼ X_[j,k] K_[j,k]` -/
  | r15 {j k : Fin n} (hjk : j < k) :
      Rel n (K j k hjk * i k ^ 2) (X j k hjk * K j k hjk)
  /-- (16) `K_[j,k] i_[k]³ ∼ i_[k] K_[j,k] i_[k] K_[j,k]` -/
  | r16 {j k : Fin n} (hjk : j < k) :
      Rel n (K j k hjk * i k ^ 3) (i k * K j k hjk * i k * K j k hjk)
  /-- (17) `K_[j,k] i_[j] i_[k] ∼ i_[j] i_[k] K_[j,k]` -/
  | r17 {j k : Fin n} (hjk : j < k) :
      Rel n (K j k hjk * i j * i k) (i j * i k * K j k hjk)
  /-- (18) `K_[j,k]² i_[j] i_[k] ∼ ε` -/
  | r18 {j k : Fin n} (hjk : j < k) :
      Rel n (K j k hjk ^ 2 * i j * i k) 1
  /-- (19) `K_[j,k] K_[l,m] K_[j,l] K_[k,m] ∼ K_[j,l] K_[k,m] K_[j,k] K_[l,m]`
  (the remaining distinctness conditions follow from `j < l < m`). -/
  | r19 {j k l m : Fin n} (hjk : j < k) (hlm : l < m) (hjl : j < l) (hkm : k < m)
      (hkl : k ≠ l) :
      Rel n (K j k hjk * K l m hlm * K j l hjl * K k m hkm)
        (K j l hjl * K k m hkm * K j k hjk * K l m hlm)

end UnDi
