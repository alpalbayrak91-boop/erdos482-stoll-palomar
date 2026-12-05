/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos482Stoll.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace Erdos482.Explicit

open Erdos482

/-- Stoll [St05, Theorem 1.3]. -/
theorem stoll_explicit_proof (g : ℕ) (hg : 2 ≤ g) (t : ℝ)
    (ht : 1 ≤ t) (htg : t < g) (ε : ℝ)
    (hεlo : -1 / (g : ℝ) ≤ ε)
    (hεhi : ε < ((g : ℝ) + 1) * ((g : ℝ) - 2) / g) :
    let a := (g : ℝ) / (((g : ℝ) - 1) * (t + g))
    let b := ((g : ℝ) - 1) * (t + g)
    ∀ n : ℕ,
      generalRecurrence g a b ε (2 * n + 2) -
          (g : ℤ) * generalRecurrence g a b ε (2 * n) =
        ⌊t * (g : ℝ) ^ n⌋ - (g : ℤ) * ⌊t * (g : ℝ) ^ n / g⌋ := by
  intro a b
  have hg2 : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hg_pos : (0 : ℝ) < (g : ℝ) := by linarith
  have hg_ne : (g : ℝ) ≠ 0 := ne_of_gt hg_pos
  have hg1_pos : (0 : ℝ) < (g : ℝ) - 1 := by linarith
  have hg1_ne : (g : ℝ) - 1 ≠ 0 := ne_of_gt hg1_pos
  have htg_pos : (0 : ℝ) < t + (g : ℝ) := by linarith
  have hb_pos : (0 : ℝ) < b := mul_pos hg1_pos htg_pos
  have hεlo' : (-1 : ℝ) ≤ (g : ℝ) * ε := by
    have h1 := mul_le_mul_of_nonneg_left hεlo (le_of_lt hg_pos)
    have h2 : (g : ℝ) * (-1 / (g : ℝ)) = -1 := by field_simp
    linarith
  have hεhi' : (g : ℝ) * ε < ((g : ℝ) + 1) * ((g : ℝ) - 2) := by
    have h1 := mul_lt_mul_of_pos_left hεhi hg_pos
    have h2 : (g : ℝ) * (((g : ℝ) + 1) * ((g : ℝ) - 2) / (g : ℝ)) = ((g : ℝ) + 1) * ((g : ℝ) - 2) := by
      field_simp
    linarith
  let S : ℕ → ℤ := fun k => ∑ i ∈ Finset.range k, (g : ℤ) ^ i
  have hS : ∀ k : ℕ, ((g : ℝ) - 1) * (S k : ℝ) = (g : ℝ) ^ k - 1 := by
    intro k
    induction k with
    | zero => simp [S]
    | succ k ih =>
      simp only [S, Finset.sum_range_succ, Int.cast_add, Int.cast_pow, Int.cast_natCast]
      rw [mul_add, ih, pow_succ]
      ring
  have h_even : ∀ k : ℕ,
      generalRecurrence g a b ε (2 * k) = ⌊t * (g : ℝ) ^ k / (g : ℝ)⌋ + (g : ℤ) ^ k := by
    intro k
    induction k with
    | zero =>
      have h0 : ⌊t / (g : ℝ)⌋ = 0 := by
        rw [Int.floor_eq_zero_iff]
        exact ⟨div_nonneg (by linarith) (le_of_lt hg_pos), (div_lt_one hg_pos).mpr htg⟩
      simp [generalRecurrence, h0]
    | succ k ih =>
      have h_odd : generalRecurrence g a b ε (2 * k + 1) = S k := by
        have hev : Even (2 * k) := even_two_mul k
        rw [generalRecurrence, ite_eq_left hev, ih]
        rw [Int.floor_eq_iff]
        have hSb : (S k : ℝ) * b = t * (g : ℝ) ^ k + (g : ℝ) ^ (k + 1) - t - (g : ℝ) := by
          dsimp only [b]
          calc
            (S k : ℝ) * (((g : ℝ) - 1) * (t + (g : ℝ)))
                = (((g : ℝ) - 1) * (S k : ℝ)) * (t + (g : ℝ)) := by ring
            _ = ((g : ℝ) ^ k - 1) * (t + (g : ℝ)) := by rw [hS k]
            _ = t * (g : ℝ) ^ k + (g : ℝ) ^ (k + 1) - t - (g : ℝ) := by rw [pow_succ]; ring
        have hfl_lo : t * (g : ℝ) ^ k - (g : ℝ) <
            (g : ℝ) * (⌊t * (g : ℝ) ^ k / (g : ℝ)⌋ : ℝ) := by
          have h := mul_lt_mul_of_pos_left (Int.sub_one_lt_floor (t * (g : ℝ) ^ k / (g : ℝ))) hg_pos
          have hcancel : (g : ℝ) * (t * (g : ℝ) ^ k / (g : ℝ) - 1) = t * (g : ℝ) ^ k - (g : ℝ) := by
            field_simp
          linarith
        have hfl_hi : (g : ℝ) * (⌊t * (g : ℝ) ^ k / (g : ℝ)⌋ : ℝ) ≤ t * (g : ℝ) ^ k := by
          have h := mul_le_mul_of_nonneg_left (Int.floor_le (t * (g : ℝ) ^ k / (g : ℝ))) (le_of_lt hg_pos)
          have hcancel : (g : ℝ) * (t * (g : ℝ) ^ k / (g : ℝ)) = t * (g : ℝ) ^ k := by
            field_simp
          linarith
        have hcast : ((⌊t * (g : ℝ) ^ k / (g : ℝ)⌋ + (g : ℤ) ^ k : ℤ) : ℝ) =
            (⌊t * (g : ℝ) ^ k / (g : ℝ)⌋ : ℝ) + (g : ℝ) ^ k := by
          push_cast; rfl
        have ha_eq : a * (((⌊t * (g : ℝ) ^ k / (g : ℝ)⌋ + (g : ℤ) ^ k : ℤ) : ℝ) + ε) =
            ((g : ℝ) * ((⌊t * (g : ℝ) ^ k / (g : ℝ)⌋ : ℝ) + (g : ℝ) ^ k + ε)) / b := by
          rw [hcast]
          dsimp only [a, b]
          ring
        rw [ha_eq, le_div_iff₀ hb_pos, div_lt_iff₀ hb_pos]
        constructor
        · have hgpow : (g : ℝ) * (g : ℝ) ^ k = (g : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
          linarith
        · have hgpow : (g : ℝ) * (g : ℝ) ^ k = (g : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
          have hb_expand : ((S k : ℝ) + 1) * b =
              t * (g : ℝ) ^ k + (g : ℝ) ^ (k + 1) + ((g : ℝ) - 2) * (t + (g : ℝ)) := by
            calc
              ((S k : ℝ) + 1) * b = (S k : ℝ) * b + b := by ring
              _ = (t * (g : ℝ) ^ k + (g : ℝ) ^ (k + 1) - t - (g : ℝ)) +
                    ((g : ℝ) - 1) * (t + (g : ℝ)) := by rw [hSb]
              _ = t * (g : ℝ) ^ k + (g : ℝ) ^ (k + 1) + ((g : ℝ) - 2) * (t + (g : ℝ)) := by ring
          nlinarith
      have h2k2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      have hnot_ev : ¬ Even (2 * k + 1) := by
        rw [Nat.not_even_iff_odd]
        exact odd_two_mul_add_one k
      rw [h2k2, generalRecurrence, ite_eq_right hnot_ev, h_odd]
      have harg : b * ((S k : ℝ) + 1 / ((g : ℝ) - 1)) =
          t * (g : ℝ) ^ (k + 1) / (g : ℝ) + (((g : ℤ) ^ (k + 1) : ℤ) : ℝ) := by
        have hmul : b * ((S k : ℝ) + 1 / ((g : ℝ) - 1)) =
            (t + (g : ℝ)) * (((g : ℝ) - 1) * (S k : ℝ) + 1) := by
          dsimp only [b]
          field_simp [hg1_ne]
        rw [hmul, hS k]
        push_cast
        rw [pow_succ]
        field_simp [hg_ne]
        ring
      rw [harg, Int.floor_add_intCast]
  intro n
  have h1 := h_even (n + 1)
  have h0 := h_even n
  have h2n2 : 2 * n + 2 = 2 * (n + 1) := by ring
  have hdiv : t * (g : ℝ) ^ (n + 1) / (g : ℝ) = t * (g : ℝ) ^ n := by
    rw [pow_succ]
    field_simp [hg_ne]
  rw [h2n2, h1, h0, hdiv]
  ring

end Erdos482.Explicit
