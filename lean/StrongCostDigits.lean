import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

open Filter Topology

/-!
# Real coding by three independently chosen binary series
The residual interval includes 1, represented by a constant stream of threes.
-/

namespace StrongCost

noncomputable section

def bit (b : Bool) : ℝ := if b then 1 else 0

def part (u : ℕ → Bool) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, bit (u j) * (1/4 : ℝ)^(j+1)

def weight (u : ℕ → Bool) : ℝ := ∑' j, bit (u j) * (1/4 : ℝ)^(j+1)

theorem bit_bounds (b : Bool) : 0 ≤ bit b ∧ bit b ≤ 1 := by
  cases b <;> norm_num [bit]

theorem bit_sum (u : ℕ → Bool) :
    HasSum (fun j : ℕ => bit (u j) * (1/4 : ℝ)^(j+1)) (weight u) := by
  have h : Summable (fun j : ℕ => (1/4 : ℝ)^(j+1)) := by
    simpa only [pow_succ] using
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
        (by norm_num : (1/4:ℝ) < 1)).mul_right (1/4 : ℝ)
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) h
  · exact mul_nonneg (bit_bounds (u i)).1 (by positivity)
  · exact mul_le_of_le_one_left (by positivity) (bit_bounds (u i)).2

theorem bit_limit (u : ℕ → Bool) : Tendsto (part u) atTop (𝓝 (weight u)) :=
  (bit_sum u).tendsto_sum_nat

def tap (a x : ℝ) : Bool := decide (a ≤ 4*x)

def digit (x : ℝ) : ℝ := bit (tap 1 x) + bit (tap 2 x) + bit (tap 3 x)

def remn (x : ℝ) : ℕ → ℝ
| 0 => x
| n+1 => 4 * remn x n - digit (remn x n)

def code (a x : ℝ) (i : ℕ) : Bool := tap a (remn x i)

theorem next_bounds (x : ℝ) (h : 0 ≤ x ∧ x ≤ 1) :
    0 ≤ 4*x - digit x ∧ 4*x - digit x ≤ 1 := by
  by_cases a : 1 ≤ 4*x
  · by_cases b : 2 ≤ 4*x
    · by_cases c : 3 ≤ 4*x
      · simp only [digit,bit,tap,decide_eq_true_eq,if_pos a,if_pos b,if_pos c]
        constructor <;> linarith [h.2]
      · simp only [digit,bit,tap,decide_eq_true_eq,if_pos a,if_pos b,if_neg c]
        constructor <;> linarith
    · have c : ¬ (3 ≤ 4*x) := by linarith
      simp only [digit,bit,tap,decide_eq_true_eq,if_pos a,if_neg b,if_neg c]
      constructor <;> linarith
  · have b : ¬ (2 ≤ 4*x) := by linarith
    have c : ¬ (3 ≤ 4*x) := by linarith
    simp only [digit,bit,tap,decide_eq_true_eq,if_neg a,if_neg b,if_neg c]
    constructor <;> linarith [h.1]

theorem bounded (x : ℝ) (h : 0 ≤ x ∧ x ≤ 1) (n : ℕ) :
    0 ≤ remn x n ∧ remn x n ≤ 1 := by
  induction n with
  | zero => exact h
  | succ n ih => exact next_bounds _ ih

theorem finite_code (x : ℝ) (n : ℕ) :
    part (code 1 x) n + part (code 2 x) n + part (code 3 x) n +
      remn x n * (1/4 : ℝ)^n = x := by
  induction n with
  | zero => simp [part,remn]
  | succ n ih =>
    simp only [part,Finset.sum_range_succ,remn,digit,code,pow_succ] at *
    linarith

theorem exact_code (x : ℝ) (h : 0 ≤ x ∧ x ≤ 1) :
    weight (code 1 x) + weight (code 2 x) + weight (code 3 x) = x := by
  have r : Tendsto (fun n => remn x n * (1/4 : ℝ)^n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => mul_nonneg (bounded x h n).1 (by positivity))
      (fun n => mul_le_of_le_one_left (by positivity) (bounded x h n).2)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have f := (((bit_limit (code 1 x)).add (bit_limit (code 2 x))).add
    (bit_limit (code 3 x))).add r
  simp only [finite_code,add_zero] at f
  exact tendsto_nhds_unique f tendsto_const_nhds

end

end StrongCost

#print axioms StrongCost.bit_bounds
#print axioms StrongCost.bit_sum
#print axioms StrongCost.bit_limit
#print axioms StrongCost.next_bounds
#print axioms StrongCost.bounded
#print axioms StrongCost.finite_code
#print axioms StrongCost.exact_code
