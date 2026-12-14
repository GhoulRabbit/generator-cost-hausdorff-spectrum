import StrongCostMass
import Mathlib.Tactic.FieldSimp

/-!
# Quantitative gap from an individual short obstruction
-/
namespace StrongCost
noncomputable section

theorem first_gap (s d : ℕ) (h : s < d) :
    1 / ((s:ℝ)+1) ≤ 1 - (s:ℝ)/d := by
  have a : (s:ℝ)+1 ≤ d := by exact_mod_cast h
  have u : (0:ℝ) < d := by linarith [(show (0:ℝ) ≤ s by positivity)]
  have i := div_le_div_of_nonneg_left (show 0 ≤ (s:ℝ) by positivity) (by positivity) a
  have r : 1 / ((s:ℝ)+1) + s / ((s:ℝ)+1) = 1 := by rw [← add_div,add_comm,div_self (by positivity)]
  linarith

theorem rank_gap (s k : ℕ) (hk : 0 < k) (hs : k ≤ s) (x y : ℕ) (loss : y < x) :
    1 / ((s:ℝ)+1) ≤ ((x:ℝ)-y)/k := by
  have a : (y:ℝ)+1 ≤ x := by exact_mod_cast loss
  have h : (k:ℝ) ≤ s := by exact_mod_cast hs
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (by linarith : 1 ≤ (x:ℝ)-y)
    (by positivity : 0 ≤ (s:ℝ)+1)]

theorem digit_floor (n s : ℕ) (hn : n ≤ s) :
    (1/8:ℝ)^s ≤ (1/4:ℝ)^n * (1/((s:ℝ)+1)) := by
  have r : (s:ℝ)+1 ≤ 2^s := by
    exact_mod_cast (show s+1 ≤ 2^s from Nat.lt_two_pow_self)
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (1/8:ℝ)^s * 2^s := mul_le_mul_of_nonneg_left r (by positivity)
    _ = (1/4:ℝ)^s := by rw [← mul_pow]; norm_num
    _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn

theorem weighted_loss {ι : Type*} (w a : ι → ℝ) (s : ℕ)
    (pos : ∀ i, 0 ≤ w i) (nonneg : ∀ i, 0 ≤ a i)
    (sum : Summable (fun i => w i * a i))
    (localLoss : ∃ i, ∃ n : ℕ, n ≤ s ∧ (1/4:ℝ)^n ≤ w i ∧ 1 / ((s:ℝ)+1) ≤ a i) :
    (1/8:ℝ)^s ≤ ∑' i, w i * a i := by
  obtain ⟨i,n,h,hw,ha⟩ := localLoss
  exact (digit_floor n s h).trans ((mul_le_mul hw ha (by positivity) (pos i)).trans
    (sum.le_tsum i (fun j _ => mul_nonneg (pos j) (nonneg j))))

def gap (k s : ℕ) : ℝ := (1/8:ℝ)^s / (11/2 * k)

theorem gap_pos (k s : ℕ) (h : 0 < k) : 0 < gap k s := by unfold gap; positivity

theorem bounded_spectrum {ι : Type*} (w a : ι → ℝ) (s k : ℕ) (hk : 0 < k)
    (pos : ∀ i, 0 ≤ w i) (nonneg : ∀ i, 0 ≤ a i)
    (sum : Summable (fun i => w i * a i))
    (short : ∀ i, a i ≠ 0 →
      ∃ j, ∃ n : ℕ, n ≤ s ∧ (1/4:ℝ)^n ≤ w j ∧ 1 / ((s:ℝ)+1) ≤ a j)
    (x : ℝ) (ratio : (11/2:ℝ)*k*(1-x) = ∑' i, w i*a i) :
    x = 1 ∨ x ≤ 1 - gap k s := by
  by_cases e : ∀ i, a i = 0
  · simp only [e,mul_zero,tsum_zero] at ratio
    have hp : (11/2:ℝ)*k ≠ 0 := by positivity
    exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp ratio).resolve_left hp)).symm
  · push_neg at e
    obtain ⟨i,hi⟩ := e
    have l := weighted_loss w a s pos nonneg sum (short i hi)
    rw [← ratio] at l
    have h : gap k s ≤ 1-x := by
      rw [gap,div_le_iff₀ (by positivity)]
      linarith
    exact Or.inr (by linarith)

end
end StrongCost

#print axioms StrongCost.first_gap
#print axioms StrongCost.rank_gap
#print axioms StrongCost.digit_floor
#print axioms StrongCost.weighted_loss
#print axioms StrongCost.gap_pos
#print axioms StrongCost.bounded_spectrum
