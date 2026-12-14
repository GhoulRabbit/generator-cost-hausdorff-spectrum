import StrongCostLimit

/-!
# Pulling a filtration back through an epimorphism
The extra separating observation can have any sublinear length.
-/
namespace StrongCost
open Filter Topology

theorem ratio_bound (n N a b e : ℝ) (hn : 0 < n) (h : n ≤ N) (u : N ≤ n+e)
    (pos : 0 ≤ a) (short : a ≤ n) (low : a ≤ b) (high : b ≤ a+e) :
    |b / N - a / n| ≤ e / n := by
  have p : 0 < N := hn.trans_le h
  have r : 0 ≤ e := by linarith
  rw [abs_le]
  constructor
  · have g : (a-e)/n ≤ b/N := by
      rw [div_le_div_iff₀ hn p]
      have l := mul_le_mul_of_nonneg_left u pos
      have x := mul_le_mul_of_nonneg_right low hn.le
      have y := mul_le_mul_of_nonneg_right (short.trans h) r
      linarith
    rw [sub_div] at g
    linarith
  · have g := (div_le_div_of_nonneg_left (pos.trans low) hn h).trans
      (div_le_div_of_nonneg_right high hn.le)
    rw [add_div] at g
    linarith

theorem pulled_limit (n N a b e : ℕ → ℝ) (x : ℝ)
    (sublinear : Tendsto (fun j => e j / n j) atTop (𝓝 0))
    (source : Tendsto (fun j => a j / n j) atTop (𝓝 x))
    (h : ∀ᶠ j in atTop, 0 < n j ∧ n j ≤ N j ∧ N j ≤ n j + e j ∧
      0 ≤ a j ∧ a j ≤ n j ∧ a j ≤ b j ∧ b j ≤ a j + e j) :
    Tendsto (fun j => b j / N j) atTop (𝓝 x) := by
  refine regular_refinement _ _ _ x source sublinear ?_
  filter_upwards [h] with j g
  obtain ⟨hn,hu,hv,hx,hy,hl,ht⟩ := g
  exact ratio_bound _ _ _ _ _ hn hu hv hx hy hl ht

end StrongCost

#print axioms StrongCost.ratio_bound
#print axioms StrongCost.pulled_limit
