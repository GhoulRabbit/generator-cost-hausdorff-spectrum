import StrongCostMass


/-!
# Passing from fixed heights to the entire filtration
-/

namespace StrongCost
open Filter Topology

theorem cutoff_limit (f a bound : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (x : ℝ)
    (parts : Tendsto a atTop (𝓝 x))
    (tail : Tendsto bound atTop (𝓝 0))
    (each : ∀ m, Tendsto (g m) atTop (𝓝 (a m)))
    (discard : ∀ m, ∀ᶠ n in atTop, |f n - g m n| ≤ bound m) :
    Tendsto f atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ep : 0 < ε/3 := by linarith
  obtain ⟨m,h,k⟩ := ((Metric.tendsto_nhds.mp parts _ ep).and
    (Metric.tendsto_nhds.mp tail _ ep)).exists
  filter_upwards [discard m,Metric.tendsto_nhds.mp (each m) _ ep] with n h₁ h₂
  rw [Real.dist_eq] at h h₂ k ⊢
  rw [sub_zero] at k
  rw [abs_lt] at h h₂ k ⊢
  have z := abs_le.mp h₁
  constructor <;> linarith

theorem series_limit (f bound : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (r : ℕ → ℝ)
    (small : ∀ n, 0 ≤ r n ∧ r n ≤ ((n:ℝ)+2)*level n)
    (tail : Tendsto bound atTop (𝓝 0))
    (each : ∀ m, Tendsto (g m) atTop (𝓝 (∑ i ∈ Finset.range m, r i)))
    (discard : ∀ m, ∀ᶠ n in atTop, |f n - g m n| ≤ bound m) :
    Tendsto f atTop (𝓝 (∑' i, r i)) := by
  have h : HasSum (fun j : ℕ => ((j:ℝ)+2)*level j) (9/2) := by
    convert ((scale_first.add (scale_total.mul_left 2)).mul_left (3/4:ℝ)) using 1
    · funext n
      unfold level
      ring
    · norm_num
  have s := Summable.of_nonneg_of_le (fun i => (small i).1) (fun i => (small i).2) h.summable
  exact cutoff_limit f _ bound g _ s.hasSum.tendsto_sum_nat tail each discard

theorem density_limit (num den base : ℕ → ℝ) (A B : ℝ)
    (hb : ∀ᶠ i in atTop, base i ≠ 0) (hn : B ≠ 0)
    (a : Tendsto (fun i => num i / base i) atTop (𝓝 A))
    (b : Tendsto (fun i => den i / base i) atTop (𝓝 B)) :
    Tendsto (fun i => num i / den i) atTop (𝓝 (A/B)) := by
  refine (a.div b hn).congr' ?_
  filter_upwards [hb] with i hi
  exact div_div_div_cancel_right₀ hi _ _

theorem regular_refinement (f g bound : ℕ → ℝ) (x : ℝ)
    (a : Tendsto g atTop (𝓝 x)) (b : Tendsto bound atTop (𝓝 0))
    (c : ∀ᶠ n in atTop, |f n - g n| ≤ bound n) :
    Tendsto f atTop (𝓝 x) := by
  have h := squeeze_zero' (Eventually.of_forall (fun n => abs_nonneg (f n - g n))) c b
  have e : Tendsto (fun n => f n - g n) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr h
  simpa only [sub_add_cancel,zero_add] using e.add a

end StrongCost

#print axioms StrongCost.cutoff_limit
#print axioms StrongCost.series_limit
#print axioms StrongCost.density_limit
#print axioms StrongCost.regular_refinement
