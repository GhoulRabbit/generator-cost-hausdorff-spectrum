import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
open Module

/-!
# A simultaneous Nakayama test without a single common pivot
The shifts act on one space over the diagonal coefficient field.
-/
namespace StrongCost

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]

def step (T : ι → V →ₗ[F] V) (P : Submodule F V) : Submodule F V :=
  ⨆ i, P.map (T i)

theorem step_mono (T : ι → V →ₗ[F] V) {P Q : Submodule F V} (h : P ≤ Q) :
    step T P ≤ step T Q :=
  iSup_mono fun _ => Submodule.map_mono h

theorem step_lift (T : ι → V →ₗ[F] V) (W P Q : Submodule F V)
    (stable : step T W ≤ W) (hp : step T P ≤ Q) :
    step T (W ⊔ P) ≤ W ⊔ Q := by
  refine iSup_le fun i => ?_
  rw [Submodule.map_sup]
  exact sup_le_sup ((le_iSup (fun j => W.map (T j)) i).trans stable)
    ((le_iSup (fun j => P.map (T j)) i).trans hp)

theorem close_layers (T : ι → V →ₗ[F] V) (W : Submodule F V) (P : ℕ → Submodule F V)
    (start : P 0 = ⊤) (advance : ∀ i, step T (P i) ≤ P (i+1))
    (stable : step T W ≤ W) (base : W ⊔ step T ⊤ = ⊤) (n : ℕ) :
    W ⊔ P n = ⊤ := by
  induction n with
  | zero => simp [start]
  | succ n h =>
    have t := step_lift T W (P n) (P (n+1)) stable (advance n)
    rw [h] at t
    exact top_unique (by rw [← base]; exact sup_le le_sup_left t)

theorem nil_test (T : ι → V →ₗ[F] V) (W : Submodule F V) (P : ℕ → Submodule F V)
    (start : P 0 = ⊤) (advance : ∀ i, step T (P i) ≤ P (i+1))
    (finish : ∃ n, P n = ⊥) (stable : step T W ≤ W) :
    W = ⊤ ↔ W ⊔ step T ⊤ = ⊤ := by
  refine ⟨fun h => by simp [h],fun h => ?_⟩
  obtain ⟨n,hn⟩ := finish
  simpa only [hn,sup_bot_eq] using close_layers T W P start advance stable h n

/-- The linear hull of the starting columns and their translates. -/
theorem orbit_test (T : ι → V →ₗ[F] V) (W L : Submodule F V) (P : ℕ → Submodule F V)
    (start : P 0 = ⊤) (advance : ∀ i, step T (P i) ≤ P (i+1))
    (finish : ∃ n, P n = ⊥) (stable : step T W ≤ W)
    (incl : L ≤ W) (span : W ≤ L ⊔ step T ⊤) :
    W = ⊤ ↔ L.map (step T ⊤).mkQ = ⊤ := by
  rw [nil_test T W P start advance finish stable, Submodule.map_mkQ_eq_top, sup_comm _ L]
  exact ⟨fun h => top_unique (h.ge.trans (sup_le span le_sup_right)),
    fun h => top_unique (h.ge.trans (sup_le_sup incl le_rfl))⟩

end StrongCost

#print axioms StrongCost.step_mono
#print axioms StrongCost.step_lift
#print axioms StrongCost.close_layers
#print axioms StrongCost.nil_test
#print axioms StrongCost.orbit_test
