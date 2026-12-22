import Target
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

open ZhanLongest

private theorem coverage_0_0 : ∀ σ : Equiv.Perm (Fin 4),
    ∃ e ∈ table6, cyclicPairs (List.ofFn
      (Equiv.Perm.decomposeFin.symm (0, Equiv.Perm.decomposeFin.symm (0, σ)))) ∈ orbit e.1 := by
  unfold table6
  decide +kernel

private theorem coverage_0_1 : ∀ σ : Equiv.Perm (Fin 4),
    ∃ e ∈ table6, cyclicPairs (List.ofFn
      (Equiv.Perm.decomposeFin.symm (0, Equiv.Perm.decomposeFin.symm (1, σ)))) ∈ orbit e.1 := by
  unfold table6
  decide +kernel

private theorem coverage_0_2 : ∀ σ : Equiv.Perm (Fin 4),
    ∃ e ∈ table6, cyclicPairs (List.ofFn
      (Equiv.Perm.decomposeFin.symm (0, Equiv.Perm.decomposeFin.symm (2, σ)))) ∈ orbit e.1 := by
  unfold table6
  decide +kernel

private theorem coverage_0_3 : ∀ σ : Equiv.Perm (Fin 4),
    ∃ e ∈ table6, cyclicPairs (List.ofFn
      (Equiv.Perm.decomposeFin.symm (0, Equiv.Perm.decomposeFin.symm (3, σ)))) ∈ orbit e.1 := by
  unfold table6
  decide +kernel

private theorem coverage_0_4 : ∀ σ : Equiv.Perm (Fin 4),
    ∃ e ∈ table6, cyclicPairs (List.ofFn
      (Equiv.Perm.decomposeFin.symm (0, Equiv.Perm.decomposeFin.symm (4, σ)))) ∈ orbit e.1 := by
  unfold table6
  decide +kernel

theorem ExchangeOrder.cover_0 (b : Fin 5) : ∀ σ : Equiv.Perm (Fin 4),
    ∃ e ∈ table6, cyclicPairs (List.ofFn
      (Equiv.Perm.decomposeFin.symm (0, Equiv.Perm.decomposeFin.symm (b, σ)))) ∈ orbit e.1 := by
  fin_cases b
  · exact coverage_0_0
  · exact coverage_0_1
  · exact coverage_0_2
  · exact coverage_0_3
  · exact coverage_0_4
