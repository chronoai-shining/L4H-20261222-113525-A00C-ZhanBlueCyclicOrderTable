import Target
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import ExchangeOrder.Cover0
import ExchangeOrder.Cover1
import ExchangeOrder.Cover2
import ExchangeOrder.Cover3
import ExchangeOrder.Cover4
import ExchangeOrder.Cover5

open ZhanLongest

private theorem tableTwo : TableHolds 2 table2 := by
  unfold TableHolds table2
  decide +kernel

private theorem tableThree : TableHolds 3 table3 := by
  unfold TableHolds table3
  decide +kernel

private theorem tableFour : TableHolds 4 table4 := by
  unfold TableHolds table4
  decide +kernel

private theorem coverFive (first : Fin 5) : ∀ σ : Equiv.Perm (Fin 4),
    ∃ e ∈ table5, cyclicPairs (List.ofFn (Equiv.Perm.decomposeFin.symm (first, σ))) ∈ orbit e.1 := by
  fin_cases first <;> unfold table5 <;> decide +kernel

private theorem coverSixPart (a : Fin 6) (b : Fin 5) : ∀ σ : Equiv.Perm (Fin 4),
    ∃ e ∈ table6, cyclicPairs (List.ofFn
      (Equiv.Perm.decomposeFin.symm (a, Equiv.Perm.decomposeFin.symm (b, σ)))) ∈ orbit e.1 := by
  fin_cases a
  · exact ExchangeOrder.cover_0 b
  · exact ExchangeOrder.cover_1 b
  · exact ExchangeOrder.cover_2 b
  · exact ExchangeOrder.cover_3 b
  · exact ExchangeOrder.cover_4 b
  · exact ExchangeOrder.cover_5 b

private theorem tableFive : TableHolds 5 table5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold table5
    decide +kernel
  · intro σ
    obtain ⟨⟨a,b⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective σ
    exact coverFive a b
  · unfold table5
    decide +kernel
  · unfold table5
    decide +kernel

private theorem tableSix : TableHolds 6 table6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold table6
    decide +kernel
  · intro σ
    obtain ⟨⟨a,ρ⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective σ
    obtain ⟨⟨b,τ⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective ρ
    exact coverSixPart a b τ
  · unfold table6
    decide +kernel
  · unfold table6
    decide +kernel

theorem wishpool_solution : wishpool_target_prop :=
  ⟨tableTwo, tableThree, tableFour, tableFive, tableSix,
    by decide, by decide, by decide, by decide⟩
