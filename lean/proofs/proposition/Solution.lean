import Target
import Mathlib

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

private theorem tableFive : TableHolds 5 table5 := by
  unfold TableHolds table5
  decide +kernel

private theorem tableSix : TableHolds 6 table6 := by
  unfold TableHolds table6
  decide +kernel

theorem wishpool_solution : wishpool_target_prop :=
  ⟨tableTwo, tableThree, tableFour, tableFive, tableSix,
    by decide, by decide, by decide, by decide⟩
