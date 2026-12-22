import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorial.Basic

/-- The unordered pairs of consecutive entries of a word read cyclically. -/
def ZhanLongest.cyclicPairs {t : ℕ} (w : List (Fin t)) : Finset (Sym2 (Fin t)) :=
  ((w.zip (w.rotate 1)).map fun p => s(p.1, p.2)).toFinset

/-- The relabeling `i ↦ a + i` when `b` is true and `i ↦ a - i` otherwise, modulo `t`. -/
def ZhanLongest.relabel {t : ℕ} (a : Fin t) (b : Bool) (i : Fin t) : Fin t :=
  if b then a + i else a - i

/-- The unoriented labeled cyclic orders obtained from a word by rotations and reflections
of the red order `0, 1, ..., t - 1`, each recorded by its set of consecutive pairs. -/
def ZhanLongest.orbit {t : ℕ} (w : List (Fin t)) : Finset (Finset (Sym2 (Fin t))) :=
  (Finset.univ : Finset (Fin t × Bool)).image fun ab =>
    (ZhanLongest.cyclicPairs w).image (Sym2.map (ZhanLongest.relabel ab.1 ab.2))

/-- Each listed word lists every site once, every cyclic order of the sites lies in the orbit
of a listed word, distinct entries have disjoint orbits and each subscript is the size of the
orbit of its word. -/
def ZhanLongest.TableHolds (t : ℕ) (table : List (List (Fin t) × ℕ)) : Prop :=
  (∀ e ∈ table, e.1.Nodup ∧ e.1.length = t) ∧
  (∀ σ : Equiv.Perm (Fin t), ∃ e ∈ table,
    ZhanLongest.cyclicPairs (List.ofFn σ) ∈ ZhanLongest.orbit e.1) ∧
  table.Pairwise (fun e f => Disjoint (ZhanLongest.orbit e.1) (ZhanLongest.orbit f.1)) ∧
  (∀ e ∈ table, (ZhanLongest.orbit e.1).card = e.2)

/-- The rows of the table for two through six sites. -/
def ZhanLongest.table2 : List (List (Fin 2) × ℕ) := [([0, 1], 1)]
def ZhanLongest.table3 : List (List (Fin 3) × ℕ) := [([0, 1, 2], 1)]
def ZhanLongest.table4 : List (List (Fin 4) × ℕ) := [([0, 1, 2, 3], 1), ([0, 1, 3, 2], 2)]
def ZhanLongest.table5 : List (List (Fin 5) × ℕ) :=
  [([0, 1, 2, 3, 4], 1), ([0, 1, 2, 4, 3], 5), ([0, 1, 3, 4, 2], 5), ([0, 2, 4, 1, 3], 1)]
def ZhanLongest.table6 : List (List (Fin 6) × ℕ) :=
  [([0, 1, 2, 3, 4, 5], 1), ([0, 1, 2, 3, 5, 4], 6), ([0, 1, 2, 4, 5, 3], 12),
   ([0, 1, 2, 5, 4, 3], 3), ([0, 1, 3, 2, 5, 4], 6), ([0, 1, 3, 5, 2, 4], 6),
   ([0, 1, 3, 5, 4, 2], 6), ([0, 1, 4, 2, 5, 3], 6), ([0, 1, 4, 3, 5, 2], 6),
   ([0, 1, 4, 5, 2, 3], 2), ([0, 1, 5, 3, 4, 2], 3), ([0, 2, 4, 1, 5, 3], 3)]

def wishpool_target_prop : Prop :=
  ZhanLongest.TableHolds 2 ZhanLongest.table2 ∧
  ZhanLongest.TableHolds 3 ZhanLongest.table3 ∧
  ZhanLongest.TableHolds 4 ZhanLongest.table4 ∧
  ZhanLongest.TableHolds 5 ZhanLongest.table5 ∧
  ZhanLongest.TableHolds 6 ZhanLongest.table6 ∧
  (ZhanLongest.table3.map Prod.snd).sum = Nat.factorial 2 / 2 ∧
  (ZhanLongest.table4.map Prod.snd).sum = Nat.factorial 3 / 2 ∧
  (ZhanLongest.table5.map Prod.snd).sum = Nat.factorial 4 / 2 ∧
  (ZhanLongest.table6.map Prod.snd).sum = Nat.factorial 5 / 2
