import Mathlib

/-!
# Paper 57, Stage 2 (track C2): basic objects for the enumeration of the `2`-admissible primes

* `BT`: binary search trees of natural numbers, with a *sound* membership test `BT.find`
  (`BT.find_sound`; completeness is not needed, so the search-tree invariant is not either).
* `ssTraces f`: the traces of Frobenius `t = 2^f + 1 - #E(𝔽_{2^f})` of the supersingular elliptic
  curves over `𝔽_{2^f}` (Deuring, Waterhouse, Theorem 4.1, for `p = 2`): `0, ±2^{(f+1)/2}` for odd
  `f`, and `0, ±2^{f/2}, ±2^{f/2+1}` for even `f`.
-/

namespace Paper57.Stage2.Bound

/-- Binary trees with natural-number keys. -/
inductive BT where
  | leaf : BT
  | node : BT → ℕ → BT → BT

/-- Binary search for `x`. -/
def BT.find (x : ℕ) : BT → Bool
  | .leaf => false
  | .node l k r => if x < k then BT.find x l else if k < x then BT.find x r else true

/-- The keys, in order. -/
def BT.toList : BT → List ℕ
  | .leaf => []
  | .node l k r => BT.toList l ++ k :: BT.toList r

theorem BT.find_sound {x : ℕ} : ∀ {t : BT}, BT.find x t = true → x ∈ t.toList
  | .leaf, h => by simp [BT.find] at h
  | .node l k r, h => by
    simp only [BT.find] at h
    split_ifs at h with h1 h2
    · exact List.mem_append_left _ (BT.find_sound h)
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (BT.find_sound h))
    · have : x = k := by omega
      simp [BT.toList, this]

/-- The supersingular traces of Frobenius over `𝔽_{2^f}`: `0, ±2^{(f+1)/2}` (`f` odd) and
`0, ±2^{f/2}, ±2^{f/2+1}` (`f` even). -/
def ssTraces (f : ℕ) : List ℤ :=
  if f % 2 = 1 then [0, 2 ^ ((f + 1) / 2), -2 ^ ((f + 1) / 2)]
  else [0, 2 ^ (f / 2), -2 ^ (f / 2), 2 ^ (f / 2 + 1), -2 ^ (f / 2 + 1)]

end Paper57.Stage2.Bound
