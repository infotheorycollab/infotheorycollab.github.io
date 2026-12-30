import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Match

/-! Ranks s r to s (r+1)-1 correspond to the actual survivors in block r.
The left and right budgets count deletions in its immediate neighbors,
with zero at the two boundaries. -/
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align

def holes (s : Path) (L r : ℕ) := s r + L - s (r+1)
def before (s : Path) (L r : ℕ) := if r = 0 then 0 else holes s L (r-1)
def after (s : Path) (L q r : ℕ) := if r < q then holes s L r else 0

structure Regular (x y : Stream) (L q M : ℕ) (a s : Path) : Prop where
  positive : 1000 ≤ L
  actual : Fits x y (q*L) M a
  start : s 0 = 0
  stop : s q = M
  count : ∀ r < q, s r + L - L/1000 ≤ s (r+1) ∧ s (r+1) ≤ s r + L ∧ s (r+1) ≤ M
  positions : ∀ r < q, ∀ i, s r ≤ i → i < s (r+1) →
    r*L + i ≤ a i + s r ∧ a i + s (r+1) ≤ (r+1)*L + i
  clean : ∀ r < q, IsBad (block x L r) →
    before s L r = 0 ∧ holes s L r = 0 ∧ after s L q (r+1) = 0

def Lower (s b : Path) (L M r : ℕ) :=
  ∀ i, s r ≤ i → i < M → r*L + i ≤ b i + s r + before s L r

def Upper (s b : Path) (L q r : ℕ) :=
  ∀ i, i < s r → b i + s r ≤ r*L + i + after s L q r

variable {x y : Stream} {L q M r : ℕ} {a s b : Path}

theorem Regular.budgets (h : Regular x y L q M a s) (hr : r < q) :
    before s L r ≤ L/1000 ∧ after s L q (r+1) ≤ L/1000 := by
  unfold before after holes
  constructor
  · split
    · omega
    · have hx := h.count (r-1) (by omega)
      omega
  · split
    · rename_i hx
      have := h.count _ hx
      omega
    · omega

theorem Regular.actual_inside (h : Regular x y L q M a s) (hr : r < q)
    {i : ℕ} (hl : s r ≤ i) (hu : i < s (r+1)) : Inside L r a i := by
  have := h.positions r hr i hl hu
  unfold Inside
  omega

open Lean in
run_cmd do
  for nm in #[``Regular.budgets,``Regular.actual_inside] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align
