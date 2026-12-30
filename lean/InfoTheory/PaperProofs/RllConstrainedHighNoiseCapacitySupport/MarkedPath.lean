import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalMarker
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HiddenPath

/-! The state immediately following the final 1 starts a fresh block.
Inside an observed block a complete marker identifies position zero. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section

variable {X : Type} [Fintype X] {B : Blocks X}

structure Blocks.Marked (B : Blocks X) (M : ℕ) : Prop where
  lower : ∀ x, 3 ≤ B.last x
  upper : ∀ x, B.last x < M
  initial : ∀ x, B.read x 0 = false
  final : ∀ x, B.read x (B.last x) = true
  inside : ∀ x i, i < B.last x → B.read x i = true → B.read x (i+1) = false
  special : ∀ x i, i+3 ≤ B.last x → ((∀ j < 4, B.read x (i+j) = false) ↔ i = 0)

lemma Blocks.step_inside {z y : B.State} (hp : 0 < (B.next z).pmf y)
    (hi : z.2.val < B.last z.1) :
    y = ⟨z.1,⟨z.2.val+1,by omega⟩⟩ := by
  classical
  by_contra h
  simp [Blocks.next,hi,diracDist,h,Ne.symm h] at hp

lemma Blocks.step_zero {z y : B.State} (hp : 0 < (B.next z).pmf y) :
    y.2.val = 0 ↔ z.2.val = B.last z.1 := by
  by_cases hi : z.2.val < B.last z.1
  · rw [Blocks.step_inside hp hi]
    simp [hi.ne]
  have hz : z.2.val = B.last z.1 := by omega
  refine ⟨fun _ => hz,fun _ => ?_⟩
  by_contra hn
  have he (x : X) : B.start x ≠ y := by
    rintro rfl
    exact hn rfl
  simp [Blocks.next,hi,ProbDist.map,he] at hp

variable {n M : ℕ} {w : Words n} {z : ℕ → B.State}

lemma Blocks.trace_read (h : B.chain.Traces w z) {i j : ℕ} (hi : i+j < n)
    (hj : (z i).2.val+j ≤ B.last (z i).1) :
    (z (i+j)).1 = (z i).1 ∧ (z (i+j)).2.val = (z i).2.val+j ∧
    bitAt (i+j) w = B.read (z i).1 ((z i).2.val+j) := by
  induction j with
  | zero => exact ⟨rfl,rfl,(h i hi).1.symm⟩
  | succ j ih =>
    have hl : i+j < n := by omega
    obtain ⟨he,hv,_⟩ := ih hl (by omega)
    have he' := Blocks.step_inside (B := B) (z := z (i+j)) (y := z (i+j+1))
      (h (i+j) hl).2 (by rw [hv,he]; omega)
    have hr : bitAt (i+j+1) w = B.read (z (i+j+1)).1 (z (i+j+1)).2.val :=
      (h _ hi).1.symm
    rw [← Nat.add_assoc,hr,he']
    simp [he,hv,Nat.add_assoc]

def FourZeros (w : Words n) (i : ℕ) := ∀ j < 4, bitAt (i+j) w = false

theorem Blocks.trace_marker (hm : B.Marked M) (h : B.chain.Traces w z)
    (i : ℕ) (hi : i+3 < n) :
    FourZeros w i ↔ (z i).2.val = 0 := by
  by_cases he : (z i).2.val+3 ≤ B.last (z i).1
  · rw [← hm.special _ _ he]
    unfold FourZeros
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rw [(Blocks.trace_read h (i := i) (j := j) (by omega) (by omega)).2.2]
  have hl := hm.lower (z i).1
  refine ⟨fun hz => ?_,fun _ => by omega⟩
  let d := B.last (z i).1 - (z i).2.val
  have hd : (z i).2.val+d = B.last (z i).1 := by unfold d; omega
  have hu : d < 4 := by omega
  have hh := hz d hu
  rw [(Blocks.trace_read h (i := i) (j := d) (by omega) hd.le).2.2,hd,hm.final] at hh
  contradiction

theorem Blocks.marked_legal (hm : B.Marked M) : B.chain.source.Legal := by
  intro n w hw i hi h1
  obtain ⟨z,h⟩ := HiddenBinary.path (H := B.chain) hw
  have he : B.read (z i).1 (z i).2.val = true := (h i (by omega)).1.trans h1
  by_cases ht : (z i).2.val < B.last (z i).1
  · rw [(Blocks.trace_read h (i := i) (j := 1) hi ht).2.2]
    exact hm.inside _ _ ht he
  have hz := (Blocks.step_zero (B := B) (z := z i) (y := z (i+1)) (h i (by omega)).2).mpr
    (by omega)
  rw [← (h (i+1) hi).1]
  change B.read _ _ = false
  rw [hz,hm.initial]

theorem renewal_marked (n : ℕ) {L : ℕ} (hL : 3 ≤ L) :
    (renewalBlocks n L).Marked ((n+2)*L+8) where
  lower x := by simp [renewalBlocks]
  upper x := by change (n+1)*L+x.1.val+7 < _; rw [Nat.succ_mul (n+1)]; omega
  initial x := renewal_first x 0 (by decide)
  final := renewal_last
  inside x i _ := renewal_legal_step x hL i
  special x i := renewal_marker x hL i

end
run_cmd do
  for result in #[``Blocks.step_inside, ``Blocks.step_zero, ``Blocks.trace_read, ``Blocks.trace_marker,
      ``Blocks.marked_legal, ``renewal_marked] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
