import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Capture

/-! In the full coalition no process coupling is needed. Read off the
increments from one saturated state, using a common slot sample. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift.Capture
open Set Real Filter Topology Finset Coalition
variable {N : ℕ} {Ω : Type*} {x y d : ℝ}
variable {P : Stationary (State N) Ω} {A : ArrivalLaw} {μ : ℕ → ℝ}

structure Slot (C : Capture P A μ) : Prop where
  common : ∀ q o, P.prob q o = P.prob (fun _ => 1) o
  active_only : ∀ q s, (∀ i, 0 < q i ↔ 0 < s i) → C.dep q = C.dep s
  grow : ∃ o, 0 < P.prob (fun _ => 1) o ∧ (∀ i, 0 < C.arr o i) ∧ ∀ q i, C.dep q o i = 0
  serve : ∀ q i, 0 < q i → ∃ o, 0 < P.prob q o ∧ (∀ j, C.arr o j = 0) ∧ C.dep q o i = 1

variable (C : Capture P A μ)

def jump (o : Ω) (j : Fin N) : ℤ := C.arr o j - (C.dep (fun _ => 1) o j:ℤ)

def full (i : Fin N) : Jumps {j : Fin N // j ≠ i} Ω where
  prob := P.prob (fun _ => 1)
  nn := P.pos _
  total := P.row _
  tag o := C.jump o i
  diff o j := C.jump o j.1
  skip o j := by
    unfold jump
    have := size_rival (C.dep (fun _ => 1) o) j.val
    have := C.single (fun _ => 1) o
    omega

def rivalsOf (i : Fin N) (q : State N) (j : {j : Fin N // j ≠ i}) := q j.val

lemma full_coupled (h : C.Slot) (i : Fin N) :
    Coupled P (C.full i) (fun q => q i) (rivalsOf i) := by
  refine ⟨h.common,fun o => ⟨C.arr o i,fun q => ?_⟩,?_,?_⟩
  · have := C.update q o i;omega
  · obtain ⟨o,ho,ha,hd⟩ := h.grow
    have hg (q : State N) (j : Fin N) : q j < P.next q o j := by
      have := C.update q o j
      have := ha j
      have := hd q j
      omega
    exact ⟨o,ho,fun q => ⟨hg _ _,fun j => hg _ _⟩⟩
  intro q hi hj o
  have hb (j : Fin N) : 0 < q j := by
    by_cases he : j = i
    · exact he.symm ▸ hi
    exact hj ⟨_,he⟩
  have hd := h.active_only q (fun _ => 1) (fun j => iff_of_true (hb j) one_pos)
  have hi' (j : Fin N) : (q j : ℤ)+C.jump o j ≤ P.next q o j := by
    have := C.update q o j
    rw [hd] at this
    unfold jump;omega
  exact ⟨hi' _,fun _ => hi' _⟩

lemma down (h : C.Slot) (hx : y < x) (hy : 1 ≤ y) (i : Fin N) :
    ∃ d > 0, Down P x y d := by
  classical
  let trunc := fun q : State N => fun j => min 1 (q j)
  have ht (q : State N) (j) : 0 < q j ↔ 0 < trunc q j := by unfold trunc;omega
  have hl (q : State N) : size (trunc q) ≤ N := by
    simpa [size,trunc] using sum_le_sum (s:=Finset.univ) (fun j _ => min_le_left 1 (q j))
  have hh (j : Fin N) (q : State N) :
      ∃ r > 0, 0 < q j → ∃ o, r ≤ P.prob q o ∧ (∀ k, C.arr o k = 0) ∧ C.dep q o j = 1 := by
    by_cases hj : 0 < q j
    · obtain ⟨o,ho,ha,hd⟩ := h.serve q j hj
      exact ⟨_,ho,fun _ => ⟨o,le_rfl,ha,hd⟩⟩
    exact ⟨1,one_pos,fun ht' => False.elim (hj ht')⟩
  choose r hr hr' using hh
  obtain ⟨c,hc,hc'⟩ := bounded_ball N N (fun j q => -r j q) 0
    (fun j q _ => neg_neg_of_pos (hr j q))
  refine ⟨-c,neg_pos.mpr hc,?_⟩
  intro q j hj
  obtain ⟨o,ho,ha,hd⟩ := hr' j (trunc q) ((ht q j).mp hj)
  rw [← h.active_only q (trunc q) (ht q)] at hd
  rw [h.common] at ho
  refine ⟨o,by rw [h.common];linarith [hc' j _ (hl q)],?_,?_⟩
  · have hg : size (rival (C.dep q o) j) = 0 := by
      have := C.single q o
      have := size_rival (C.dep q o) j
      omega
    have he : size (rival (C.arr o) j) = 0 := by simp [size,rival,funext ha]
    rw [C.z_eq (zero_lt_one.trans (hy.trans_lt hx)) (zero_lt_one.trans_le hy),
      hd,hg,arriveTilt,ha,he]
    push_cast;ring
  have he : size (rival (C.arr o) j) = 0 := by simp [size,rival,funext ha]
  have := C.update_rival q o j
  have := C.single q o
  have := size_rival (C.dep q o) j
  rw [empty,empty,show size (rival (P.next q o) j) = size (rival q j) by omega]

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift.Capture
end
