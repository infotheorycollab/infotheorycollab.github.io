import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.ExactN

/-! The finite-shell transfer is computed with the tagged queue pinned
at one packet. The tagged height cancels from all active ratios. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift.Capture
open Set Real Filter Topology Finset Coalition
variable {N : ℕ} {Ω : Type*} {x y p : ℝ}
variable {P : Stationary (State N) Ω} {A : ArrivalLaw} {μ : ℕ → ℝ}
variable (C : Capture P A μ)

def pin (q : State N) (i : Fin N) := Function.update q i 1

def transfer (P : Stationary (State N) Ω) (x : ℝ) (h : Fin N → State N → ℝ)
    (i : Fin N) (r : State N) :=
  P.mean (fun q => x^(q i)*h i (rival q i)) (pin r i) / x

lemma pinned (hs : C.Slot) (q : State N) (i : Fin N) (hi : 0 < q i) (o : Ω) :
    let t := pin (rival q i) i
    rival (P.next q o) i = rival (P.next t o) i ∧
    P.next q o i + 1 = q i + P.next t o i := by
  let t := pin (rival q i) i
  have he (j : Fin N) (hj : j ≠ i) : t j = q j := by simp [t,pin,rival,hj]
  have ht : t i = 1 := by simp [t,pin]
  have ha (j : Fin N) : 0 < q j ↔ 0 < t j := by
    by_cases hj : j = i
    · simp [hj,hi,ht]
    rw [he _ hj]
  have hd := hs.active_only q t ha
  have hu (j : Fin N) : P.next q o j + t j = q j + P.next t o j := by
    have hh := C.update q o j
    rw [hd] at hh
    have := C.update t o j
    omega
  refine ⟨?_,by simpa only [ht] using hu i⟩
  funext j
  by_cases hj : j = i
  · simp [hj,rival]
  change rival (P.next q o) i j = rival (P.next t o) i j
  simp [rival,hj]
  have := hu j
  rw [he _ hj] at this
  omega

lemma active_row (hs : C.Slot) (hx : 0 < x) (h : Fin N → State N → ℝ)
    (q : State N) (i : Fin N) (hi : 0 < q i) :
    P.mean (fun s => x^(s i)*h i (rival s i)) q = transfer P x h i (rival q i)*x^(q i) := by
  unfold transfer Stationary.mean
  rw [← tsum_div_const,← tsum_mul_right]
  apply tsum_congr
  intro o
  obtain ⟨hr,ht⟩ := C.pinned hs q i hi o
  have he := congrArg (fun n : ℕ => x^n) ht
  simp only [pow_add,pow_one] at he
  dsimp only
  rw [hs.common,hs.common (pin _ _),hr]
  field_simp
  linear_combination (P.prob (fun _ => 1) o*h i (rival (P.next (pin (rival q i) i) o) i))*he

theorem shell (D : Capture P A (collisionMu p)) (hs : D.Slot)
    (hN : 3 ≤ N) (hp0 : 0 < p) (hp1 : p < 1)
    (hx : y < x) (hxR : (↑x : WithTop ℝ) < A.radius) (hy : 1 ≤ y)
    (hlast : collisionFace A N p x y (N-1) < 1)
    (hPhi11 : collisionFace A N p x y 1 < 1)
    (L : ℕ) (h : Fin N → State N → ℝ) (hp : ∀ j q, 0 < h j q)
    (hout : ∀ j q, L ≤ size q → h j q = y^(size q))
    (ht : ∀ j q, q j = 0 → size q ≤ L → transfer P x h j q < h j q)
    (i : Fin N) : Lower P (fun q => q i) x := by
  have hy' := zero_lt_one.trans_le hy
  have hx' := hy'.trans hx
  have hyR := lt_trans (WithTop.coe_lt_coe.mpr hx) hxR
  have hf := D.faces hx' hy' hxR hyR
  let f := fun j q => h j q / y^(size q)
  let g := fun j (q : State N) => if q j = 0 then transfer P x h j q / h j q else 0
  have he (q : State N) (j : Fin N) : twist f x y q j = x^(q j)*h j (rival q j) := by
    rw [twist,term_eq _ _ hy']
    unfold f;field_simp
  have ga (q : State N) (j : Fin N) (hj : 0 < q j) (_ : size (rival q j) ≤ L) :
      P.mean (fun t => twist f x y t j) q = g j (rival q j) * twist f x y q j := by
    simp only [he]
    rw [D.active_row hs hx' h q j hj]
    have hh := hp j (rival q j)
    unfold g
    rw [ite_eq_left (show rival q j j = 0 by simp [rival])]
    field_simp
  have gt (j : Fin N) (q : State N) (hq : size q ≤ L) : g j q < 1 := by
    unfold g
    split
    · exact (div_lt_one (hp _ _)).mpr (ht j q ‹_› hq)
    exact one_pos
  obtain ⟨B,hB,hb⟩ := shell_bound P i hx hy hf (f:=f) (L:=L)
    (fun j q => div_pos (hp _ _) (pow_pos hy' _)) (fun j q hq => by
      unfold f;rw [hout j q hq,div_self (pow_pos hy' _).ne'])
    D.skip ga gt (max_lt hPhi11 hlast)
    (collision_outer_unimodality A N hN hp0 hp1 (hy.trans_lt hx) hxR hy hyR)
  have htail := tail_pos (D.full_coupled hs i) (fun q => q i) (fun _ => le_rfl)
  exact fosterLyapunovTailBound_proved N _ x htail
    ⟨1,B,one_pos,hB,fun n => by rw [div_one];exact ⟨(htail n).le,hb n⟩⟩ (hy.trans_lt hx)

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift.Capture
end
