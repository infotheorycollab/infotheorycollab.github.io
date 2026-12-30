import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.PositiveTransport
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.PositiveEntropy

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
open Real Set Filter Topology Structure Global Divergence
open InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open scoped Classical

variable {d : ℝ}
lemma cell_lower (hd : 0 < d) (hd' : d < 1/2) (P : Post) (i : Cell) :
    2/log 2 * (e d P i)^2 ≤ binaryKL d (e d P i) := by
  apply binary_lower hd (by linarith)
  · unfold e; linarith [pr_lo P i]
  unfold e; linarith [pr_hi P i]

lemma coercive (hd : 0 < d) (hd' : d < 1/2) (P : Post) :
    2/log 2 * X P^2 + 8/log 2 * c P^2 + av P (fun i => 2/log 2*(e d P i)^2) ≤ J d P :=
  add_le_add (add_le_add (central_lower (x_range P).1 (x_range P).2) (mi_lower (R P)))
    (av_le P (cell_lower hd hd' P))

lemma J_nonneg (hd : 0 < d) (hd' : d < 1/2) (P : Post) : 0 ≤ J d P := by
  apply le_trans _ (coercive hd hd' P)
  have := logtwo
  exact add_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (w_nonneg P i) (by positivity))

lemma zero_errors (hd : 0 < d) (hd' : d < 1/2) (P : Post) (hj : J d P = 0) :
    X P = 0 ∧ c P = 0 ∧ ∀ i, w P i = 0 ∨ e d P i = 0 := by
  have he := coercive hd hd' P
  have hl := logtwo
  have hz : ∀ i ∈ Finset.univ, 0 ≤ w P i * (2/log 2*(e d P i)^2) :=
    fun i _ => mul_nonneg (w_nonneg P i) (by positivity)
  have hv : 0 ≤ av P (fun i => 2/log 2*(e d P i)^2) := Finset.sum_nonneg hz
  have hx : 0 ≤ 2/log 2 * X P^2 := by positivity
  have hc : 0 ≤ 8/log 2 * c P^2 := by positivity
  refine ⟨?_,?_,?_⟩
  · by_contra h; linarith [show 0 < 2/log 2 * X P^2 by positivity]
  · by_contra h; linarith [show 0 < 8/log 2 * c P^2 by positivity]
  have h : av P (fun i => 2/log 2*(e d P i)^2) = 0 := by linarith
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hz).mp h i (Finset.mem_univ _)
  by_contra! hn
  have hp := (w_nonneg P i).lt_of_ne hn.1.symm
  have := hn.2
  exact (show 0 < w P i * (2/log 2*(e d P i)^2) by positivity).ne' hi

structure Optimal (P : Post) (o : ℝ) : Prop where
  ori : o = 1 ∨ o = -1
  ca : a P = b P
  dir : a P = (1-o*s)/2
  cov : c P = 0
  fair : Y P = 0
  cost : av P k = s

theorem zero_law (hd : 0 < d) (hd' : d < 1/2) (P : Post) (hj : J d P = 0)
    (hg : 0 ≤ gain d P) : ∃ o, Optimal P o := by
  obtain ⟨hx,hc,he⟩ := zero_errors hd hd' P hj
  have hm (f : Cell → ℝ) : av P (fun i => f i * e d P i) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    rcases he i with h|h <;> simp [h]
  have hb : av P (e d P) = 0 := by simpa using hm (fun _ => 1)
  have hy : Y P = 0 := by
    rw [X_eq d,hm,add_zero] at hx
    exact (mul_eq_zero.mp hx).resolve_left (by linarith)
  rw [gain,dx,hm,hb] at hg
  have hl : 0 ≤ dy P := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (1-2*d)*dy P) (by linarith)
  unfold dy at hl
  obtain ⟨h₁,h₂,h₃⟩ := transport P
  have h₄ : 0 ≤ (s-(1-a P-b P))*(s+(1-a P-b P)) :=
    mul_nonneg (by linarith) (by linarith)
  have hs : s^2 + 2*s = 1 := by unfold s; linarith [sq2]
  have hab : a P = b P := by
    have : (a P-b P)^2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _)))
  have heq : (s-(1-a P-b P))*(s+(1-a P-b P)) = 0 :=
    le_antisymm (by linarith [sq_nonneg (a P-b P)]) h₄
  rcases mul_eq_zero.mp heq with ha|ha
  · exact ⟨1,Or.inl rfl,hab,by linarith,hc,hy,by linarith⟩
  · exact ⟨-1,Or.inr rfl,hab,by linarith,hc,hy,by linarith⟩

variable {P : Post} {o : ℝ}
lemma Optimal.mix_eq (h : Optimal P o) : mix o P = s := by
  rw [mix,u,← h.ca,h.dir]
  rcases h.ori with rfl|rfl <;> ring

lemma Optimal.dir_eq (h : Optimal P o) : Positive.dir o P = o*q := by
  rw [Positive.dir,h.mix_eq]
  have hs := s_pos
  rw [div_eq_iff (by linarith : 1+s ≠ 0)]
  unfold s q
  linarith [congrArg (fun z => o*z) sq2]

lemma Optimal.range (h : Optimal P o) : 0 < a P ∧ a P < 1 := by
  rw [h.dir]
  rcases h.ori with rfl|rfl <;> constructor <;> linarith [s_lt,s_pos]

lemma Optimal.prod (h : Optimal P o) : a P*(1-a P) = q*(1-q) := by
  rw [h.dir,s_eq]
  rcases h.ori with rfl|rfl <;> ring

theorem Optimal.var (h : Optimal P o) :
    av P (fun i => B (Positive.dir o P) i ^ 2) = q^2 := by
  rw [moment_B,h.dir_eq,h.cost,h.fair,h.cov,← h.ca,h.dir,s_eq]
  rcases h.ori with rfl|rfl <;> linarith [q_sq]

open Lean in
run_cmd do
  for n in #[``J_nonneg, ``zero_errors, ``zero_law, ``Optimal.var] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
end
