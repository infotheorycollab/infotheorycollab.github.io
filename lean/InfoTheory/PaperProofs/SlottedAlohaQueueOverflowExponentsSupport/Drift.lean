import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.CitedInputs
import Mathlib.Topology.Algebra.InfiniteSum.Real
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.MultiUser

/-! A countable-state Foster bound. Stationarity is tested only on bounded
functions. Truncating above the maximum on each finite set gives a bound
independent of the set, without postulating integrability under stationarity. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift
open Set Real Filter Topology

structure Stationary (S Ω : Type*) where
  mass : S → ℝ
  nonneg : ∀ s, 0 ≤ mass s
  total : HasSum mass 1
  prob : S → Ω → ℝ
  pos : ∀ s i, 0 ≤ prob s i
  row : ∀ s, HasSum (prob s) 1
  next : S → Ω → S
  invariant : ∀ (f : S → ℝ) (L : ℝ), (∀ s, f s ∈ Icc 0 L) →
    HasSum (fun s => mass s * ∑' i, prob s i * f (next s i)) (∑' s, mass s * f s)

namespace Stationary
variable {S Ω : Type*} (P : Stationary S Ω) {f V : S → ℝ} {L ρ B x : ℝ}

def mean (V : S → ℝ) (s : S) := ∑' i, P.prob s i * V (P.next s i)

lemma bounded (hf : ∀ s, f s ∈ Icc 0 L) :
    Summable (fun s => P.mass s * f s) :=
  Summable.of_nonneg_of_le (fun s => mul_nonneg (P.nonneg s) (hf s).1)
    (fun s => mul_le_mul_of_nonneg_left (hf s).2 (P.nonneg s))
    (P.total.summable.mul_right L)

lemma bounded_row (hf : ∀ s, f s ∈ Icc 0 L) (s : S) :
    Summable (fun i => P.prob s i * f (P.next s i)) :=
  Summable.of_nonneg_of_le (fun i => mul_nonneg (P.pos s i) (hf _).1)
    (fun i => mul_le_mul_of_nonneg_left (hf _).2 (P.pos s i))
    ((P.row s).summable.mul_right L)

lemma bounded_mean (hf : ∀ s, f s ∈ Icc 0 L) (s : S) :
    P.mean f s ≤ L := by
  have ht := (P.bounded_row hf s).tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_left (hf _).2 (P.pos s i))
    ((P.row s).summable.mul_right L)
  rwa [((P.row s).mul_right L).tsum_eq,one_mul] at ht

def DriftBound (V : S → ℝ) (ρ B : ℝ) :=
  (∀ s, 0 ≤ V s) ∧ 0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ B ∧ ∀ s,
    Summable (fun i => P.prob s i * V (P.next s i)) ∧ P.mean V s ≤ ρ*V s + B

lemma partial_bound (h : P.DriftBound V ρ B) (A : Finset S) :
    ∑ s ∈ A, P.mass s * V s ≤ B / (1-ρ) := by
  classical
  obtain ⟨hv,hr,hr',hb,hd⟩ := h
  let L := ∑ s ∈ A, V s
  let f := fun s => min (V s) L
  have hl : 0 ≤ L := Finset.sum_nonneg (fun s _ => hv s)
  have hf : ∀ s, f s ∈ Icc 0 L := fun s => ⟨le_min (hv s) hl,min_le_right _ _⟩
  let g := fun s => if s ∈ A then P.mass s * V s else 0
  have hg : HasSum g (∑ s ∈ A, P.mass s * V s) := by
    have he : ∑ s ∈ A, g s = ∑ s ∈ A, P.mass s * V s :=
      Finset.sum_congr rfl (fun s hs => ite_eq_left hs)
    rw [← he]
    exact hasSum_sum_of_ne_finset_zero (fun s hs => ite_eq_right hs)
  have hstep (s : S) : P.mass s * P.mean f s + g s * (1-ρ) ≤
      P.mass s * f s + P.mass s * B := by
    have hrow : P.mean f s ≤ ρ*V s + B :=
      ((P.bounded_row hf s).tsum_le_tsum
        (fun i => mul_le_mul_of_nonneg_left (min_le_left _ _) (P.pos s i))
        (hd s).1).trans (hd s).2
    have hp := P.nonneg s
    by_cases hs : s ∈ A
    · have he : f s = V s := min_eq_left (Finset.single_le_sum (fun j _ => hv j) hs)
      rw [he,show g s = P.mass s * V s from ite_eq_left hs]
      linarith only [mul_le_mul_of_nonneg_left hrow hp]
    rw [show g s = 0 from ite_eq_right hs,zero_mul,add_zero,← mul_add]
    apply mul_le_mul_of_nonneg_left _ hp
    rcases le_total (V s) L with hh|hh
    · rw [show f s = V s from min_eq_left hh]
      exact hrow.trans (add_le_add_left (mul_le_of_le_one_left (hv s) hr'.le) _)
    rw [show f s = L from min_eq_right hh]
    exact (P.bounded_mean hf s).trans (le_add_of_nonneg_right hb)
  have hsum := hasSum_le hstep ((P.invariant f L hf).add (hg.mul_right (1-ρ)))
    ((P.bounded hf).hasSum.add (P.total.mul_right B))
  rw [le_div_iff₀ (sub_pos.mpr hr')]
  linarith

theorem integrable (h : P.DriftBound V ρ B) :
    Summable (fun s => P.mass s * V s) ∧
    ∑' s, P.mass s * V s ≤ B/(1-ρ) := by
  have hs := summable_of_sum_le (fun s => mul_nonneg (P.nonneg s) (h.1 s))
    (P.partial_bound h)
  exact ⟨hs,hs.tsum_le_of_sum_le (P.partial_bound h)⟩

def tail (Q : S → ℕ) (n : ℕ) := ∑' s, if n ≤ Q s then P.mass s else 0

theorem markov (h : P.DriftBound V ρ B) (hx : 1 < x) (Q : S → ℕ)
    (hq : ∀ s, x^(Q s) ≤ V s) (n : ℕ) :
    0 ≤ P.tail Q n ∧ P.tail Q n ≤ (B/(1-ρ)) * x^(-(n:ℝ)) := by
  obtain ⟨hs,hb⟩ := P.integrable h
  have hx₀ := zero_lt_one.trans hx
  have h₀ (s : S) : 0 ≤ if n ≤ Q s then P.mass s else 0 := by split; exact P.nonneg s; exact le_rfl
  have h₁ (s : S) : (if n ≤ Q s then P.mass s else 0) * x^n ≤ P.mass s * V s := by
    split
    · rename_i hn
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hx.le hn).trans (hq s)) (P.nonneg s)
    rw [zero_mul]
    exact mul_nonneg (P.nonneg s) (h.1 s)
  have hh := Summable.of_nonneg_of_le (fun s => mul_nonneg (h₀ s) (pow_pos hx₀ n).le) h₁ hs
  refine ⟨tsum_nonneg h₀,?_⟩
  rw [rpow_neg hx₀.le,rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (pow_pos hx₀ n)]
  unfold tail
  rw [← tsum_mul_right]
  exact (hh.tsum_le_tsum h₁ hs).trans hb

theorem rate (h : P.DriftBound V ρ B) (hx : 1 < x) (Q : S → ℕ)
    (hq : ∀ s, x^(Q s) ≤ V s) (hp : ∀ n, 0 < P.tail Q n) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, log x - ε ≤ -((n:ℝ)⁻¹ * log (P.tail Q n)) := by
  apply fosterLyapunovTailBound_proved 1 (P.tail Q) x hp _ hx
  exact ⟨1,B/(1-ρ),one_pos,div_nonneg h.2.2.2.1 (sub_nonneg.mpr h.2.2.1.le),
    fun n => by rw [div_one]; exact P.markov h hx Q hq n⟩

end Stationary
end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift
end

/-! Theorem 8(1) for a stationary kernel with the indicated conditional
increment MGFs. Inactive terms are absorbed uniformly even on the empty face. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift
open Set Real Filter Topology
variable {N : ℕ} {Ω : Type*} {x y : ℝ}
abbrev State (N : ℕ) := Fin N → ℕ
def size (q : State N) := ∑ i, q i
def active (q : State N) := (Finset.univ.filter fun i => 0 < q i).card
def term (x y : ℝ) (q : State N) (i : Fin N) := (x/y)^(q i) * y^(size q)
def V (x y : ℝ) (q : State N) := ∑ i, term x y q i

variable (P : Stationary (State N) Ω)

def Faces (x y : ℝ) (a b : ℕ → ℝ) :=
  ∀ (q : State N) (i : Fin N), HasSum
    (fun o => P.prob q o * (term x y (P.next q o) i / term x y q i))
    (if 0 < q i then a (active q - 1) else b (active q))

lemma term_pos (hx : y < x) (hy : 1 ≤ y) (q : State N) (i : Fin N) :
    0 < term x y q i := by
  have hy₀ := zero_lt_one.trans_le hy
  have hx₀ := hy₀.trans hx
  unfold term; positivity

lemma term_le (hx : y < x) (hy : 1 ≤ y) (q : State N) (i : Fin N) :
    term x y q i ≤ V x y q :=
  Finset.single_le_sum (fun j _ => (term_pos hx hy q j).le) (Finset.mem_univ i)

lemma dominates (hx : y < x) (hy : 1 ≤ y) (q : State N) (i : Fin N) :
    x^(q i) ≤ V x y q := by
  have hy₀ := zero_lt_one.trans_le hy
  have hx₀ := hy₀.trans hx
  have hi : q i ≤ size q := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  refine le_trans ?_ (term_le hx hy q i)
  unfold term
  rw [div_pow]
  exact (div_mul_cancel₀ _ (pow_pos hy₀ (q i)).ne').symm.trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy hi) (by positivity))

variable {a b : ℕ → ℝ}

lemma sum_faces (hx : y < x) (hy : 1 ≤ y) (hf : Faces P x y a b) (q : State N) :
    HasSum (fun o => P.prob q o * V x y (P.next q o))
      (∑ i, (if 0 < q i then a (active q - 1) else b (active q)) * term x y q i) := by
  have hs (i : Fin N) :
      HasSum (fun o => P.prob q o * term x y (P.next q o) i)
        ((if 0 < q i then a (active q - 1) else b (active q)) * term x y q i) := by
    convert (hf q i).mul_right (term x y q i) using 1
    funext o
    rw [mul_assoc,div_mul_cancel₀ _ (term_pos hx hy q i).ne']
  simpa only [V,Finset.mul_sum] using hasSum_sum (s := Finset.univ) (fun i _ => hs i)

lemma contraction (hN : 1 ≤ N) (hx : y < x) (hy : 1 ≤ y)
    (hf : Faces P x y a b) (ha : ∀ m < N, a m < 1) :
    ∃ ρ B, P.DriftBound (V x y) ρ B := by
  have hn : (Finset.range N).Nonempty := ⟨0,Finset.mem_range.mpr hN⟩
  obtain ⟨r,hr,hr'⟩ := Finset.exists_max_image (Finset.range N) a hn
  obtain ⟨m,hm,hm'⟩ := Finset.exists_max_image (Finset.range (N+1)) b
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  let R := max 0 (a r)
  let M := max 0 (b m)
  have hr₀ : 0 ≤ R := le_max_left _ _
  have hm₀ : 0 ≤ M := le_max_left _ _
  have hR : R < 1 := max_lt one_pos (ha _ (Finset.mem_range.mp hr))
  obtain ⟨K,hK⟩ := thm8_part1_lyapunov_contraction (N:=N) hx hy hR hm₀
  let B := (N:ℝ)*M*y^(N*K)
  have hy₀ := zero_lt_one.trans_le hy
  have hx₀ := hy₀.trans hx
  have hb : 0 ≤ B := by unfold B; positivity
  have hv (q : State N) : 0 ≤ V x y q :=
    Finset.sum_nonneg (fun i _ => (term_pos hx hy q i).le)
  refine ⟨(1+R)/2,B,hv,by linarith,by linarith,hb,?_⟩
  intro q
  have h₀ : active q ≤ N := by
    unfold active
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hstep (i : Fin N) :
      (if 0 < q i then a (active q - 1) else b (active q)) * term x y q i ≤
      R*term x y q i + M*y^(size q) := by
    split
    · have h₁ : a (active q - 1) ≤ R :=
        (hr' _ (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
      exact (mul_le_mul_of_nonneg_right h₁ (term_pos hx hy q i).le).trans
        (le_add_of_nonneg_right (by positivity))
    rename_i he
    have h₂ : b (active q) ≤ M :=
      (hm' _ (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
    have he' : term x y q i = y^(size q) := by simp [term,show q i = 0 by omega]
    rw [he']
    exact (mul_le_mul_of_nonneg_right h₂ (pow_pos hy₀ _).le).trans
      (le_add_of_nonneg_left (by positivity))
  have hs := sum_faces P hx hy hf q
  refine ⟨hs.summable,hs.tsum_eq.trans_le ?_⟩
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hstep i)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  change R*V x y q + (N:ℝ)*M*y^(size q) ≤ _
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N)) q
    ⟨⟨0,hN⟩,Finset.mem_univ _⟩
  rcases le_total K (q j) with hj₀|hj₀
  · have hid : (N:ℝ)*M*y^(size q) = (N:ℝ)*M*(y/x)^(q j)*term x y q j := by
      unfold term
      rw [div_pow,div_pow]
      field_simp
    have ha' := mul_le_mul_of_nonneg_right (hK _ hj₀) (term_pos hx hy q j).le
    rw [← hid] at ha'
    linarith only [ha',hb,mul_le_mul_of_nonneg_left (term_le hx hy q j)
      (show 0 ≤ (1-R)/2 by linarith)]
  have hg : size q ≤ N*K := by
    have hu := Finset.sum_le_sum (s:=Finset.univ) (fun i hi => (hj i hi).trans hj₀)
    simpa [size] using hu
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (hv q))
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy hg) (by positivity))

theorem symmetric_bound (i : Fin N) (hx : y < x) (hy : 1 ≤ y)
    (hf : Faces P x y a b) (ha : ∀ m < N, a m < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, P.tail (fun q => q i) n ≤ C*x^(-(n:ℝ)) := by
  obtain ⟨ρ,B,h⟩ := contraction P (Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt))
    hx hy hf ha
  exact ⟨B/(1-ρ),div_nonneg h.2.2.2.1 (sub_nonneg.mpr h.2.2.1.le),
    fun n => (P.markov h (hy.trans_lt hx) (fun q => q i) (fun q => dominates hx hy q i) n).2⟩

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift
end
