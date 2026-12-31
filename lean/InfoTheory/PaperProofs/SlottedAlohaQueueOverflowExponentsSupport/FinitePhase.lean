import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Drift
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Reverse drift from a finite collection of tilted transitions. Stationary
balance on clipped functions gives a lower bound on the entire tail sequence. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift.Stationary
open Set Real Filter Topology
variable {S Ω : Type*} (P : Stationary S Ω)
variable {Q : S → ℕ} {V f : S → ℝ} {x C D L d : ℝ} {s₀ : S}

lemma tail_sum (n : ℕ) (Q : S → ℕ) :
    HasSum (fun s => if n ≤ Q s then P.mass s else 0) (P.tail Q n) := by
  apply Summable.hasSum
  exact Summable.of_nonneg_of_le (fun s => by split <;> simp [P.nonneg])
    (fun s => by split <;> simp [P.nonneg]) P.total.summable

lemma reverse (hf : ∀ s, f s ∈ Icc 0 L) {n : ℕ} (hn : Q s₀ < n)
    (hd : ∀ s, Q s < n → f s ≤ P.mean f s)
    (hd₀ : f s₀ + d ≤ P.mean f s₀) :
    P.mass s₀ * d ≤ P.tail Q n * L := by
  classical
  have hb (s : S) : 0 ≤ P.mean f s :=
    tsum_nonneg fun i => mul_nonneg (P.pos s i) (hf _).1
  have hh (s : S) : P.mass s * f s + (if s = s₀ then P.mass s₀ * d else 0) ≤
      P.mass s * P.mean f s + (if n ≤ Q s then P.mass s else 0)*L := by
    by_cases hs : s = s₀
    · subst s
      rw [ite_eq_left rfl,ite_eq_right hn.not_ge,zero_mul,add_zero,← mul_add]
      exact mul_le_mul_of_nonneg_left hd₀ (P.nonneg _)
    rw [ite_eq_right hs,add_zero]
    split
    · exact (mul_le_mul_of_nonneg_left (hf s).2 (P.nonneg _)).trans
        (le_add_of_nonneg_left (mul_nonneg (P.nonneg _) (hb _)))
    · rename_i h
      rw [zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_left (hd s (lt_of_not_ge h)) (P.nonneg _)
  have hx := hasSum_le hh ((P.bounded hf).hasSum.add (hasSum_ite_eq s₀ (P.mass s₀*d)))
    ((P.invariant f L hf).add ((P.tail_sum n Q).mul_right L))
  linarith

/-- A finite-event certificate. The witness vanishes after subtracting C
at level zero. It must have strict positive drift somewhere in the support. -/
theorem reverse_bound (hx : 1 < x) (hc : 0 ≤ C) (hD : 0 < D)
    (_hv : ∀ s, Q s = 0 → V s ≤ C)
    (hs : 0 < P.mass s₀) (h₀ : C < V s₀)
    (hh : ∀ s, C < V s → ∃ A : Finset Ω,
      V s < ∑ i ∈ A, P.prob s i*V (P.next s i) ∧
      ∀ i ∈ A, V (P.next s i) ≤ D*x^(Q s)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ P.tail Q n*x^n := by
  obtain ⟨A,hA,hA'⟩ := hh s₀ h₀
  let d := (∑ i ∈ A, P.prob s₀ i * V (P.next s₀ i))-V s₀
  have hd : 0 < d := sub_pos.mpr hA
  refine ⟨P.mass s₀*d/D,div_pos (mul_pos hs hd) hD,?_⟩
  filter_upwards [eventually_gt_atTop (Q s₀)] with n hn
  let L := D*x^n
  have hl : 0 ≤ L := (mul_pos hD (pow_pos (zero_lt_one.trans hx) n)).le
  let f := fun s => min (max (V s-C) 0) L
  have hf (s : S) : f s ∈ Icc 0 L := ⟨le_min (le_max_right _ _) hl,min_le_right _ _⟩
  have step (s : S) (hs' : Q s < n) (F : Finset Ω)
      (hF : ∀ i ∈ F, V (P.next s i) ≤ D*x^(Q s)) :
      ∑ i ∈ F, P.prob s i * V (P.next s i) ≤ P.mean f s + C := by
    have hrow := (P.bounded_row hf s).add ((P.row s).summable.mul_right C)
    have hsum := hrow.sum_le_tsum F (fun i _ =>
      add_nonneg (mul_nonneg (P.pos s i) (hf _).1) (mul_nonneg (P.pos s i) hc))
    rw [Summable.tsum_add (P.bounded_row hf s) ((P.row s).summable.mul_right C),
      ((P.row s).mul_right C).tsum_eq,one_mul] at hsum
    refine (Finset.sum_le_sum ?_).trans hsum
    intro i hi
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (P.pos s i)
    rw [← sub_le_iff_le_add]
    exact le_min (le_max_left _ _) ((sub_le_self _ hc).trans ((hF i hi).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx.le hs'.le) hD.le)))
  have hd' (s : S) (hs' : Q s < n) : f s ≤ P.mean f s := by
    have hp : 0 ≤ P.mean f s := tsum_nonneg fun i => mul_nonneg (P.pos s i) (hf _).1
    refine (min_le_left _ _).trans (max_le ?_ hp)
    rcases le_or_gt (V s) C with he|he
    · exact (sub_nonpos.mpr he).trans hp
    obtain ⟨F,hF,hF'⟩ := hh s he
    exact sub_le_iff_le_add.mpr (hF.le.trans (step s hs' F hF'))
  have he₀ : f s₀ + d ≤ P.mean f s₀ := by
    have hu : f s₀ ≤ V s₀-C := min_le_of_left_le (max_le le_rfl (sub_pos.mpr h₀).le)
    unfold d
    linarith only [hu,step s₀ hn A hA']
  have ht := P.reverse hf hn hd' he₀
  rw [div_le_iff₀ hD,mul_right_comm,mul_assoc]
  exact ht

theorem upper_rate (hx : 1 < x) (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ P.tail Q n*x^n) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, -((n:ℝ)⁻¹ * log (P.tail Q n)) ≤ log x + ε := by
  obtain ⟨c,hc,hh⟩ := h
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (-log c/ε)
  filter_upwards [hh,eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hge hpos
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hpos
  have hp := pow_pos (zero_lt_one.trans hx) n
  have ht := pos_of_mul_pos_left (hc.trans_le hn) hp.le
  have hlog := log_le_log hc hn
  rw [log_mul ht.ne' hp.ne',log_pow] at hlog
  have hε' := (div_lt_iff₀ hε).mp (hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hge))
  rw [← mul_neg,inv_mul_le_iff₀ hn']
  linarith

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift.Stationary
end

/-! A finite-phase Collatz–Wielandt test. Convexity makes the subsolution
strict at every larger power. This permits finite truncation even for
unbounded arrivals. No differentiability of the spectral radius is needed. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift
open Set Real Filter Topology

variable {Ω S R : Type*} {u x C : ℝ}

lemma power_strict {p z : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (ht : HasSum p 1)
    (hz : ∀ i, 0 ≤ z i) (he : ∃ m : ℝ, 1 ≤ m ∧ HasSum (fun i => p i*z i) m)
    (hv : ∃ i, 0 < p i ∧ z i ≠ 1) (hu : 1 < u) :
    ∃ F : Finset Ω, 1 < ∑ i ∈ F, p i*(z i)^u := by
  classical
  obtain ⟨j,hj,hj'⟩ := hv
  obtain ⟨m,hm,hs⟩ := he
  let g := fun i => p i*(1+u*(z i-1))
  have hg : HasSum g (1+(m-1)*u) := by
    convert ht.add ((hs.sub ht).mul_right u) using 1
    funext i
    unfold g
    ring
  have hle (i : Ω) : g i ≤ p i * (z i)^u := by
    apply mul_le_mul_of_nonneg_left _ (hp i)
    simpa using one_add_mul_self_le_rpow_one_add (show -1 ≤ z i-1 by linarith [hz i]) hu.le
  have hlt : g j < p j * (z j)^u := by
    apply mul_lt_mul_of_pos_left _ hj
    simpa using one_add_mul_self_lt_rpow_one_add (show -1 ≤ z j-1 by linarith [hz j])
      (sub_ne_zero.mpr hj') hu
  let d := p j*(z j)^u - g j
  have hd : 0 < d := sub_pos.mpr hlt
  have hb : 1 < 1+(m-1)*u+d := by nlinarith
  have hf := hg.add (hasSum_ite_eq j d)
  obtain ⟨F,hF⟩ := (hf.eventually (lt_mem_nhds hb)).exists
  refine ⟨F,hF.trans_le (Finset.sum_le_sum ?_)⟩
  intro i _
  split
  · rename_i heq
    subst i; unfold d; linarith
  rw [add_zero]; exact hle i

/-- Above level zero, the ratio of the exponential witness at the next
state to its present value has one of finitely many laws. The zero ratios
record exits from the accessible phase class. -/
structure PhaseTest (P : Stationary S Ω) (R : Type*) (Q : S → ℕ) (x : ℝ) where
  weight : S → ℝ
  nonneg : ∀ s, 0 ≤ weight s
  cap : ℝ
  positive : 0 < cap
  bounded : ∀ s, weight s ≤ cap
  point : ∃ s, 0 < P.mass s ∧ cap < weight s*x^(Q s)
  prob : R → Ω → ℝ
  pos : ∀ r i, 0 ≤ prob r i
  total : ∀ r, HasSum (prob r) 1
  z : R → Ω → ℝ
  ratio_nn : ∀ r i, 0 ≤ z r i
  variation : ∀ r, ∃ i, 0 < prob r i ∧ z r i ≠ 1
  test : ∀ r, ∃ m : ℝ, 1 ≤ m ∧ HasSum (fun i => prob r i*z r i) m
  step : ∀ s, 0 < Q s → 0 < weight s → ∃ r, ∀ i, P.prob s i = prob r i ∧
    weight (P.next s i)*x^(Q (P.next s i)) = z r i*(weight s*x^(Q s))

variable {P : Stationary S Ω} [Fintype R] {Q : S → ℕ}

theorem PhaseTest.lower (T : PhaseTest P R Q x) (hx : 1 < x) (hu : 1 < u) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ P.tail Q n*(x^u)^n := by
  classical
  have hx₀ := zero_lt_one.trans hx
  have hu₀ := zero_lt_one.trans hu
  choose F hF using fun r => power_strict (T.pos r) (T.total r) (T.ratio_nn r)
    (T.test r) (T.variation r) hu
  let D := 1 + ∑ r, ∑ i ∈ F r, (T.z r i)^u
  have hn (r : R) (i : Ω) : 0 ≤ (T.z r i)^u := rpow_nonneg (T.ratio_nn r i) _
  have hn' (r : R) : 0 ≤ ∑ i ∈ F r, (T.z r i)^u := Finset.sum_nonneg fun i _ => hn r i
  have hD : 0 < D := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun r _ => hn' r))
  have hd (r : R) (i : Ω) (hi : i ∈ F r) : (T.z r i)^u ≤ D := by
    exact (Finset.single_le_sum (f:=fun j => (T.z r j)^u) (fun j _ => hn r j) hi).trans
      ((Finset.single_le_sum (fun k _ => hn' k) (Finset.mem_univ r)).trans
        (le_add_of_nonneg_left zero_le_one))
  let V := fun s => (T.weight s*x^(Q s))^u
  obtain ⟨s₀,hp,hc⟩ := T.point
  have hcap := rpow_pos_of_pos T.positive u
  apply P.reverse_bound (V:=V) (one_lt_rpow hx hu₀) hcap.le (mul_pos hD hcap) _ hp
    (rpow_lt_rpow T.positive.le hc hu₀)
  · intro s hs
    have hw : T.cap < T.weight s*x^(Q s) := by
      by_contra! he
      exact hs.not_ge (rpow_le_rpow (mul_nonneg (T.nonneg s) (pow_pos hx₀ _).le) he hu₀.le)
    have h₁ : 0 < Q s := by
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he,pow_zero,mul_one] at hw
      exact hw.not_ge (T.bounded s)
    have h₂ := T.positive.trans hw
    obtain ⟨r,hr⟩ := T.step s h₁ (pos_of_mul_pos_left h₂ (pow_pos hx₀ _).le)
    have hid (i : Ω) : V (P.next s i) = (T.z r i)^u * V s := by
      unfold V; rw [(hr i).2,mul_rpow (T.ratio_nn r i) h₂.le]
    refine ⟨F r,?_,?_⟩
    · have ht : V s < (∑ i ∈ F r, T.prob r i * (T.z r i)^u) * V s :=
        lt_mul_of_one_lt_left (hcap.trans hs) (hF r)
      rw [Finset.sum_mul] at ht
      refine ht.trans_eq (Finset.sum_congr rfl ?_)
      intro i _
      rw [(hr i).1,hid,mul_assoc]
    intro i hi
    rw [hid, mul_assoc]
    apply mul_le_mul (hd r i hi) _ (hcap.trans hs).le hD.le
    unfold V
    rw [mul_rpow (T.nonneg _) (pow_pos hx₀ _).le,← rpow_natCast_mul hx₀.le,
      mul_comm (Q s : ℝ),rpow_mul_natCast hx₀.le]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow (T.nonneg _) (T.bounded s) hu₀.le)
      (pow_pos (rpow_pos_of_pos hx₀ _) _).le
  intro s hs
  unfold V
  rw [hs,pow_zero,mul_one]
  exact rpow_le_rpow (T.nonneg _) (T.bounded s) hu₀.le

theorem PhaseTest.upper (T : PhaseTest P R Q x) (hx : 1 < x) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, -((n:ℝ)⁻¹ * log (P.tail Q n)) ≤ log x + ε := by
  intro ε hε
  have hl := log_pos hx
  let u := 1 + ε/2 / log x
  have hu : 1 < u := lt_add_of_pos_right _ (div_pos (half_pos hε) hl)
  have ht := P.upper_rate (one_lt_rpow hx (zero_lt_one.trans hu))
    (T.lower hx hu) (ε/2) (half_pos hε)
  rw [log_rpow (zero_lt_one.trans hx),show u * log x + ε/2 = log x + ε by
    unfold u; rw [add_mul,div_mul_cancel₀ _ hl.ne'];ring] at ht
  exact ht

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift
end
