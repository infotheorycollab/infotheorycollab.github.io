import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Shell
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.FinitePhase

/-! A uniform strictification at a boundary tilt. A single positive-probability
tagged departure with no arrivals suffices, even when rival weights vary. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift
open Set Real Filter Topology
variable {N : ℕ} {Ω : Type*} {x y t : ℝ}

def gap (x t : ℝ) := 1+t*(x⁻¹-1)-(x⁻¹)^t

lemma gap_pos (hx : 1 < x) (ht : 0 < t) (ht' : t < 1) : 0 < gap x t := by
  have hp := zero_lt_one.trans hx
  have hs : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  unfold gap
  apply sub_pos.mpr
  simpa using rpow_one_add_lt_one_add_mul_self (show -1 ≤ x⁻¹-1 by linarith [inv_pos.mpr hp])
    (sub_ne_zero.mpr hs.ne) ht ht'

lemma strict_row {p z : Ω → ℝ} (hp : ∀ o, 0 ≤ p o) (hz : ∀ o, 0 ≤ z o)
    (htot : HasSum p 1) {m : ℝ} (hs : HasSum (fun o => p o*z o) m)
    (ht : 0 < t) (ht' : t < 1) :
    Summable (fun o => p o*(z o)^t) ∧ (∑' o, p o*(z o)^t) ≤ 1+t*(m-1) ∧
    ∀ j, (∑' o, p o*(z o)^t) ≤ 1+t*(m-1)-p j*(1+t*(z j-1)-(z j)^t) := by
  classical
  let g := fun i => p i*(1+t*(z i-1))
  have hg : HasSum g (1+t*(m-1)) := by
    convert htot.add ((hs.sub htot).mul_left t) using 1
    funext i
    unfold g
    ring
  have hle (i : Ω) : p i*(z i)^t ≤ g i := by
    apply mul_le_mul_of_nonneg_left _ (hp i)
    simpa using rpow_one_add_le_one_add_mul_self (show -1 ≤ z i-1 by linarith [hz i]) ht.le ht'.le
  have h := Summable.of_nonneg_of_le (fun i => mul_nonneg (hp i) (rpow_nonneg (hz i) _))
    hle hg.summable
  refine ⟨h,(h.tsum_le_tsum hle hg.summable).trans_eq hg.tsum_eq,fun j => ?_⟩
  have hf := hg.sub (hasSum_ite_eq j (p j*(1+t*(z j-1)-(z j)^t)))
  refine hasSum_le ?_ h.hasSum hf
  intro i
  split
  · rename_i he;subst i;unfold g;linarith
  rw [sub_zero]; exact hle i

variable (P : Stationary (State N) Ω)
structure PowerRows (x y : ℝ) (W : State N → Fin N → ℝ) (d C : ℝ) : Prop where
  low : ∀ q j, term x y q j ≤ W q j
  high : ∀ q j, W q j ≤ C*term x y q j
  active : ∀ q j, 0 < q j →
    ∃ o, d ≤ P.prob q o ∧ W (P.next q o) j / W q j = x⁻¹
  rows : ∀ q j, ∃ m ≤ (if 0 < q j then 1 else C),
    HasSum (fun o => P.prob q o * (W (P.next q o) j / W q j)) m

lemma term_pow (hx : y < x) (hy : 1 ≤ y) (q : State N) (j : Fin N) :
    term (x^t) (y^t) q j = (term x y q j)^t := by
  have hy' := zero_lt_one.trans_le hy
  have hx' := hy'.trans hx
  have hp := div_pos hx' hy'
  unfold term
  rw [← div_rpow hx'.le hy'.le,mul_rpow (pow_pos hp _).le (pow_pos hy' _).le,
    ← rpow_natCast_mul hp.le,← rpow_natCast_mul hy'.le,mul_comm (q j:ℝ),
    mul_comm (size q:ℝ),rpow_mul_natCast hp.le,rpow_mul_natCast hy'.le]

theorem power_bound (i : Fin N) (hx : y < x) (hy : 1 ≤ y) (ht : 0 < t) (ht' : t < 1)
    {d C : ℝ} (hd : 0 < d) (hc : 0 < C)
    {W : State N → Fin N → ℝ} (h : PowerRows P x y W d C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, P.tail (fun q => q i) n ≤ B*(x^t)^(-(n:ℝ)) := by
  let R := max 0 (1-d*gap x t)
  have hgap := gap_pos (hy.trans_lt hx) ht ht'
  have hr : R < 1 := max_lt one_pos (by nlinarith)
  have hr' : 0 ≤ R := le_max_left _ _
  have hy' := zero_lt_one.trans_le hy
  have hx' := hy'.trans hx
  have hw (q : State N) (j : Fin N) : 0 < W q j := (term_pos hx hy _ _).trans_le (h.low q j)
  refine weighted_bound P i (rpow_lt_rpow hy'.le hx ht) (one_le_rpow hy ht.le)
    (fun q j => W q j ^ t) ?_ hr' hr (M:=(1+t*C)*C^t) (by positivity) ?_
  · intro q j
    rw [term_pow hx hy]
    exact rpow_le_rpow (term_pos hx hy _ _).le (h.low q j) ht.le
  intro q j
  obtain ⟨m,hm,hs⟩ := h.rows q j
  obtain ⟨hsm,hle,hg⟩ := strict_row (P.pos q)
    (fun o => (div_pos (hw (P.next q o) j) (hw q j)).le) (P.row q) hs ht ht'
  have he (o : Ω) :
      P.prob q o * (W (P.next q o) j / W q j)^t * W q j ^ t =
        P.prob q o * W (P.next q o) j ^ t := by
    rw [div_rpow (hw _ _).le (hw _ _).le,mul_assoc,div_mul_cancel₀ _ (rpow_pos_of_pos (hw _ _) _).ne']
  have hsum := hsm.hasSum.mul_right (W q j ^ t)
  simp only [he] at hsum
  refine ⟨hsum.summable,hsum.tsum_eq.trans_le ?_⟩
  by_cases hj : 0 < q j
  · rw [if_pos hj] at hm
    obtain ⟨o,ho,heq⟩ := h.active q j hj
    specialize hg o
    rw [heq] at hg
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine mul_le_mul_of_nonneg_right (hg.trans (le_trans ?_ (le_max_right _ _)))
      (rpow_pos_of_pos (hw q j) _).le
    have := mul_le_mul_of_nonneg_right ho hgap.le
    unfold gap at *
    nlinarith
  rw [if_neg hj] at hm
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hr' (rpow_pos_of_pos (hw q j) _).le))
  rw [mul_assoc]
  refine mul_le_mul (hle.trans (by nlinarith)) ?_ (rpow_pos_of_pos (hw q j) _).le (by positivity)
  have hu := rpow_le_rpow (hw q j).le (h.high q j) ht.le
  rw [mul_rpow hc.le (term_pos hx hy _ _).le,← term_pow hx hy,
    show term (x^t) (y^t) q j = (y^t)^(size q) by simp [term,show q j = 0 by omega]] at hu
  exact hu


lemma tail_sum (Q : State N → ℕ) (hQ : ∀ q, ∃ j, Q q ≤ q j) (n : ℕ) :
    P.tail Q n ≤ ∑ j : Fin N, P.tail (fun q => q j) n := by
  have aux (Z : State N → ℕ) : Summable (fun q => if n ≤ Z q then P.mass q else 0) := by
    refine Summable.of_nonneg_of_le ?_ ?_ P.total.summable
    · intro q;split; exact P.nonneg q;exact le_rfl
    intro q;split; exact le_rfl;exact P.nonneg q
  have hs (j : Fin N) : Summable (fun q => if n ≤ q j then P.mass q else 0) :=
    aux (fun q => q j)
  have ht : Summable (fun q => if n ≤ Q q then P.mass q else 0) := aux Q
  refine hasSum_le ?_ ht.hasSum (hasSum_sum (s:=Finset.univ) fun j _ => (hs j).hasSum)
  intro q
  obtain ⟨j,hj⟩ := hQ q
  have hp (k : Fin N) : 0 ≤ if n ≤ q k then P.mass q else 0 := by
    split;exact P.nonneg q;exact le_rfl
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => hp k) (Finset.mem_univ j))
  split
  · rename_i h
    rw [ite_eq_left (h.trans hj)]
  exact hp _

theorem power_rate (hx : y < x) (hy : 1 ≤ y)
    {d C : ℝ} (hd : 0 < d) (hc : 0 < C)
    {W : State N → Fin N → ℝ} (h : PowerRows P x y W d C)
    (Q : State N → ℕ) (hQ : ∀ q, ∃ j, Q q ≤ q j) (hp : ∀ n, 0 < P.tail Q n) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, log x - ε ≤ -((n:ℝ)⁻¹ * log (P.tail Q n)) := by
  intro ε hε
  have hl := log_pos (hy.trans_lt hx)
  let u := min (ε/2) (log x/2)
  have hu : 0 < u := lt_min (by linarith) (by linarith)
  let r := 1-u/log x
  have hr : 0 < r := sub_pos.mpr ((div_lt_iff₀ hl).mpr (by
    linarith [show u ≤ log x/2 from min_le_right _ _]))
  have hr' : r < 1 := sub_lt_self _ (div_pos hu hl)
  choose B hB hB' using fun i : Fin N => power_bound P i hx hy hr hr' hd hc h
  have he := fosterLyapunovTailBound_proved N (P.tail Q) (x^r) hp
    ⟨1,∑ j, B j,one_pos,Finset.sum_nonneg (fun j _ => hB j),fun n => by
      rw [div_one,Finset.sum_mul]
      exact ⟨(hp n).le,(tail_sum P Q hQ n).trans (Finset.sum_le_sum fun j _ => hB' j n)⟩⟩
    (one_lt_rpow (hy.trans_lt hx) hr) (ε/2) (by linarith)
  rw [log_rpow (zero_lt_one.trans (hy.trans_lt hx)),show r*log x = log x-u by
    unfold r;field_simp] at he
  exact he.mono fun _ hn => le_trans (by linarith [show u ≤ ε/2 from min_le_left _ _]) hn

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift
end
