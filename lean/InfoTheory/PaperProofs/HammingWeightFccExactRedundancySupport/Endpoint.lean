import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Chain
import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.LP

/-!
# From infinite chains to feasible circulations

A repeated tuple of windows gives an exact circulation, without a limiting
subsequence. For a separate position encoder, cap its contribution to each
cross-endpoint comparison at T−1, using the same-residue comparison as well.
-/
noncomputable section
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy
open InfoTheory.PaperProofs.SymbolPairFCC
open InfoTheory.PaperProofs.HammingWeightSquareRoot Finset
open scoped Classical

def rate (d : Mode) (T t : ℕ) : ℕ :=
  match d with
  | .full => Limit T t
  | .bin => binMin T t
  | .sep => sepMin T t

variable {d : Mode} {H r T t u v : ℕ} {α : ℝ}

def indicator (d : Mode) (w : Windows H) : ℝ :=
  if d = .sep ∧ Therm w then 1 else 0

def Observed (H : ℕ) (d : Mode) (α : ℝ) (t : ℕ) (S : Fin r → Phase) : Prop :=
  (∀ j i, Allowed d (window (S j) i H)) ∧
  (∀ i, (∑ j, indicator d (window (S j) i H)) ≤ α*t) ∧
    ∀ i h, 1 ≤ h → h ≤ H → ∀ a b,
    (2 - α * lag h a b) * t ≤ ∑ j, SymbolPairFCC.mismatch (S j) i (i+h) a b

theorem obs_cost (ht : 0 < t) {S : Fin r → Phase} (hs : Observed H d α t S) :
    Cost d H α ≤ (r:ℝ)/t := by
  let S' (j : ℕ) := if hj : j < r then S ⟨j,hj⟩ else pulse H
  obtain ⟨u,N,hN,_,hr⟩ := return_time H r S'
  let O (j : Fin r) := orbit (fun i => S j (u+i)) N H
  have ho (j : Fin r) : Circulation (O j) := by
    apply orbit_closed
    intro i hi
    simpa [S', j.isLt] using hr j j.isLt i hi
  let m : Flow H := fun w => (∑ j, O j w) / N / t
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have eval (g : Windows H → ℝ) :
      value m g = (∑ j, value (O j) g) / N / t := by
    simp only [value,m,div_mul_eq_mul_div,sum_div,sum_mul]
    rw [sum_comm]
  have ev (g : Windows H → ℝ) :
      value m g = (∑ i ∈ range N, ∑ j, g (window (S j) (u+i) H)) / N / t := by
    have hw (j : Fin r) (i : ℕ) :
        window (fun a => S j (u+a)) i H = window (S j) (u+i) H := by
      funext a
      simp [window,Nat.add_assoc]
    simp only [eval, O, eval_orbit, hw]
    rw [sum_comm]
  refine cost_le ⟨m, ⟨⟨⟨?_,?_⟩,?_⟩,?_,?_⟩,?_⟩
  · exact fun w => div_nonneg (div_nonneg (sum_nonneg fun j _ => (ho j).1 w) hn.le) ht'.le
  · intro g
    rw [eval,eval]
    exact congrArg (fun x : ℝ => x / N / t) (sum_congr rfl fun j _ => (ho j).2 g)
  · intro h hh hh' a b
    rw [ev, le_div_iff₀ ht', le_div_iff₀ hn]
    calc
      _ = ∑ _i ∈ range N, (2-α*lag h a b)*t := by simp [mul_comm]
      _ ≤ _ := by
        refine sum_le_sum fun i _ => ?_
        simpa only [point,window,Fin.val_zero,Nat.add_zero,Nat.min_eq_left hh',
          SymbolPairFCC.mismatch] using hs.2.2 (u+i) h hh hh' a b
  · intro w hw
    have hz (j : Fin r) (i : ℕ) :
        window (fun a => S j (u+a)) i H ≠ w := by
      have hx : window (fun a => S j (u+a)) i H = window (S j) (u+i) H := by
        funext a; simp [window,Nat.add_assoc]
      rw [hx]
      exact fun he => hw (he ▸ hs.1 j (u+i))
    simp [m,O,orbit,hz]
  · change value m (indicator d) ≤ α
    rw [ev,div_le_iff₀ ht',div_le_iff₀ hn]
    exact (sum_le_sum (s := range N) (fun i _ => hs.2.1 (u+i))).trans (by simp [mul_comm])
  · rw [ev]
    simp [mul_div_cancel_left₀ _ hn.ne']

def readBit (f : ℕ → Bool → Word r) (j : Fin r) : Phase :=
  fun i a => (f i a j,false)

theorem read_sum (f : ℕ → Bool → Word r) (i k : ℕ) (a b : Bool) :
    (∑ j, SymbolPairFCC.mismatch (readBit f j) i k a b) =
      (hammingDist (f i a) (f k b) : ℝ) := by
  rw [hammingDist, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : f i a j = f k b j <;>
    simp [SymbolPairFCC.mismatch,readBit,disagreement,h]

theorem indicator_zero (d : Mode) {w : Windows H} (hb : BinEdge w) : indicator d w = 0 := by
  have hn : ¬Therm w := by
    intro h
    have := hb 0
    rw [h,h] at this
    contradiction
  simp [indicator,hn]

def endpoint (T i : ℕ) (a : Bool) := T*i + bit a*(T-1)

theorem ep_div (hT : 0 < T) (i : ℕ) (a : Bool) : endpoint T i a / T = i := by
  unfold endpoint
  rw [Nat.mul_add_div hT,Nat.div_eq_of_lt (by cases a <;> simp [bit] <;> omega),add_zero]

theorem ep_res (hT : 0 < T) (i : ℕ) (a : Bool) :
    endpoint T i a % T = bit a*(T-1) := by
  unfold endpoint
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by cases a <;> simp [bit] <;> omega)]

theorem ep_gap (hT : 0 < T) {h : ℕ} (hh : 1 ≤ h) (i : ℕ) (a b : Bool) :
    natDist (endpoint T i a) (endpoint T (i+h) b) ≤ T*(h+bit b-bit a)+1 := by
  have hx := Nat.mul_le_mul_left T hh
  unfold endpoint natDist
  rw [Nat.mul_sub T,Nat.mul_add,Nat.mul_add]
  cases a <;> cases b <;> simp [bit] at * <;> omega

theorem lag_credit (ha : (T:ℝ) ≤ α*t) {h : ℕ} (hh : 1 ≤ h) (a b : Bool) {D : ℕ}
    (hg : 2*t ≤ T*(h+bit b-bit a)+D) :
    (2-α*lag h a b)*t ≤ (D:ℝ) := by
  have he : lag h a b = ((h+bit b-bit a : ℕ) : ℝ) := by
    unfold lag
    rw [Nat.cast_sub (by cases a <;> simp [bit]; omega), Nat.cast_add]
  rw [he]
  have hc : 2*(t:ℝ) ≤ T*((h+bit b-bit a : ℕ):ℝ)+D := by exact_mod_cast hg
  linarith only [hc,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) (h+bit b-bit a))]

theorem chain_cost (H : ℕ) (ht : 0 < t) (hT : 0 < T) (ha : (T:ℝ) ≤ α*t)
    (hd : d = .full ∨ d = .bin) (p : ℕ → Word r) (hp : Chain T t p)
    (hb : d = .bin → ∀ x y, x/T = y/T → p x = p y) :
    Cost d H α ≤ (r:ℝ) / t := by
  let f (i : ℕ) (a : Bool) := p (endpoint T i a)
  have hn : d ≠ .sep := by rcases hd with rfl|rfl <;> decide
  apply obs_cost ht (S := readBit f)
  refine ⟨?_,?_,?_⟩
  · intro j i
    refine ⟨fun _ _ => rfl, hd.imp_right (fun h => Or.inl ?_)⟩
    intro k
    simp only [window,readBit,f]
    rw [hb h (endpoint T (i+k.val) true) (endpoint T (i+k.val) false) (by rw [ep_div hT,ep_div hT])]
  · intro i
    have hx : 0 ≤ α*t := (Nat.cast_nonneg _).trans ha
    simpa [indicator,hn] using hx
  · intro i h hh _ a b
    rw [read_sum]
    have hx := hp (endpoint T i a) (endpoint T (i+h) b) (by rw [ep_div hT,ep_div hT]; omega)
    apply lag_credit ha hh
    unfold f
    have := ep_gap hT hh i a b
    omega


def thermostat : Phase := fun _ a => (a,false)

theorem clipped (hT : 0 < T) (p : ℕ → Word u) (q : ℕ → Word v)
    (hp : Chain T t (fun w => Fin.append (p (w%T)) (q (w/T))))
    (i h : ℕ) (hh : 1 ≤ h) (a b : Bool) :
    2*t ≤ T*(h+bit b-bit a) +
      ((if a=b then 0 else min u (T-1)) + hammingDist (q i) (q (i+h))) := by
  have get (a b : Bool) := hp (endpoint T i a) (endpoint T (i+h) b)
    (by rw [ep_div hT,ep_div hT]; omega)
  simp only [ep_div hT,ep_res hT,append_dist] at get
  have hs := get false false
  rw [hammingDist_self,zero_add] at hs
  have he : natDist (endpoint T i false) (endpoint T (i+h) false) = T*h := by
    simp [natDist, endpoint, bit, Nat.mul_add]
  rw [he] at hs
  have hv := get a b
  have hd := ep_gap hT hh i a b
  have hx : hammingDist (p (bit a*(T-1))) (p (bit b*(T-1))) ≤ u := by
    simpa using (hammingDist_le_card_fintype (x := p (bit a*(T-1))) (y := p (bit b*(T-1))))
  rw [Nat.mul_sub T,Nat.mul_add T]
  rw [Nat.mul_sub T,Nat.mul_add T] at hd
  cases a <;> cases b <;> simp [bit] at * <;> omega

theorem sep_cost (H : ℕ) (ht : 0 < t) (hT : 0 < T) (ha : (T:ℝ) ≤ α*t)
    (p : ℕ → Word u) (q : ℕ → Word v)
    (hp : Chain T t (fun w => Fin.append (p (w%T)) (q (w/T)))) :
    Cost .sep H α ≤ ((u+v:ℕ):ℝ)/t := by
  let n := min u (T-1)
  let f (i : ℕ) (_ : Bool) := q i
  let S : Fin (n+v) → Phase := Fin.append (fun _ => thermostat) (readBit f)
  have obs : Observed H .sep α t S := by
    refine ⟨?_,?_,?_⟩
    · intro j i
      refine Fin.addCases (m := n) (n := v) ?_ ?_ j
      · intro k
        simp only [S,Fin.append_left]
        exact ⟨fun _ _ => rfl, Or.inr (Or.inr ⟨rfl,fun _ _ => rfl⟩)⟩
      · intro k
        simp only [S,Fin.append_right]
        exact ⟨fun _ _ => rfl,Or.inr (Or.inl fun _ => rfl)⟩
    · intro i
      have hb (j : Fin v) : BinEdge (window (readBit f j) i H) := fun _ => rfl
      have hx : indicator .sep (window thermostat i H) = 1 := by
        have : Therm (window thermostat i H) := fun _ _ => rfl
        simp [indicator,this]
      rw [Fin.sum_univ_add]
      simp only [S,Fin.append_left,Fin.append_right,hx,indicator_zero _ (hb _)]
      simpa using (show (n:ℝ) ≤ T by exact_mod_cast (show n ≤ T by unfold n; omega)).trans ha
    · intro i h hh _ a b
      rw [Fin.sum_univ_add]
      simp only [S, Fin.append_left, Fin.append_right, read_sum]
      have hw : (∑ _j : Fin n, SymbolPairFCC.mismatch thermostat i (i+h) a b) =
          ((if a=b then 0 else n : ℕ):ℝ) := by
        by_cases he : a=b <;> simp [SymbolPairFCC.mismatch,thermostat,disagreement,he]
      rw [hw,← Nat.cast_add]
      exact lag_credit ha hh a b (clipped hT p q hp i h hh a b)
  refine (obs_cost ht obs).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact_mod_cast Nat.add_le_add_right (min_le_left u (T-1)) v

theorem code_lower (d : Mode) (H : ℕ) (ht : 0 < t) (hT : 0 < T) (ha : (T:ℝ) ≤ α*t) :
    (t:ℝ)*Cost d H α ≤ rate d T t := by
  rw [mul_comm, ← le_div_iff₀ (Nat.cast_pos.mpr ht)]
  cases d with
  | full =>
    obtain ⟨p,hp⟩ := (stabilization hT t).2.2.1
    exact chain_cost H ht hT ha (.inl rfl) p hp (by simp)
  | bin =>
    have h : Bin T t (binMin T t) :=
      Nat.sInf_mem (s := {r | Bin T t r}) ⟨_,periodic hT t⟩
    obtain ⟨p,hp⟩ := h
    exact chain_cost H ht hT ha (.inr rfl) _ hp (fun _ _ _ h => congrArg p h)
  | sep =>
    have h : Sep T t (sepMin T t) :=
      Nat.sInf_mem (s := {r | Sep T t r}) ⟨_,bin_sep (periodic hT t)⟩
    obtain ⟨u,v,he,p,q,hp⟩ := h
    rw [rate,he]
    exact sep_cost H ht hT ha p q hp

/-- Lemma 4's limiting upper bound already holds for every finite LP horizon. -/
theorem lp_transfer (H : ℕ) {u : ℕ} (hu : 0 < u) (ha : 1 ≤ α*u) :
    Cost .bin H α ≤ (Limit 1 u : ℝ) / u := by
  obtain ⟨p,hp⟩ := (stabilization Nat.one_pos u).2.2.1
  exact chain_cost H hu Nat.one_pos (by simpa using ha) (.inr rfl) p hp
    (fun _ x y h => congrArg p (by simpa using h))

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy
end
