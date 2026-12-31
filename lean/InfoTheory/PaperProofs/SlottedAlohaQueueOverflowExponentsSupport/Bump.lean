import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.PowerRows

/-! A one-point increase in the rival weight changes each conditional row by
one marked expectation, namely the tilt on transitions to zero rivals. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift
open Set Real Filter Topology
variable {N : ℕ} {Ω : Type*} {x y d c : ℝ}
variable (P : Stationary (State N) Ω)

def empty (q : State N) (j : Fin N) : ℝ := if size (rival q j) = 0 then 1 else 0
def z (x y : ℝ) (q : State N) (j : Fin N) (o : Ω) := term x y (P.next q o) j / term x y q j
def Down (x y d : ℝ) := ∀ q j, 0 < q j →
  ∃ o, d ≤ P.prob q o ∧ z P x y q j o = x⁻¹ ∧ empty (P.next q o) j = empty q j

def marked (x y : ℝ) (q : State N) (j : Fin N) :=
  ∑' o, P.prob q o * z P x y q j o * empty (P.next q o) j

def weight (x y c : ℝ) (q : State N) (j : Fin N) := term x y q j * (1+c*empty q j)

lemma empty_mem (q : State N) (j : Fin N) : empty q j ∈ Icc (0:ℝ) 1 := by
  unfold empty;split <;> simp

variable {a b : ℕ → ℝ}

lemma bump_rows (hx : y < x) (hy : 1 ≤ y) (hf : Faces P x y a b)
    (hd : Down P x y d) (hc : 0 ≤ c)
    (ha : ∀ q j, 0 < q j → a (active q-1) + c*marked P x y q j ≤ 1+c*empty q j) :
    ∃ C > 0, PowerRows P x y (weight x y c) d C := by
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image (Finset.range (N+1)) b
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  let C := max (1+c) (b m*(1+c))
  have hl (q : State N) (j : Fin N) : 1 ≤ 1+c*empty q j :=
    le_add_of_nonneg_right (mul_nonneg hc (empty_mem q j).1)
  have hu (q : State N) (j : Fin N) : 1+c*empty q j ≤ 1+c :=
    add_le_add_right (mul_le_of_le_one_right hc (empty_mem q j).2) _
  refine ⟨C,(by linarith : 0 < 1+c).trans_le (le_max_left _ _),?_,?_,?_,?_⟩
  · intro q j
    exact le_mul_of_one_le_right (term_pos hx hy _ _).le (hl _ _)
  · intro q j
    rw [weight,mul_comm]
    exact mul_le_mul_of_nonneg_right ((hu q j).trans (le_max_left _ _)) (term_pos hx hy _ _).le
  · intro q j hj
    obtain ⟨o,ho,hr,he⟩ := hd q j hj
    refine ⟨o,ho,?_⟩
    rw [weight,weight,he,mul_div_mul_right _ _ (zero_lt_one.trans_le (hl q j)).ne']
    exact hr
  intro q j
  let r := if 0 < q j then a (active q-1) else b (active q)
  have hs : HasSum (fun o => P.prob q o*z P x y q j o) r := hf q j
  have hp (o : Ω) : 0 ≤ P.prob q o * z P x y q j o :=
    mul_nonneg (P.pos q o) (div_pos (term_pos hx hy _ _) (term_pos hx hy _ _)).le
  have ht (o : Ω) := mul_le_of_le_one_right (hp o) (empty_mem (P.next q o) j).2
  have hs' := Summable.of_nonneg_of_le (fun o =>
    mul_nonneg (hp o) (empty_mem (P.next q o) j).1) ht hs.summable
  have hf' := (hs.add (hs'.hasSum.mul_left c)).div_const (1+c*empty q j)
  refine ⟨(r+c*marked P x y q j)/(1+c*empty q j),?_,?_⟩
  · rw [div_le_iff₀ (zero_lt_one.trans_le (hl _ _))]
    by_cases h : 0 < q j
    · simp only [r,ite_eq_left h,one_mul]
      exact ha q j h
    have hn : active q ≤ N := (Finset.card_filter_le _ _).trans (by simp)
    have hb : r ≤ b m := by
      rw [show r = b (active q) by simp [r,h]]
      exact hm _ (Finset.mem_range.mpr (by omega))
    have he : marked P x y q j ≤ r := (hs'.tsum_le_tsum ht hs.summable).trans_eq hs.tsum_eq
    rw [ite_eq_right h]
    refine le_trans ?_ (le_mul_of_one_le_right
      (show 0 ≤ C by unfold C;exact le_trans (by linarith) (le_max_left _ _)) (hl q j))
    refine le_trans ?_ (le_max_right _ _)
    nlinarith
  convert hf' using 1
  funext o
  unfold weight z
  simp only [div_eq_mul_inv,mul_inv]
  ring
  rfl

def Lower (Q : State N → ℕ) (x : ℝ) := ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
    log x - ε ≤ -((n:ℝ)⁻¹ * log (P.tail Q n))

theorem weak_faces (hx : y < x) (hy : 1 ≤ y) (hf : Faces P x y a b)
    (hd : Down P x y d) (hd' : 0 < d) (ha : ∀ m ≤ N-1, a m ≤ 1)
    (Q : State N → ℕ) (hQ : ∀ q, ∃ j, Q q ≤ q j) (hp : ∀ n, 0 < P.tail Q n) :
    Lower P Q x := by
  obtain ⟨C,hC,h⟩ := bump_rows P hx hy hf hd (le_refl 0) (by
    intro q j _
    have hn : active q ≤ N := (Finset.card_filter_le _ _).trans (by simp)
    simpa using ha (active q-1) (by omega))
  exact power_rate P hx hy hd' hC h Q hQ hp

def collisionFace (A : ArrivalLaw) (N : ℕ) (p x y : ℝ) (m : ℕ) :=
  phi1mCapture A N m (collisionMu p m) x y

/-- The marked face probabilities are nonzero only for a sole tagged
queue or one rival holding one packet. -/
def Clearing (A : ArrivalLaw) (N : ℕ) (p x y : ℝ) (m : ℕ) :=
  if m = 0 then phiStay A N p x else
    if m = 1 then A.mgf x*p*(1-p)*A.p0^(N-1)/y else 0

theorem bump_lower (A : ArrivalLaw) (hN : 3 ≤ N)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp0A : 0 < A.p0)
    (hx : y < x) (hxR : (↑x : WithTop ℝ) < A.radius) (hy : 1 ≤ y)
    (hf : Faces P x y (collisionFace A N p x y) b)
    (hd : Down P x y d) (hd' : 0 < d)
    (hclear : ∀ q j, 0 < q j → marked P x y q j ≤ Clearing A N p x y (active q-1))
    (hlast : collisionFace A N p x y (N-1) ≤ 1)
    (hPhi11 : collisionFace A N p x y 1 < 1)
    (hStay : phiStay A N p x < 1)
    (hbump : (collisionFace A N p x y 0 - 1) / (1 - phiStay A N p x) <
      y * (1 - collisionFace A N p x y 1) / (A.mgf x * p * (1 - p) * A.p0 ^ (N - 1)))
    (Q : State N → ℕ) (hQ : ∀ q, ∃ j, Q q ≤ q j) (hp : ∀ n, 0 < P.tail Q n) :
    Lower P Q x := by
  have hx' := hy.trans_lt hx
  have hyR := lt_trans (WithTop.coe_lt_coe.mpr hx) hxR
  obtain ⟨k,hk,h₀,h₁⟩ := thm10_bump1_c_feasible A N hN hp0 hp1 hp0A hx' hxR hy hPhi11 hStay hbump
  have ha (q : State N) (j : Fin N) (hj : 0 < q j) :
      collisionFace A N p x y (active q-1) + k*marked P x y q j ≤ 1+k*empty q j := by
    refine (add_le_add_right (mul_le_mul_of_nonneg_left (hclear q j hj) hk.le) _).trans ?_
    by_cases h : active q-1 = 0
    · have he : size (rival q j) = 0 := by
        by_contra! he
        have := two_active hj (Nat.pos_of_ne_zero he)
        omega
      simp only [h,Clearing,ite_true,empty,he,mul_one]
      exact h₀.le
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hk.le (empty_mem q j).1))
    by_cases hu : active q-1 = 1
    · rw [hu,show Clearing A N p x y 1 = A.mgf x*p*(1-p)*A.p0^(N-1)/y by simp [Clearing],
        show k * (A.mgf x*p*(1-p)*A.p0^(N-1)/y) =
          k/y*A.mgf x*p*(1-p)*A.p0^(N-1) by ring]
      exact h₁.le
    simp only [Clearing,ite_eq_right h,ite_eq_right hu,mul_zero,add_zero]
    have hn : active q ≤ N := (Finset.card_filter_le _ _).trans (by simp)
    exact (collision_outer_unimodality A N hN hp0 hp1 hx' hxR hy hyR _
      (by omega) (by omega)).trans (max_le hPhi11.le hlast)
  obtain ⟨C,hC,h⟩ := bump_rows P hx hy hf hd hk.le ha
  exact power_rate P hx hy hd' hC h Q hQ hp

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift
end
