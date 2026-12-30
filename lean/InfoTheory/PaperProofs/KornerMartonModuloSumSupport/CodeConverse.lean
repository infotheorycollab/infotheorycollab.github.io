import InfoTheory.PaperProofs.KornerMartonModuloSumSupport.ChannelContraction
import InfoTheory.Known.Certificates.KornerMartonModuloSum

/-!
# A converse for arbitrary block codes, and the gap to `2 H(Z)`
-/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known Real
open InfoTheory.Problems.KornerMartonModuloSum
open InfoTheory.Known.Certificates.KornerMartonModuloSum

namespace InfoTheory.PaperProofs.KornerMartonModuloSum

attribute [local instance] boolAddGroup

variable (P : ProbDist (Bool × Bool))

/-- Slope of the channel `Y → Z` that simulates `Z` from `Y` given `X`. -/
noncomputable def slopeX : ℝ := (muY P - rhoZ P * muX P) / (rhoZ P - muX P * muY P)

/-- Upper bound on the contraction coefficient of that channel. -/
noncomputable def zetaX : ℝ := min 1 (2 * slopeX P ^ 2 / (1 - rhoZ P ^ 2))

/-- `I(X; Z)` in bits. -/
noncomputable def infoXZ : ℝ := mutualInfo (P.map (fun s => (s.1, xor s.1 s.2)))

/-- The simulating channel, `T z y`. -/
noncomputable def simT (z y : Bool) : ℝ :=
  (1 + sgn z * ((rhoZ P - slopeX P * muY P) + slopeX P * sgn y)) / 2

/-- Full support and `|μ_Y| < |ρ|`. -/
structure SimRegion : Prop where
  pos : ∀ s, 0 < P.pmf s
  lt : |muY P| < |rhoZ P|

variable {P}

lemma rho_lt_one (hp : ∀ s, 0 < P.pmf s) : |rhoZ P| < 1 := by
  have h1 := hp (false, false)
  have h2 := hp (false, true)
  have h3 := hp (true, false)
  have h4 := hp (true, true)
  simp only [pmf_fourier P] at h1 h2 h3 h4
  simp [sgn] at h1 h2 h3 h4
  rw [abs_lt]; constructor <;> linarith

lemma muX_lt_one (hp : ∀ s, 0 < P.pmf s) : |muX P| < 1 := by
  have h1 := hp (false, false)
  have h2 := hp (false, true)
  have h3 := hp (true, false)
  have h4 := hp (true, true)
  simp only [pmf_fourier P] at h1 h2 h3 h4
  simp [sgn] at h1 h2 h3 h4
  rw [abs_lt]; constructor <;> linarith

lemma muY_lt_one (hp : ∀ s, 0 < P.pmf s) : |muY P| < 1 := by
  have h1 := hp (false, false)
  have h2 := hp (false, true)
  have h3 := hp (true, false)
  have h4 := hp (true, true)
  simp only [pmf_fourier P] at h1 h2 h3 h4
  simp [sgn] at h1 h2 h3 h4
  rw [abs_lt]; constructor <;> linarith

namespace SimRegion

/-- The sign of `ρ` is shared by `ρ - μ_X μ_Y`, `ρ + μ_Y`, `ρ - μ_Y`. -/
lemma signs (h : SimRegion P) :
    (0 < rhoZ P - muX P * muY P ∧ 0 < rhoZ P + muY P ∧ 0 < rhoZ P - muY P) ∨
      (rhoZ P - muX P * muY P < 0 ∧ rhoZ P + muY P < 0 ∧ rhoZ P - muY P < 0) := by
  have hx := muX_lt_one h.pos
  have hprod : |muX P * muY P| ≤ |muY P| := by
    rw [abs_mul]; nlinarith [abs_nonneg (muX P), abs_nonneg (muY P)]
  have hl := h.lt
  obtain ⟨h1, h2⟩ := abs_le.1 hprod
  have h3 := neg_abs_le (muY P)
  have h4 := le_abs_self (muY P)
  rcases abs_cases (rhoZ P) with ⟨h5, _⟩ | ⟨h5, _⟩ <;> rw [h5] at hl
  · left; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · right; refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma den_ne (h : SimRegion P) : rhoZ P - muX P * muY P ≠ 0 := by
  rcases h.signs with h | h
  · exact h.1.ne'
  · exact h.1.ne

lemma simT_nonneg (h : SimRegion P) (z y : Bool) : 0 ≤ simT P z y := by
  have hd := h.den_ne
  have q1 : 0 ≤ (rhoZ P + muY P) / (rhoZ P - muX P * muY P) := by
    rcases h.signs with ⟨a, b, _⟩ | ⟨a, b, _⟩
    · positivity
    · exact div_nonneg_of_nonpos b.le a.le
  have q2 : 0 ≤ (rhoZ P - muY P) / (rhoZ P - muX P * muY P) := by
    rcases h.signs with ⟨a, _, b⟩ | ⟨a, _, b⟩
    · positivity
    · exact div_nonneg_of_nonpos b.le a.le
  have e : simT P z y = 2 * P.pmf (xor (xor z y) true, !y) *
      (if z = y then (rhoZ P + muY P) / (rhoZ P - muX P * muY P)
        else (rhoZ P - muY P) / (rhoZ P - muX P * muY P)) := by
    rw [pmf_fourier P]
    unfold simT slopeX
    have hi : (rhoZ P - muX P * muY P) * (rhoZ P - muX P * muY P)⁻¹ = 1 := mul_inv_cancel₀ hd
    simp only [div_eq_mul_inv _ (rhoZ P - muX P * muY P)]
    generalize (rhoZ P - muX P * muY P)⁻¹ = i at hi ⊢
    cases z <;> cases y <;> simp [sgn]
    · linear_combination (-(1 + rhoZ P) / 2) * hi
    · linear_combination (-(1 + rhoZ P) / 2) * hi
    · linear_combination (-(1 - rhoZ P) / 2) * hi
    · linear_combination (-(1 - rhoZ P) / 2) * hi
  rw [e]
  have := (h.pos (xor (xor z y) true, !y)).le
  split_ifs <;> positivity

end SimRegion

lemma simT_sum (y : Bool) : simT P false y + simT P true y = 1 := by
  unfold simT; simp [sgn]; ring

/-- `∑_y T(z|y) P(x,y) = P(X = x, Z = z)`. -/
lemma simT_apply (h : SimRegion P) (x z : Bool) :
    ∑ y, simT P z y * P.pmf (x, y) = P.pmf (x, x + z) := by
  have hd := h.den_ne
  have h' : x + z = xor x z := rfl
  rw [Fintype.sum_bool, h', pmf_fourier P, pmf_fourier P, pmf_fourier P]
  have e : slopeX P * (rhoZ P - muX P * muY P) = muY P - rhoZ P * muX P := by
    unfold slopeX; exact div_mul_cancel₀ _ hd
  unfold simT
  cases x <;> cases z <;> simp [sgn]
  · linear_combination (1 / 4) * e
  · linear_combination (-1 / 4) * e
  · linear_combination (-1 / 4) * e
  · linear_combination (1 / 4) * e

/-- `∑ (relDef + η(mass)) = I(W; T)` in nats. -/
lemma sum_relDef {α : Type*} [Fintype α] {n : ℕ} (J : ProbDist (α × (Fin n → Bool)))
    (r : Bool → ℝ) (hr : ∀ b, 0 < r b) (hJ : ∀ y, J.snd.pmf y = ∏ i, r (y i)) :
    ∑ w, (relDef r (fun y => J.pmf (w, y)) + negMulLog (∑ y, J.pmf (w, y))) =
      log 2 * mutualInfo J := by
  have hl := log_two_pos.ne'
  unfold mutualInfo relDef
  rw [shannonEntropy_eq_sum_negMulLog, shannonEntropy_eq_sum_negMulLog,
    shannonEntropy_eq_sum_negMulLog, Fintype.sum_prod_type]
  have h1 : ∑ w, ∑ y, J.pmf (w, y) * ∑ i, log (r (y i)) = -∑ y, negMulLog (J.snd.pmf y) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul]
    have : log (J.snd.pmf y) = ∑ i, log (r (y i)) := by
      rw [hJ, log_prod fun i _ => (hr _).ne']
    rw [← this]
    unfold negMulLog
    simp only [ProbDist.snd]; ring
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, Finset.sum_neg_distrib]
  have h2 : ∀ w, J.fst.pmf w = ∑ y, J.pmf (w, y) := fun w => rfl
  simp only [h2]
  field_simp; ring

variable (P) in
lemma joint_pmf {α : Type*} [Fintype α] {n : ℕ} (f : (Fin n → Bool) → α)
    (g : (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool)) (hg : ∀ x y, g x (g x y) = y)
    (w : α) (v : Fin n → Bool) :
    ((wordLaw P n).map (fun t => (f t.1, g t.1 t.2))).pmf (w, v) =
      ∑ x, (by classical exact if f x = w then (wordLaw P n).pmf (x, g x v) else 0) := by
  classical
  refine map_pmf_of_expect (q := fun a : α × (Fin n → Bool) =>
    ∑ x, if f x = a.1 then (wordLaw P n).pmf (x, g x a.2) else 0) (fun φ => ?_) (w, v)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  have h : ∀ w : α, ∑ v, ∑ x, (if f x = w then (wordLaw P n).pmf (x, g x v) * φ (w, v) else 0) =
      ∑ x, ∑ v, (if f x = w then (wordLaw P n).pmf (x, g x v) * φ (w, v) else 0) := fun w =>
    Finset.sum_comm
  simp_rw [h]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  let e : (Fin n → Bool) ≃ (Fin n → Bool) := ⟨g x, g x, hg x, hg x⟩
  refine Fintype.sum_equiv e _ _ fun y => ?_
  simp only [e, Equiv.coe_fn_mk, hg]

/-- **Strong data processing for the pair `(Y^n, Z^n)`:** `I(f(X^n); Z^n) ≤ ζ_X I(f(X^n); Y^n)`. -/
theorem info_contract (h : SimRegion P) {n : ℕ} {α : Type*} [Fintype α] (f : (Fin n → Bool) → α) :
    mutualInfo ((wordLaw P n).map (fun t => (f t.1, t.1 + t.2))) ≤
      zetaX P * mutualInfo ((wordLaw P n).map (fun t => (f t.1, t.2))) := by
  classical
  have hxx : ∀ x y : Fin n → Bool, x + (x + y) = y := fun x y => by
    rw [← add_assoc, word_add_self, zero_add]
  set JY := (wordLaw P n).map (fun t => (f t.1, t.2)) with hJY
  set JZ := (wordLaw P n).map (fun t => (f t.1, t.1 + t.2)) with hJZ
  have pY := joint_pmf P f (fun _ y => y) (fun _ _ => rfl)
  have pZ := joint_pmf P f (fun x y => x + y) hxx
  have hR : ∀ b, 0 < P.snd.pmf b := fun b => by
    simp only [ProbDist.snd]; exact Finset.sum_pos (fun x _ => h.pos _) ⟨b, Finset.mem_univ b⟩
  have hR' : ∀ b, 0 < (zLaw P).pmf b := fun b => by
    rw [zLaw_pmf bool_add_self]; exact Finset.sum_pos (fun x _ => h.pos _) ⟨b, Finset.mem_univ b⟩
  have hchan : ∀ w, (fun z => JZ.pmf (w, z)) = chan (simT P) (fun y => JY.pmf (w, y)) := by
    intro w; funext z
    unfold chan
    simp only [hJZ, hJY, pY, pZ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : f x = w
    · simp only [hx, ite_true, wordLaw_pmf, ← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun i b => simT P (z i) b * P.pmf (x i, b))]
      exact Finset.prod_congr rfl fun i _ => (simT_apply h (x i) (z i)).symm
    · simp [hx]
  have hRR : ∀ b, (zLaw P).pmf b = simT P b false * P.snd.pmf false +
      simT P b true * P.snd.pmf true := fun b => by
    rw [zLaw_pmf bool_add_self]
    simp_rw [← simT_apply h]
    rw [Finset.sum_comm, Fintype.sum_bool]
    simp only [← Finset.mul_sum, ProbDist.snd]; ring
  have hz : min 1 ((simT P true true - simT P true false) ^ 2 /
      (2 * ((zLaw P).pmf false * (zLaw P).pmf true))) ≤ zetaX P := by
    unfold zetaX
    refine min_le_min le_rfl (le_of_eq ?_)
    have e1 : simT P true true - simT P true false = slopeX P := by
      unfold simT; simp [sgn]; ring
    have e2 : 2 * ((zLaw P).pmf false * (zLaw P).pmf true) = (1 - rhoZ P ^ 2) / 2 := by
      rw [zLaw_bool_pmf, zLaw_bool_pmf]; simp [sgn]; ring
    rw [e1, e2]
    have h3 : 1 - rhoZ P ^ 2 ≠ 0 := by
      have := rho_lt_one h.pos
      rw [← sq_abs]; nlinarith [abs_nonneg (rhoZ P)]
    field_simp
  have key := fun w => relDef_contract (simT P) h.simT_nonneg simT_sum P.snd.pmf (zLaw P).pmf
    (zetaX P) (fun a b ha hb => pair_contract (simT P) h.simT_nonneg simT_sum P.snd (zLaw P) hR hR'
      hRR hz a b ha hb) (fun y => JY.pmf (w, y)) (fun y => JY.nonneg _)
  have hsndY : ∀ y, JY.snd.pmf y = ∏ i, P.snd.pmf (y i) := fun y => by
    have e : JY.snd = (wordLaw P n).snd := by
      rw [snd_eq_map, snd_eq_map, hJY, map_comp_eq]; rfl
    rw [e]
    simp only [ProbDist.snd, wordLaw_pmf]
    rw [Fintype.prod_sum]
  have hsndZ : ∀ y, JZ.snd.pmf y = ∏ i, (zLaw P).pmf (y i) := fun y => by
    have e : JZ.snd = zLaw (wordLaw P n) := by
      rw [snd_eq_map, hJZ, map_comp_eq]; rfl
    rw [e, wordLaw_zLaw]
  have hmass : ∀ w, ∑ y, JZ.pmf (w, y) = ∑ y, JY.pmf (w, y) := fun w => by
    have e1 : JZ.fst = JY.fst := by
      rw [fst_eq_map, fst_eq_map, hJZ, hJY, map_comp_eq, map_comp_eq]; rfl
    exact congrArg (fun q : ProbDist α => q.pmf w) e1
  have hs := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => key w
  rw [← Finset.mul_sum, sum_relDef JY P.snd.pmf hR hsndY] at hs
  have e3 : ∑ w, (relDef (zLaw P).pmf (chan (simT P) fun y => JY.pmf (w, y)) +
      negMulLog (∑ y, JY.pmf (w, y))) = log 2 * mutualInfo JZ := by
    rw [← sum_relDef JZ (zLaw P).pmf hR' hsndZ]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← hmass w, ← hchan w]
  rw [e3] at hs
  have := log_two_pos
  refine le_of_mul_le_mul_left ?_ log_two_pos
  linarith

end InfoTheory.PaperProofs.KornerMartonModuloSum
