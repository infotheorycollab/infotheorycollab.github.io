import InfoTheory.PaperProofs.InformationVelocityBscTandemSupport.Defs
import InfoTheory.PaperProofs.InformationVelocityBscTandemSupport.FiniteCond

/-!
# Lemma 1 (primal inequality)

For weights satisfying (dual-op), every distribution `P` on `{0,1}^B` and every `f`,
`Var(E[f(X) | Y]) ≤ Σ_j β_j ‖f_j‖_P^2`, where `Y = X ⊕ N` is the output of `BSC(p)^{⊗B}` and
`f_j` is the `j`-th martingale difference of `f` along the prefix filtration. Prefix
conditional expectations are written as `cexp P f (mask l)`.
-/

namespace InfoTheory.PaperProofs.InformationVelocityBscTandem

open Finset

/-- Keep the first `l` coordinates, set the others to `false`. -/
def mask {B : ℕ} (l : ℕ) (x : Word B) : Word B := fun i => if (i : ℕ) < l then x i else false

theorem mask_eq_iff {B : ℕ} (l : ℕ) (x x' : Word B) :
    mask l x' = mask l x ↔ PrefixEq l x x' := by
  constructor
  · intro h i hi
    have := congrFun h i
    simp only [mask, hi, if_true] at this
    exact this.symm
  · intro h
    funext i
    by_cases hi : (i : ℕ) < l
    · simp only [mask, hi, if_true]; exact (h i hi).symm
    · simp only [mask, hi, if_false]

theorem mask_mask {B : ℕ} {l l' : ℕ} (h : l ≤ l') (x : Word B) :
    mask l (mask l' x) = mask l x := by
  funext i
  by_cases hi : (i : ℕ) < l
  · simp [mask, hi, lt_of_lt_of_le hi h]
  · simp [mask, hi]

theorem mask_full {B : ℕ} (x : Word B) : mask B x = x := by
  funext i; simp [mask, i.isLt]

theorem mask_zero {B : ℕ} (x x' : Word B) : mask 0 x = mask 0 x' := by
  funext i; simp [mask]

theorem condPrefix_eq_cexp {B : ℕ} (P h : Word B → ℝ) (l : ℕ) (x : Word B) :
    condPrefix P h l x = cexp P h (mask l) x := by
  unfold condPrefix cexp fnum fden
  have e1 : ∀ x', (if PrefixEq l x x' then P x' * h x' else 0)
      = (if mask l x' = mask l x then P x' * h x' else 0) := by
    intro x'
    by_cases hx : PrefixEq l x x'
    · rw [if_pos hx, if_pos ((mask_eq_iff l x x').mpr hx)]
    · rw [if_neg hx, if_neg (fun h' => hx ((mask_eq_iff l x x').mp h'))]
  have e2 : ∀ x', (if PrefixEq l x x' then P x' else 0)
      = (if mask l x' = mask l x then P x' else 0) := by
    intro x'
    by_cases hx : PrefixEq l x x'
    · rw [if_pos hx, if_pos ((mask_eq_iff l x x').mpr hx)]
    · rw [if_neg hx, if_neg (fun h' => hx ((mask_eq_iff l x x').mp h'))]
  rw [Finset.sum_congr rfl (fun x' _ => e1 x'), Finset.sum_congr rfl (fun x' _ => e2 x')]

/-- `Σ_y Π_i f_i(y_i) = Π_i Σ_b f_i(b)`. -/
theorem sum_prod_bool {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → Bool → ℝ) :
    ∑ y : ι → Bool, ∏ i, f i (y i) = ∏ i, ∑ b, f i b := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem sum_bscProd {B : ℕ} (p : ℝ) (x : Word B) : ∑ y, bscProd p x y = 1 := by
  unfold bscProd
  rw [sum_prod_bool (fun i b => if b = x i then 1 - p else p)]
  refine Finset.prod_eq_one fun i _ => ?_
  cases x i <;> simp [Fintype.sum_bool]

theorem bscProd_pos {B : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x y : Word B) :
    0 < bscProd p x y :=
  Finset.prod_pos fun i _ => by split_ifs <;> linarith

theorem outDist_pos {B : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {P : Word B → ℝ}
    (hP : IsDist P) (y : Word B) : 0 < outDist p P y := by
  obtain ⟨hP0, hP1⟩ := hP
  obtain ⟨x, hx⟩ : ∃ x, 0 < P x := by
    by_contra hcon
    push_neg at hcon
    have : ∑ x, P x ≤ 0 := Finset.sum_nonpos fun x _ => hcon x
    linarith
  unfold outDist
  exact Finset.sum_pos' (fun x' _ => mul_nonneg (hP0 x') (bscProd_pos hp0 hp1 x' y).le)
    ⟨x, Finset.mem_univ _, mul_pos hx (bscProd_pos hp0 hp1 x y)⟩

/-- `E[f(X) | Y = y]`. -/
noncomputable def gpost (p : ℝ) {B : ℕ} (P f : Word B → ℝ) (y : Word B) : ℝ :=
  (∑ x, P x * bscProd p x y * f x) / outDist p P y

section meas

variable {Ω : Type*} [Fintype Ω] {κ : Type*} [DecidableEq κ]

theorem sum_meas_cexp {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (U : Ω → ℝ) (K : Ω → κ) (V : Ω → ℝ)
    (ψ : κ → ℝ) (hV : ∀ ω, V ω = ψ (K ω)) :
    ∑ ω, w ω * V ω * cexp w U K ω = ∑ ω, w ω * V ω * U ω := by
  simp only [hV]; exact sum_mul_cexp hw U K ψ

end meas

theorem sum_meas_mask {B : ℕ} {P : Word B → ℝ} (hP : ∀ x, 0 ≤ P x) (U : Word B → ℝ) {l l' : ℕ}
    (hl : l ≤ l') (V : Word B → ℝ) (hV : ∀ x, V x = V (mask l x)) :
    ∑ x, P x * V x * cexp P U (mask l') x = ∑ x, P x * V x * U x :=
  sum_meas_cexp hP U (mask l') V (fun u => V (mask l u))
    (fun x => by rw [mask_mask hl]; exact hV x)

theorem cexp_mask_meas {B : ℕ} (P U : Word B → ℝ) (l : ℕ) (x : Word B) :
    cexp P U (mask l) x = cexp P U (mask l) (mask l x) :=
  cexp_eq_of_key (mask_mask le_rfl x).symm

theorem cexp_mask_zero {B : ℕ} (P U : Word B → ℝ) (x : Word B) :
    cexp P U (mask 0) x = (∑ x, P x * U x) / ∑ x, P x := by
  unfold cexp fnum fden
  simp only [mask_zero _ x, if_true]

/-- The martingale difference `E[U | X_1^{l+1}] - E[U | X_1^l]`. -/
noncomputable def mdiff {B : ℕ} (P U : Word B → ℝ) (l : ℕ) (x : Word B) : ℝ :=
  cexp P U (mask (l + 1)) x - cexp P U (mask l) x

/-- Orthogonality of martingale differences: `⟨U_{l+1} - U_l, V_{l+1} - V_l⟩ = D(l+1) - D(l)`. -/
theorem inner_md {B : ℕ} {P : Word B → ℝ} (hP : ∀ x, 0 ≤ P x) (U V : Word B → ℝ) (l : ℕ) :
    ∑ x, P x * mdiff P U l x * mdiff P V l x =
      (∑ x, P x * cexp P U (mask (l + 1)) x * cexp P V (mask (l + 1)) x) -
        ∑ x, P x * cexp P U (mask l) x * cexp P V (mask l) x := by
  unfold mdiff
  have a1 : ∑ x, P x * cexp P V (mask l) x * cexp P U (mask (l + 1)) x
      = ∑ x, P x * cexp P V (mask l) x * cexp P U (mask l) x := by
    rw [sum_meas_mask hP U (Nat.le_succ l) _ (cexp_mask_meas P V l),
      sum_meas_mask hP U le_rfl _ (cexp_mask_meas P V l)]
  have a2 : ∑ x, P x * cexp P U (mask l) x * cexp P V (mask (l + 1)) x
      = ∑ x, P x * cexp P U (mask l) x * cexp P V (mask l) x := by
    rw [sum_meas_mask hP V (Nat.le_succ l) _ (cexp_mask_meas P U l),
      sum_meas_mask hP V le_rfl _ (cexp_mask_meas P U l)]
  have e : ∑ x, P x * (cexp P U (mask (l + 1)) x - cexp P U (mask l) x) *
        (cexp P V (mask (l + 1)) x - cexp P V (mask l) x) =
      (∑ x, P x * cexp P U (mask (l + 1)) x * cexp P V (mask (l + 1)) x)
        - (∑ x, P x * cexp P V (mask l) x * cexp P U (mask (l + 1)) x)
        - (∑ x, P x * cexp P U (mask l) x * cexp P V (mask (l + 1)) x)
        + ∑ x, P x * cexp P U (mask l) x * cexp P V (mask l) x := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e, a1, a2]
  have : ∑ x, P x * cexp P V (mask l) x * cexp P U (mask l) x
      = ∑ x, P x * cexp P U (mask l) x * cexp P V (mask l) x :=
    Finset.sum_congr rfl fun x _ => by ring
  rw [this]; ring

theorem two_mul_le {β a b : ℝ} (hβ : 0 < β) : 2 * a * b ≤ β * a ^ 2 + 1 / β * b ^ 2 := by
  have hb : β * (1 / β) = 1 := mul_one_div_cancel hβ.ne'
  have h0 : 0 ≤ 1 / β * (β * a - b) ^ 2 := mul_nonneg (one_div_pos.mpr hβ).le (sq_nonneg _)
  have e : β * a ^ 2 + 1 / β * b ^ 2 - 2 * a * b - 1 / β * (β * a - b) ^ 2
      = (β * a ^ 2 - 2 * a * b) * (1 - β * (1 / β)) := by ring
  rw [hb, sub_self, mul_zero] at e
  linarith

theorem two_mul_le' {β c a b : ℝ} (hβ : 0 < β) (hc : 0 ≤ c) :
    2 * (c * a * b) ≤ β * (c * a ^ 2) + 1 / β * (c * b ^ 2) := by
  have := mul_le_mul_of_nonneg_left (two_mul_le (a := a) (b := b) hβ) hc
  have e1 : c * (2 * a * b) = 2 * (c * a * b) := by ring
  have e2 : c * (β * a ^ 2 + 1 / β * b ^ 2) = β * (c * a ^ 2) + 1 / β * (c * b ^ 2) := by ring
  rw [e1, e2] at this
  exact this

theorem mdNormSq_eq {B : ℕ} (P h : Word B → ℝ) (j : ℕ) :
    mdNormSq P h j = ∑ x, P x * mdiff P h j x ^ 2 := by
  unfold mdNormSq expect mdiff
  simp_rw [condPrefix_eq_cexp]

/-- **Lemma 1** (primal inequality), normalized form. -/
theorem primal {B : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {β : Fin B → ℝ}
    (hβ : ∀ j, 0 < β j) (hD : DualOp p β) {P : Word B → ℝ} (hP : IsDist P)
    (f : Word B → ℝ) :
    (∑ y, outDist p P y * gpost p P f y ^ 2) - (∑ x, P x * f x) ^ 2 ≤
      ∑ j : Fin B, β j * ((∑ x, P x * cexp P f (mask ((j : ℕ) + 1)) x ^ 2) -
        ∑ x, P x * cexp P f (mask (j : ℕ)) x ^ 2) := by
  obtain ⟨hP0, hP1⟩ := hP
  have hout : ∀ y, 0 < outDist p P y := outDist_pos hp0 hp1 ⟨hP0, hP1⟩
  have hgy : ∀ y, outDist p P y * gpost p P f y = ∑ x, P x * bscProd p x y * f x :=
    fun y => mul_div_cancel₀ _ (hout y).ne'
  have hsum_g : ∑ y, outDist p P y * gpost p P f y = ∑ x, P x * f x := by
    simp_rw [hgy]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : ∑ y, P x * bscProd p x y * f x = P x * f x * ∑ y, bscProd p x y := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [this, sum_bscProd, mul_one]
  have hfh : ∑ x, P x * f x * chan p (gpost p P f) x
      = ∑ y, outDist p P y * gpost p P f y ^ 2 := by
    unfold chan
    have e1 : ∑ x, P x * f x * ∑ y, bscProd p x y * gpost p P f y
        = ∑ y, (∑ x, P x * bscProd p x y * f x) * gpost p P f y := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
    rw [e1]
    exact Finset.sum_congr rfl fun y _ => by rw [← hgy y]; ring
  have hPh : ∑ x, P x * chan p (gpost p P f) x = ∑ x, P x * f x := by
    rw [← hsum_g]
    unfold chan outDist
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  have hvar : variance (outDist p P) (gpost p P f)
      = (∑ y, outDist p P y * gpost p P f y ^ 2) - (∑ x, P x * f x) ^ 2 := by
    unfold variance expect; rw [hsum_g]
  have hdual := hD P ⟨hP0, hP1⟩ (gpost p P f)
  rw [hvar] at hdual
  simp only [mdNormSq_eq] at hdual
  obtain ⟨h, hdef⟩ : ∃ h, h = chan p (gpost p P f) := ⟨_, rfl⟩
  rw [← hdef] at hfh hPh hdual
  -- telescoping
  have htel : ∑ j : Fin B, ∑ x, P x * mdiff P f j x * mdiff P h j x
      = (∑ x, P x * cexp P f (mask B) x * cexp P h (mask B) x)
        - ∑ x, P x * cexp P f (mask 0) x * cexp P h (mask 0) x := by
    rw [Fin.sum_univ_eq_sum_range (fun j => ∑ x, P x * mdiff P f j x * mdiff P h j x) B]
    simp_rw [inner_md hP0 f h]
    exact Finset.sum_range_sub
      (fun l => ∑ x, P x * cexp P f (mask l) x * cexp P h (mask l) x) B
  have hDB : ∑ x, P x * cexp P f (mask B) x * cexp P h (mask B) x = ∑ x, P x * f x * h x := by
    rw [sum_meas_mask hP0 h le_rfl _ (cexp_mask_meas P f B)]
    have : ∑ x, P x * cexp P f (mask B) x * h x = ∑ x, P x * h x * cexp P f (mask B) x :=
      Finset.sum_congr rfl fun x _ => by ring
    rw [this, sum_meas_mask hP0 f le_rfl h (fun x => by rw [mask_full])]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hc : ∀ U : Word B → ℝ, ∀ x, cexp P U (mask 0) x = ∑ x, P x * U x := fun U x => by
    rw [cexp_mask_zero, hP1, div_one]
  have hD0 : ∑ x, P x * cexp P f (mask 0) x * cexp P h (mask 0) x
      = (∑ x, P x * f x) * ∑ x, P x * h x := by
    simp only [hc]
    rw [← Finset.sum_mul, ← Finset.sum_mul, hP1, one_mul]
  have h1 : ∑ j : Fin B, ∑ x, P x * mdiff P f j x * mdiff P h j x
      = (∑ y, outDist p P y * gpost p P f y ^ 2) - (∑ x, P x * f x) ^ 2 := by
    rw [htel, hDB, hD0, hfh, hPh]; ring
  have hE : ∀ j : Fin B, (∑ x, P x * cexp P f (mask ((j : ℕ) + 1)) x ^ 2) -
      ∑ x, P x * cexp P f (mask (j : ℕ)) x ^ 2 = ∑ x, P x * mdiff P f j x ^ 2 := fun j =>
    refine_identity hP0 f (mask (j : ℕ)) (mask ((j : ℕ) + 1)) (mask (j : ℕ))
      (fun x => (mask_mask (Nat.le_succ _) x).symm)
  simp only [hE]
  have h3 : ∑ j : Fin B, 2 * ∑ x, P x * mdiff P f j x * mdiff P h j x ≤
      ∑ j : Fin B, (β j * ∑ x, P x * mdiff P f j x ^ 2 +
        1 / β j * ∑ x, P x * mdiff P h j x ^ 2) := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => two_mul_le' (hβ j) (hP0 x)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1] at h3
  linarith

end InfoTheory.PaperProofs.InformationVelocityBscTandem
