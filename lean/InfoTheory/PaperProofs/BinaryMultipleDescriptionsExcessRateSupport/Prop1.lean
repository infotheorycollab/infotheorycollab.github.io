import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Theorem1
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Lemma1cd

/-!
# Proposition 1(b),(c): the ZB code and its lifting

The ZB slice with parameter `u` has masses `(1/2 + u, D_u, D_u, 1/2 - u - 2D_u)` on
`(00, 01, 10, 11)`, `D_u = s/2 - 2qu`, and `Y₀ = Y₁ ∨ Y₂`.  The ZB code mixes it with its bitwise
complement through a fair bit `W`; the lifted code adds `X = Y₀ ⊕ N`, `N ~ Bern(d)` independent.
At `d = 0` this is the code of Proposition 1(b) itself (`N = 0`).

Sample space: `((w, y₁, y₂), n)`.

* `zb_point`: with the cited Zhang–Berger inner bound, for `d ∈ [0, 1/2)` and `u ∈ [0, 1/16]`,
  `MDRegion` contains `(S/2, S/2, d, D_*(d) - A_d·2qu, D_*(d) - A_d·2qu)` with
  `S = 1 - h(d) + σ_ZB(u)`, `σ_ZB(u) = I(Y₀; W) + I(Y₁; Y₂ | W) = (1 - h(1/2 - u)) + I(slice)`.
* `sigmaZB_le`: `ln 2 · σ_ZB(u) ≤ 4u²(1 + 10u)` for `u ∈ [0, 1/16]`.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real Finset

/-- `D_u = s/2 - 2qu`. -/
noncomputable def Du (u : ℝ) : ℝ := sC / 2 - 2 * qC * u

/-- The ZB slice: `(1/2 + u, D_u, D_u, 1/2 - u - 2D_u)` on `(00, 01, 10, 11)`. -/
noncomputable def slice (u : ℝ) (y : Bool × Bool) : ℝ :=
  if y.1 then (if y.2 then 1 / 2 - u - 2 * Du u else Du u) else (if y.2 then Du u else 1 / 2 + u)

/-- Complement both side bits when `w = true`. -/
def flipv (w : Bool) (y : Bool × Bool) : Bool × Bool := if w then (!y.1, !y.2) else y

/-- The ZB code: fair `W`, slice or complemented slice. -/
noncomputable def aLaw (u : ℝ) (t : Bool × Bool × Bool) : ℝ := 1 / 2 * slice u (flipv t.1 (t.2.1, t.2.2))

/-- The lifted law on `((w, y₁, y₂), n)`. -/
noncomputable def pLaw (u d : ℝ) (ω : (Bool × Bool × Bool) × Bool) : ℝ := aLaw u ω.1 * bern d ω.2

/-- `Y₀ = Y₁ ∨ Y₂` in the slice, `Y₁ ∧ Y₂` in the complemented slice. -/
def y0f (w y1 y2 : Bool) : Bool := if w then (y1 && y2) else (y1 || y2)

section Vars
variable (ω : (Bool × Bool × Bool) × Bool)
def Wv : Bool := ω.1.1
def Y1v : Bool := ω.1.2.1
def Y2v : Bool := ω.1.2.2
def Y0v : Bool := y0f ω.1.1 ω.1.2.1 ω.1.2.2
def Xv : Bool := xor (Y0v ω) ω.2
end Vars

/-- `σ_ZB(u) = (1 - h(1/2 - u)) + I(slice)` in bits. -/
noncomputable def sigmaZB (u : ℝ) : ℝ :=
  (1 - InfoTheory.binaryEntropy (1 / 2 - u)) + MI (slice u) / Real.log 2

/-- The side distortion of the lifted ZB code. -/
noncomputable def DZB (d u : ℝ) : ℝ := Dstar d - Ad d * (2 * qC * u)

lemma qC_bounds : 0.29289 < qC ∧ qC < 0.292895 := by
  have := kC_bounds; unfold qC; constructor <;> linarith [this.1, this.2]

lemma slice_pos (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 16) (y : Bool × Bool) : 0 < slice u y := by
  have hs := sC_bounds; have hq := qC_bounds
  have h1 : 0 < Du u := by unfold Du; nlinarith
  have h2 : 0 < 1 / 2 - u - 2 * Du u := by unfold Du; nlinarith
  rcases y with ⟨a, b⟩
  cases a <;> cases b <;> simp [slice] <;> linarith

lemma slice_isLaw (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 16) : IsLaw (slice u) :=
  ⟨fun y => (slice_pos u hu0 hu1 y).le, by rw [sum_bb]; simp [slice]; ring⟩

lemma pLaw_isLaw (u d : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 16) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    IsLaw (pLaw u d) := by
  have hs := slice_pos u hu0 hu1
  refine ⟨fun ω => mul_nonneg (by unfold aLaw; have := hs (flipv ω.1.1 (ω.1.2.1, ω.1.2.2)); positivity)
    ((bern_isLaw hd0 hd1).1 _), ?_⟩
  simp [pLaw, aLaw, slice, flipv, bern, Fintype.sum_prod_type, Fintype.sum_bool]; ring

section Facts
variable (u d : ℝ)

lemma push_fst_pLaw : push (fun ω : (Bool × Bool × Bool) × Bool => ω.1) (pLaw u d) = aLaw u := by
  funext t
  unfold push pLaw
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t]
  · simp [bern]; ring
  · intro t' _ ht; simp [ht]
  · simp

lemma push_X : ∀ b, push Xv (pLaw u d) b = 1 / 2 := by
  intro b
  cases b <;> simp [push, pLaw, aLaw, slice, flipv, bern, Xv, Y0v, y0f, Fintype.sum_prod_type,
    Fintype.sum_bool] <;> ring

lemma push_W : ∀ b, push Wv (pLaw u d) b = 1 / 2 := by
  intro b
  cases b <;> simp [push, pLaw, aLaw, slice, flipv, bern, Wv, Fintype.sum_prod_type,
    Fintype.sum_bool] <;> ring

lemma dist0_ZB : ∑ ω, pLaw u d ω * ind (Xv ω) (Y0v ω) = d := by
  simp [pLaw, aLaw, slice, flipv, bern, Xv, Y0v, y0f, ind, Fintype.sum_prod_type,
    Fintype.sum_bool]; ring

lemma dist1_ZB : ∑ ω, pLaw u d ω * ind (Xv ω) (Y1v ω) = DZB d u := by
  simp [pLaw, aLaw, slice, flipv, bern, Xv, Y0v, Y1v, y0f, ind, Fintype.sum_prod_type,
    Fintype.sum_bool, DZB, Dstar, Ad, Du]; ring

lemma dist2_ZB : ∑ ω, pLaw u d ω * ind (Xv ω) (Y2v ω) = DZB d u := by
  simp [pLaw, aLaw, slice, flipv, bern, Xv, Y0v, Y2v, y0f, ind, Fintype.sum_prod_type,
    Fintype.sum_bool, DZB, Dstar, Ad, Du]; ring

lemma push_XW : push (fun ω => (Xv ω, Wv ω)) (pLaw u d)
    = fun x => 1 / 2 * (if x.2 then bern (1 / 2 + u * Ad d) x.1 else bern (1 / 2 - u * Ad d) x.1) := by
  funext x
  rcases x with ⟨b, w⟩
  cases b <;> cases w <;> simp [push, pLaw, aLaw, slice, flipv, bern, Xv, Wv, Y0v, y0f, Ad,
    Fintype.sum_prod_type, Fintype.sum_bool] <;> ring

lemma push_Y1W : push (fun ω => (Y1v ω, Wv ω)) (pLaw u d)
    = fun x => 1 / 2 * (if x.2 then mA (slice u) (!x.1) else mA (slice u) x.1) := by
  funext x
  rcases x with ⟨b, w⟩
  cases b <;> cases w <;> simp [push, pLaw, aLaw, slice, flipv, bern, Y1v, Wv, mA,
    Fintype.sum_prod_type, Fintype.sum_bool] <;> ring

lemma push_Y2W : push (fun ω => (Y2v ω, Wv ω)) (pLaw u d)
    = fun x => 1 / 2 * (if x.2 then mB (slice u) (!x.1) else mB (slice u) x.1) := by
  funext x
  rcases x with ⟨b, w⟩
  cases b <;> cases w <;> simp [push, pLaw, aLaw, slice, flipv, bern, Y2v, Wv, mB,
    Fintype.sum_prod_type, Fintype.sum_bool] <;> ring

lemma push_Y12W : push (fun ω => ((Y1v ω, Y2v ω), Wv ω)) (pLaw u d)
    = fun x => 1 / 2 * (if x.2 then slice u (!x.1.1, !x.1.2) else slice u x.1) := by
  funext x
  rcases x with ⟨⟨a, b⟩, w⟩
  cases a <;> cases b <;> cases w <;> simp [push, pLaw, aLaw, slice, flipv, bern, Y1v, Y2v, Wv,
    Fintype.sum_prod_type, Fintype.sum_bool] <;> ring

end Facts

section Entropy
variable {S : Type} [Fintype S]

lemma negMulLog_half_mul (x : ℝ) :
    Real.negMulLog (1 / 2 * x) = Real.negMulLog x / 2 + x * Real.log 2 / 2 := by
  rw [Real.negMulLog_mul]
  have : Real.negMulLog (1 / 2) = Real.log 2 / 2 := by
    simp [Real.negMulLog, one_div, Real.log_inv]; ring
  rw [this]; ring

lemma Hn_mix (r0 r1 : S → ℝ) (h0 : IsLaw r0) (h1 : IsLaw r1) :
    Hn (fun x : S × Bool => 1 / 2 * (if x.2 then r1 x.1 else r0 x.1))
      = Real.log 2 + (Hn r0 + Hn r1) / 2 := by
  unfold Hn
  rw [Fintype.sum_prod_type]
  have e : ∀ s : S, (∑ b : Bool, Real.negMulLog (1 / 2 * (if b then r1 s else r0 s)))
      = (Real.negMulLog (r0 s) + Real.negMulLog (r1 s)) / 2 + (r0 s + r1 s) * Real.log 2 / 2 := by
    intro s
    rw [Fintype.sum_bool]
    simp only [if_true, Bool.false_eq_true, if_false, negMulLog_half_mul]
    ring
  simp only [e]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_add_distrib, h0.2, h1.2]
  ring

lemma Hn_equiv (r : S → ℝ) (e : S ≃ S) : Hn (fun s => r (e s)) = Hn r := by
  unfold Hn
  exact Equiv.sum_comp e (fun s => Real.negMulLog (r s))

lemma isLaw_equiv (r : S → ℝ) (hr : IsLaw r) (e : S ≃ S) : IsLaw (fun s => r (e s)) :=
  ⟨fun s => hr.1 _, by rw [Equiv.sum_comp e r, hr.2]⟩

lemma Hn_unif2 : Hn (fun _ : Bool => (1 / 2 : ℝ)) = Real.log 2 := by
  unfold Hn
  rw [Fintype.sum_bool]
  have := negMulLog_half_mul 1
  rw [mul_one, Real.negMulLog_one] at this
  rw [this]; ring

lemma Hn_prod {T : Type} [Fintype T] (a : S → ℝ) (b : T → ℝ) (ha : IsLaw a) (hb : IsLaw b) :
    Hn (fun x : S × T => a x.1 * b x.2) = Hn a + Hn b := by
  unfold Hn
  rw [Fintype.sum_prod_type]
  simp only [Real.negMulLog_mul]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hb.2, ha.2]
  ring

end Entropy

/-- `Bool.not` as an equivalence. -/
def notEquiv : Bool ≃ Bool := ⟨fun b => !b, fun b => !b, fun b => by simp, fun b => by simp⟩

/-- Complementing both bits. -/
def notEquiv2 : Bool × Bool ≃ Bool × Bool :=
  ⟨fun y => (!y.1, !y.2), fun y => (!y.1, !y.2), fun y => by simp, fun y => by simp⟩

/-- Swapping the side bits. -/
def swapE : (Bool × Bool × Bool) × Bool ≃ (Bool × Bool × Bool) × Bool :=
  ⟨fun ω => ((ω.1.1, ω.1.2.2, ω.1.2.1), ω.2), fun ω => ((ω.1.1, ω.1.2.2, ω.1.2.1), ω.2),
    fun _ => rfl, fun _ => rfl⟩

section Info
variable (u d : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 16) (hd0 : 0 ≤ d) (hd1 : d < 1 / 2)
include hu0 hu1 hd0 hd1

lemma Hf_X : Hf (pLaw u d) Xv = Real.log 2 := by
  unfold Hf
  rw [show push Xv (pLaw u d) = fun _ => 1 / 2 from funext (push_X u d)]
  exact Hn_unif2

lemma Hf_W : Hf (pLaw u d) Wv = Real.log 2 := by
  unfold Hf
  rw [show push Wv (pLaw u d) = fun _ => 1 / 2 from funext (push_W u d)]
  exact Hn_unif2

lemma MIf_XW : MIf (pLaw u d) Xv Wv
    = Real.log 2 * (1 - InfoTheory.binaryEntropy (1 / 2 - u * Ad d)) := by
  have hA0 : 0 ≤ Ad d := by unfold Ad; linarith
  have hA1 : Ad d ≤ 1 := by unfold Ad; linarith
  have hb0 : 0 ≤ 1 / 2 - u * Ad d := by nlinarith
  have hb1 : 1 / 2 - u * Ad d ≤ 1 := by nlinarith
  have hr1 : bern (1 / 2 + u * Ad d) = fun b => bern (1 / 2 - u * Ad d) (notEquiv b) := by
    funext b; cases b <;> simp [bern, notEquiv] <;> ring
  have hmix := Hn_mix (bern (1 / 2 - u * Ad d)) (bern (1 / 2 + u * Ad d)) (bern_isLaw hb0 hb1)
    (by rw [hr1]; exact isLaw_equiv _ (bern_isLaw hb0 hb1) notEquiv)
  rw [hr1, Hn_equiv] at hmix
  rw [← hr1] at hmix
  unfold MIf
  rw [Hf_X u d hu0 hu1 hd0 hd1, Hf_W u d hu0 hu1 hd0 hd1]
  unfold Hf
  rw [push_XW]
  rw [hmix, Hn_bern hb0 hb1]
  ring

lemma CMIf_Y12 : CMIf (pLaw u d) Y1v Y2v Wv = MI (slice u) := by
  have hs := slice_isLaw u hu0 hu1
  have hA := mA_isLaw _ hs
  have hB := mB_isLaw _ hs
  have h1 : Hf (pLaw u d) (fun ω => (Y1v ω, Wv ω)) = Real.log 2 + Hn (mA (slice u)) := by
    unfold Hf; rw [push_Y1W]
    have := Hn_mix (mA (slice u)) (fun b => mA (slice u) (notEquiv b)) hA (isLaw_equiv _ hA notEquiv)
    rw [Hn_equiv] at this
    simp only [notEquiv, Equiv.coe_fn_mk] at this
    rw [this]; ring
  have h2 : Hf (pLaw u d) (fun ω => (Y2v ω, Wv ω)) = Real.log 2 + Hn (mB (slice u)) := by
    unfold Hf; rw [push_Y2W]
    have := Hn_mix (mB (slice u)) (fun b => mB (slice u) (notEquiv b)) hB (isLaw_equiv _ hB notEquiv)
    rw [Hn_equiv] at this
    simp only [notEquiv, Equiv.coe_fn_mk] at this
    rw [this]; ring
  have h3 : Hf (pLaw u d) (fun ω => (Y1v ω, Y2v ω, Wv ω)) = Real.log 2 + Hn (slice u) := by
    rw [Hf_relabel (pLaw u d) (fun ω => ((Y1v ω, Y2v ω), Wv ω)) (fun ω => (Y1v ω, Y2v ω, Wv ω))
      (fun t => (t.1.1, t.1.2, t.2))
      (Function.LeftInverse.injective (g := fun t => ((t.1, t.2.1), t.2.2)) fun _ => rfl)
      fun _ => rfl]
    unfold Hf; rw [push_Y12W]
    have := Hn_mix (slice u) (fun y => slice u (notEquiv2 y)) hs (isLaw_equiv _ hs notEquiv2)
    rw [Hn_equiv] at this
    simp only [notEquiv2, Equiv.coe_fn_mk] at this
    rw [this]; ring
  unfold CMIf
  rw [h1, h2, h3, Hf_W u d hu0 hu1 hd0 hd1]
  unfold MI; ring

/-- The ZB sum-rate expression of the lifted code: `1 - h(d) + I(X; W) + I(Y₁; Y₂ | W)` (nats). -/
lemma sum_ZB : 2 * MIf (pLaw u d) Xv Wv + CMIf (pLaw u d) Xv (fun ω => (Y0v ω, Y1v ω, Y2v ω)) Wv
      + CMIf (pLaw u d) Y1v Y2v Wv
    = Real.log 2 * (1 - InfoTheory.binaryEntropy d) + MIf (pLaw u d) Xv Wv
      + CMIf (pLaw u d) Y1v Y2v Wv := by
  have hp := pLaw_isLaw u d hu0 hu1 hd0 (by linarith)
  have ha : IsLaw (aLaw u) := by
    rw [← push_fst_pLaw u d]; exact push_isLaw _ _ hp
  have hb := bern_isLaw hd0 (by linarith : d ≤ 1)
  have r1 : Hf (pLaw u d) (fun ω => ((Y0v ω, Y1v ω, Y2v ω), Wv ω)) = Hn (aLaw u) := by
    rw [Hf_relabel (pLaw u d) (fun ω => ω.1) (fun ω => ((Y0v ω, Y1v ω, Y2v ω), Wv ω)) (fun t => ((y0f t.1 t.2.1 t.2.2, t.2.1, t.2.2), t.1))
      (Function.LeftInverse.injective (g := fun s => (s.2, s.1.2.1, s.1.2.2)) fun _ => rfl)
      fun _ => rfl]
    unfold Hf; rw [push_fst_pLaw]
  have r2 : Hf (pLaw u d) (fun ω => (Xv ω, (Y0v ω, Y1v ω, Y2v ω), Wv ω))
      = Hn (aLaw u) + Hn (bern d) := by
    rw [Hf_relabel (pLaw u d) (fun ω => ω) (fun ω => (Xv ω, (Y0v ω, Y1v ω, Y2v ω), Wv ω)) (fun ω => (Xv ω, (Y0v ω, Y1v ω, Y2v ω), Wv ω))
      (Function.LeftInverse.injective
        (g := fun s => ((s.2.2, s.2.1.2.1, s.2.1.2.2), xor s.1 s.2.1.1)) fun ω => by
          rcases ω with ⟨⟨w, y1, y2⟩, n⟩
          cases w <;> cases y1 <;> cases y2 <;> cases n <;> rfl)
      fun _ => rfl]
    unfold Hf
    have : push (fun ω => ω) (pLaw u d) = pLaw u d := by
      funext t; unfold push; simp
    rw [this]
    exact Hn_prod (aLaw u) (bern d) ha hb
  have hX := Hf_X u d hu0 hu1 hd0 hd1
  have hW := Hf_W u d hu0 hu1 hd0 hd1
  have hbd := Hn_bern hd0 (by linarith : d ≤ 1)
  unfold CMIf
  rw [r1, r2]
  unfold MIf
  rw [hX, hW]
  unfold MIf at *
  rw [hbd]
  ring

lemma symm_rates : MIf (pLaw u d) Xv (fun ω => (Wv ω, Y2v ω))
    = MIf (pLaw u d) Xv (fun ω => (Wv ω, Y1v ω)) := by
  have hσ : ∀ ω, pLaw u d (swapE ω) = pLaw u d ω := by
    rintro ⟨⟨w, y1, y2⟩, n⟩
    cases w <;> cases y1 <;> cases y2 <;> simp [swapE, pLaw, aLaw, slice, flipv]
  have hXs : ∀ ω, Xv (swapE ω) = Xv ω := by
    rintro ⟨⟨w, y1, y2⟩, n⟩
    cases w <;> cases y1 <;> cases y2 <;> rfl
  unfold MIf
  have e1 : Hf (pLaw u d) (fun ω => (Wv ω, Y2v ω)) = Hf (pLaw u d) (fun ω => (Wv ω, Y1v ω)) :=
    Hf_symm (pLaw u d) swapE hσ (fun ω => (Wv ω, Y1v ω))
  have e2 : Hf (pLaw u d) (fun ω => (Xv ω, (Wv ω, Y2v ω)))
      = Hf (pLaw u d) (fun ω => (Xv ω, (Wv ω, Y1v ω))) := by
    rw [Hf_congr (pLaw u d) (fun ω => (Xv ω, (Wv ω, Y2v ω)))
      (fun ω => (fun ω' => (Xv ω', (Wv ω', Y1v ω'))) (swapE ω)) fun ω => by
        show (Xv ω, (Wv ω, Y2v ω)) = (Xv (swapE ω), (Wv (swapE ω), Y1v (swapE ω)))
        rw [hXs]; rfl]
    exact Hf_symm (pLaw u d) swapE hσ (fun ω => (Xv ω, (Wv ω, Y1v ω)))
  rw [e1, e2]

end Info

/-- Rate slack can be absorbed in the closure. -/
theorem slack_mem_region (R1 R2 D0 D1 D2 : ℝ) (h : AchievableSlack R1 R2 D0 D1 D2) :
    (R1, R2, D0, D1, D2) ∈ MDRegion := by
  have hach : ∀ e > 0, Achievable (R1 + e) R2 D0 D1 D2 ∨ True := fun _ _ => Or.inr trivial
  clear hach
  have hA : ∀ e > 0, Achievable (R1 + e) (R2 + e) D0 D1 D2 := by
    intro e he ε hε
    obtain ⟨N0, hN⟩ := h (min ε e) (lt_min hε he)
    refine ⟨N0, fun n hn => ?_⟩
    obtain ⟨K1, K2, C, h1, h2, h3, h4, h5⟩ := hN n hn
    have hm1 := min_le_left ε e
    have hm2 := min_le_right ε e
    refine ⟨K1, K2, C, h1.trans ?_, h2.trans ?_, by linarith, by linarith, by linarith⟩
    · exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n))
    · exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n))
  rw [MDRegion, Metric.mem_closure_iff]
  intro e he
  refine ⟨(R1 + e / 2, R2 + e / 2, D0, D1, D2), hA (e / 2) (by positivity), ?_⟩
  simp only [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero]
  have : |R1 - (R1 + e / 2)| = e / 2 := by rw [show R1 - (R1 + e / 2) = -(e / 2) by ring, abs_neg,
    abs_of_pos (by positivity)]
  have h2 : |R2 - (R2 + e / 2)| = e / 2 := by rw [show R2 - (R2 + e / 2) = -(e / 2) by ring, abs_neg,
    abs_of_pos (by positivity)]
  rw [this, h2]
  simp only [max_eq_left (le_refl (0 : ℝ)), max_eq_left (by positivity : (0 : ℝ) ≤ e / 2)]
  apply max_lt <;> try apply max_lt
  all_goals linarith

/-- **Proposition 1(b),(c): the lifted ZB code** (given the cited Zhang–Berger inner bound).
For `d ∈ [0,1/2)` and `u ∈ [0,1/16]`, the region contains
`((1 - h(d) + σ_ZB(u))/2, (1 - h(d) + σ_ZB(u))/2, d, D_*(d) - A_d 2qu, D_*(d) - A_d 2qu)`. -/
theorem zb_point (hZB : ZBInnerBound) (d u : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1 / 2) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1 / 16) :
    ((1 - InfoTheory.binaryEntropy d + sigmaZB u) / 2, (1 - InfoTheory.binaryEntropy d + sigmaZB u) / 2,
      d, DZB d u, DZB d u) ∈ MDRegion := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp := pLaw_isLaw u d hu0 hu1 hd0 (by linarith)
  set S := 1 - InfoTheory.binaryEntropy d + sigmaZB u with hS
  -- `I(X; W) ≤ I(Y₀; W)` through the monotonicity of `h` on `[0, 1/2]`
  have hA0 : 0 ≤ Ad d := by unfold Ad; linarith
  have hA1 : Ad d ≤ 1 := by unfold Ad; linarith
  have hmono : InfoTheory.binaryEntropy (1 / 2 - u) ≤ InfoTheory.binaryEntropy (1 / 2 - u * Ad d) := by
    rw [InfoTheory.Known.binaryEntropy_eq_binEntropy (by linarith) (by linarith),
      InfoTheory.Known.binaryEntropy_eq_binEntropy (by nlinarith) (by nlinarith)]
    apply div_le_div_of_nonneg_right _ hl.le
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨by linarith, by norm_num; linarith⟩
      ⟨by nlinarith, by norm_num; nlinarith⟩ (by nlinarith)
  have hXW := MIf_XW u d hu0 hu1 hd0 hd1
  have hcmi := CMIf_Y12 u d hu0 hu1 hd0 hd1
  have hsum := sum_ZB u d hu0 hu1 hd0 hd1
  set Z := 2 * MIf (pLaw u d) Xv Wv + CMIf (pLaw u d) Xv (fun ω => (Y0v ω, Y1v ω, Y2v ω)) Wv
      + CMIf (pLaw u d) Y1v Y2v Wv with hZ
  have hZS : Z / Real.log 2 ≤ S := by
    rw [hsum, hXW, hcmi, div_le_iff₀ hl, hS]
    unfold sigmaZB
    have : MI (slice u) / Real.log 2 * Real.log 2 = MI (slice u) := by field_simp
    nlinarith
  have hsh := shannon_equal_rates (pLaw u d) hp Xv Y0v Y1v Y2v Wv
  rw [symm_rates u d hu0 hu1 hd0 hd1] at hsh
  have hR : MIf (pLaw u d) Xv (fun ω => (Wv ω, Y1v ω)) / Real.log 2 ≤ S / 2 := by
    rw [div_le_iff₀ hl]
    have : Z ≤ S * Real.log 2 := (div_le_iff₀ hl).mp hZS
    linarith
  have hach := hZB _ Bool (by simp) (pLaw u d) hp Xv Y0v Y1v Y2v Wv (push_X u d) (S / 2) (S / 2) d
    (DZB d u) (DZB d u) hR (by rw [symm_rates u d hu0 hu1 hd0 hd1]; exact hR)
    (by linarith) (le_of_eq (dist0_ZB u d)) (le_of_eq (dist1_ZB u d)) (le_of_eq (dist2_ZB u d))
  exact slack_mem_region _ _ _ _ _ hach

/-- **Proposition 1(b), excess rate.** `ln 2 · σ_ZB(u) ≤ 4u²(1 + 10u)` for `u ∈ [0, 1/16]`. -/
theorem sigmaZB_le (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 16) :
    Real.log 2 * sigmaZB u ≤ 4 * u ^ 2 * (1 + 10 * u) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs := sC_bounds; have hq := qC_bounds
  have hsl := slice_isLaw u hu0 hu1
  -- the marginals and the covariance of the slice
  set m := qC - sC * u with hm
  have hmA : ∀ a, mA (slice u) a = if a then m else 1 - m := by
    intro a
    have h12 := one_sub_two_q
    cases a <;> simp [mA, slice, Fintype.sum_bool, hm, Du] <;>
      first | linear_combination (u - 1 / 2) * h12 | linear_combination (1 / 2 - u) * h12
  have hmB : ∀ b, mB (slice u) b = if b then m else 1 - m := by
    intro b
    have h12 := one_sub_two_q
    cases b <;> simp [mB, slice, Fintype.sum_bool, hm, Du] <;>
      first | linear_combination (u - 1 / 2) * h12 | linear_combination (1 / 2 - u) * h12
  set c := sC * u - sC ^ 2 * u ^ 2 with hc
  have hcov : slice u (true, true) - mA (slice u) true * mB (slice u) true = c := by
    rw [hmA, hmB]
    simp only [if_true, slice, Du, hm, hc]
    have h1 := half_sub_s_sub_q_sq
    have h2 := four_q_identity
    linear_combination h1 + u * h2
  have hs0 : 0 < sC := sC_pos
  have hq0 : 0 < qC := qC_pos
  have hsu : 0 ≤ sC * u := mul_nonneg hs0.le hu0
  have hsu1 : sC * u ≤ 1 / 32 := by nlinarith
  have hm0 : 0.26 < m := by rw [hm]; linarith
  have hm1 : m < 1 / 2 := by rw [hm]; linarith
  have hc0 : 0 ≤ c := by
    rw [hc, show sC * u - sC ^ 2 * u ^ 2 = sC * u * (1 - sC * u) by ring]
    exact mul_nonneg hsu (by linarith)
  have hcu : c ≤ sC * u := by
    rw [hc]; have : 0 ≤ sC ^ 2 * u ^ 2 := by positivity
    linarith
  have hcm : c < m ^ 2 := by
    have : (0.26 : ℝ) ^ 2 < m ^ 2 := pow_lt_pow_left₀ hm0 (by norm_num) (by norm_num)
    have : c ≤ 1 / 32 := hcu.trans hsu1
    nlinarith
  set τ := c / m ^ 2 with hτ
  have hm2pos : 0 < m ^ 2 := by positivity
  have hτ1 : τ < 1 := by rw [hτ, div_lt_one hm2pos]; exact hcm
  have hPi : ∀ x : Bool × Bool, m ^ 2 ≤ mA (slice u) x.1 * mB (slice u) x.2 := by
    rintro ⟨a, b⟩; rw [hmA, hmB]
    cases a <;> cases b <;> simp only [if_true, Bool.false_eq_true, if_false]
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
  have hmi := mi_upper (slice u) hsl τ hτ1 (by rw [hmA]; simp; linarith)
    (by rw [hmA]; simp; linarith) (by rw [hmB]; simp; linarith) (by rw [hmB]; simp; linarith)
    (fun x => by
      rw [hcov, abs_of_nonneg hc0, hτ, div_mul_eq_mul_div, le_div_iff₀ hm2pos]
      exact mul_le_mul_of_nonneg_left (hPi x) hc0)
  rw [hcov, hmA, hmA, hmB, hmB] at hmi
  simp only [if_true, Bool.false_eq_true, if_false] at hmi
  -- simplify the denominator: `2V(1-τ) = 2(1-m)²(m² - c)`
  have hden : 2 * (m * (1 - m) * m * (1 - m)) * (1 - τ) = 2 * (1 - m) ^ 2 * (m ^ 2 - c) := by
    rw [hτ]; first | (field_simp; done) | (field_simp; ring)
  rw [hden] at hmi
  -- `(1-m)² ≥ 1/2` and `m² - c ≥ q²(1 - 8u)`
  have h1m : 1 / 2 ≤ (1 - m) ^ 2 := by
    have hm' : 1 - qC ≤ 1 - m := by rw [hm]; linarith
    have := pow_le_pow_left₀ (by linarith [hq.2]) hm' 2
    rw [one_sub_q_sq] at this
    exact this
  have hnum : sC * (2 * qC + 1) ≤ 8 * qC ^ 2 := by
    have h1 : sC * (2 * qC + 1) ≤ 0.41422 * (2 * 0.292895 + 1) :=
      mul_le_mul hs.2.le (by linarith [hq.2]) (by linarith) (by norm_num)
    have h2 : (0.29289 : ℝ) ^ 2 ≤ qC ^ 2 := pow_le_pow_left₀ (by norm_num) hq.1.le 2
    norm_num at h1 h2 ⊢
    linarith
  have hmc : qC ^ 2 * (1 - 8 * u) ≤ m ^ 2 - c := by
    rw [hm, hc]
    have h1 : 0 ≤ u * (8 * qC ^ 2 - sC * (2 * qC + 1)) := mul_nonneg hu0 (by linarith)
    have h2 : 0 ≤ sC ^ 2 * u ^ 2 := by positivity
    have e : (qC - sC * u) ^ 2 - (sC * u - sC ^ 2 * u ^ 2) - qC ^ 2 * (1 - 8 * u)
        = u * (8 * qC ^ 2 - sC * (2 * qC + 1)) + 2 * (sC ^ 2 * u ^ 2) := by ring
    linarith
  have hq2 : 0 < qC ^ 2 * (1 - 8 * u) := mul_pos (pow_pos hq0 2) (by linarith)
  have hMI : MI (slice u) ≤ 2 * u ^ 2 * (1 + 16 * u) := by
    have hc2 : c ^ 2 ≤ sC ^ 2 * u ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hc0 hcu 2
    have hd : qC ^ 2 * (1 - 8 * u) ≤ 2 * (1 - m) ^ 2 * (m ^ 2 - c) := by
      have h0 : 0 ≤ m ^ 2 - c := by linarith
      have : (m ^ 2 - c) ≤ 2 * (1 - m) ^ 2 * (m ^ 2 - c) := by
        have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 2 * (1 - m) ^ 2) h0
        linarith
      linarith
    have h2 : c ^ 2 / (2 * (1 - m) ^ 2 * (m ^ 2 - c)) ≤ sC ^ 2 * u ^ 2 / (qC ^ 2 * (1 - 8 * u)) :=
      div_le_div₀ (by positivity) hc2 hq2 hd
    have h3 : sC ^ 2 * u ^ 2 / (qC ^ 2 * (1 - 8 * u)) ≤ 2 * u ^ 2 * (1 + 16 * u) := by
      rw [div_le_iff₀ hq2, s_sq_eq]
      have h0 : 0 ≤ u ^ 2 * qC ^ 2 * (8 * u * (1 - 16 * u)) :=
        mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
      have e : 2 * u ^ 2 * (1 + 16 * u) * (qC ^ 2 * (1 - 8 * u))
          = 2 * qC ^ 2 * u ^ 2 + 2 * (u ^ 2 * qC ^ 2 * (8 * u * (1 - 16 * u))) := by ring
      rw [e]; linarith
    linarith
  have hh := one_sub_h_le u hu0 (by linarith)
  have hh2 : 2 * u ^ 2 / (Real.log 2 * (1 - 2 * u)) ≤ 2 * u ^ 2 * (1 + 4 * u) / Real.log 2 := by
    rw [div_le_div_iff₀ (mul_pos hl (by linarith)) hl]
    have h1 : 1 ≤ (1 + 4 * u) * (1 - 2 * u) := by nlinarith
    have h0 : 0 ≤ 2 * u ^ 2 * Real.log 2 := by positivity
    calc 2 * u ^ 2 * Real.log 2 = 2 * u ^ 2 * Real.log 2 * 1 := by ring
      _ ≤ 2 * u ^ 2 * Real.log 2 * ((1 + 4 * u) * (1 - 2 * u)) := mul_le_mul_of_nonneg_left h1 h0
      _ = _ := by ring
  unfold sigmaZB
  have e : Real.log 2 * (1 - InfoTheory.binaryEntropy (1 / 2 - u) + MI (slice u) / Real.log 2)
      = Real.log 2 * (1 - InfoTheory.binaryEntropy (1 / 2 - u)) + MI (slice u) := by
    field_simp
  rw [e]
  have h4 : Real.log 2 * (1 - InfoTheory.binaryEntropy (1 / 2 - u)) ≤ 2 * u ^ 2 * (1 + 4 * u) := by
    have := hh.trans hh2
    rw [le_div_iff₀ hl] at this
    linarith
  have e2 : 2 * u ^ 2 * (1 + 4 * u) + 2 * u ^ 2 * (1 + 16 * u) = 4 * u ^ 2 * (1 + 10 * u) := by ring
  linarith

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
