import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.DegreeWindow
import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.WindowConstants
import Lean.Util.CollectAxioms

/-! A fixed-width window suffices for the asymptotic bound. Its width and the
minimum block length make the spectral error uniformly smaller than 0.00005. -/

open scoped BigOperators Matrix
open Matrix

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

set_option maxRecDepth 8192

private noncomputable def profile (w t : ℕ) : ℝ := (t : ℝ) * ((w-t : ℕ) : ℝ)

private theorem profile_positive {w t : ℕ} (h : t ∈ Finset.Ico 1 w) : 0 < profile w t := by
  have ht := Finset.mem_Ico.mp h
  unfold profile
  exact mul_pos (by exact_mod_cast ht.1) (by exact_mod_cast (Nat.sub_pos_of_lt ht.2))

private theorem profile_bounds {w t : ℕ} (h : t ∈ Finset.Ico 1 w) :
    (w : ℝ)-1 ≤ profile w t ∧ profile w (t-1) ≤ 2*profile w t ∧
      profile w (t-1) + profile w (t+1) = 2*profile w t-2 := by
  have ht := Finset.mem_Ico.mp h
  have hw : (t : ℝ)+1 ≤ w := by exact_mod_cast (Nat.succ_le_of_lt ht.2)
  have hp : (1 : ℝ) ≤ t := by exact_mod_cast ht.1
  have h₁ : ((t-1 : ℕ) : ℝ) = (t : ℝ)-1 := by rw [Nat.cast_sub ht.1, Nat.cast_one]
  unfold profile
  rw [Nat.cast_sub (by omega : t ≤ w), Nat.cast_sub (by omega : t-1 ≤ w),
    Nat.cast_sub (by omega : t+1 ≤ w), h₁, Nat.cast_add, Nat.cast_one]
  refine ⟨by nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (by linarith : 0 ≤ (w : ℝ)-t-1)], ?_, by ring⟩
  calc
    ((t : ℝ)-1)*((w : ℝ)-((t : ℝ)-1)) ≤ (t : ℝ)*((w : ℝ)-t+1) := by
      rw [show (w : ℝ)-((t : ℝ)-1) = (w : ℝ)-t+1 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ ≤ (t : ℝ)*(2*((w : ℝ)-t)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

private noncomputable def weight (q : ℝ) (w t : ℕ) : ℝ := q^t * profile w t

private theorem weight_nonneg {q : ℝ} (hq : 0 ≤ q) (w t : ℕ) : 0 ≤ weight q w t := by
  unfold weight profile
  positivity

private theorem weight_zero (q : ℝ) (w : ℕ) : weight q w 0 = 0 := by simp [weight, profile]

private theorem weight_end (q : ℝ) (w : ℕ) : weight q w w = 0 := by simp [weight, profile]

private theorem weight_after (q : ℝ) (w : ℕ) : weight q w (w+1) = 0 := by
  simp [weight, profile, Nat.sub_eq_zero_of_le]

private theorem window_coefficient
    {n L t : ℕ} (hn : 10^12 ≤ n) (ht : t ∈ Finset.Ico 1 100000)
    {b c v : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 2)
    (hL : windowFraction*(n : ℝ)-100000 ≤ (L+t : ℕ))
    (hU : ((L+t : ℕ) : ℝ) ≤ windowFraction*n)
    (hA₀ : 1 ≤ 3*(1-windowFraction)-c*v) (hA₁ : 3*(1-windowFraction)-c*v ≤ 3) :
    let A := 3*(1-windowFraction)-c*v
    let q := Real.sqrt (windowFraction/A)
    let s := Real.sqrt (windowFraction*A)
    let a := weight q 100000
    (n : ℝ)*(b*windowFraction+2*s-0.00005) * a t ≤
      a (t-1)*((L+t : ℕ) : ℝ) + a t*(b*((L+t : ℕ) : ℝ)) +
        a (t+1)*(3*((n : ℝ)-((L+t : ℕ) : ℝ))-c*(n : ℝ)*v) := by
  intro A q s a
  have hA : 0 < A := by linarith only [hA₀]
  have hx : 0 < windowFraction := by norm_num [windowFraction]
  have hq : 0 < q := Real.sqrt_pos.mpr (div_pos hx hA)
  have hnn : (10^12 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith only [hnn]
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = windowFraction*A := Real.sq_sqrt (mul_nonneg hx.le hA.le)
  have hq2 : q^2 = windowFraction/A := Real.sq_sqrt (div_nonneg hx.le hA.le)
  have hqA : q*A = s := by
    apply (sq_eq_sq₀ (mul_nonneg hq.le hA.le) hs0).mp
    rw [mul_pow, hq2, hs2]
    field_simp [hA.ne']
  have hs : s ≤ 1 := by
    apply (sq_le_sq₀ hs0 zero_le_one).mp
    rw [hs2, one_pow]
    linarith only [mul_le_mul_of_nonneg_left hA₁ hx.le,
      show windowFraction*3 ≤ 1 by norm_num [windowFraction]]
  have hqmin : (1 : ℝ)/10 ≤ q := by
    apply (sq_le_sq₀ (by norm_num) hq.le).mp
    rw [hq2, le_div_iff₀ hA]
    linarith only [hA₁, show windowFraction = 0.03714 by rfl]
  have hqinv : 1/q ≤ (10 : ℝ) := (div_le_iff₀ hq).2 (by linarith only [hqmin])
  have hsx : windowFraction/q = s := by
    apply (div_eq_iff hq.ne').2
    rw [← hqA]
    calc
      windowFraction = (windowFraction/A)*A := by field_simp [hA.ne']
      _ = q^2*A := by rw [hq2]
      _ = q*A*q := by ring
  let J : ℝ := ((L+t : ℕ) : ℝ)
  let e : ℝ := 100000/(n : ℝ)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hj : windowFraction-e ≤ J/n := (le_div_iff₀ hn').2 (by
    have he' : e*(n : ℝ) = 100000 := by dsimp [e]; field_simp [hn'.ne']
    rw [sub_mul, he']
    exact hL)
  have hj₁ : J/n/q ≥ s-e/q := by
    rw [← hsx, ← sub_div]
    exact div_le_div_of_nonneg_right hj hq.le
  have hj₂ : b*(windowFraction-e) ≤ b*(J/n) := mul_le_mul_of_nonneg_left hj hb
  have hj₃ : q*(3*(1-J/n)-c*v) ≥ s := by
    rw [← hqA]
    apply mul_le_mul_of_nonneg_left _ hq.le
    have hj' : J/n ≤ windowFraction := (div_le_iff₀ hn').2 hU
    dsimp [A]
    linarith only [hj']
  obtain ⟨hfmin,hfprev,hfsum⟩ := profile_bounds ht
  let f := profile 100000
  change f (t-1) ≤ 2*f t at hfprev
  change f (t-1) + f (t+1) = 2*f t-2 at hfsum
  have hf : 0 < f t := profile_positive ht
  have hfl : 0 ≤ f (t-1) := by unfold f profile; positivity
  have hfr : 0 ≤ f (t+1) := by unfold f profile; positivity
  have herr : 2*s / 99999 + (2*(1/q)+b)*e ≤ 0.00005 := by
    have hfirst : 2*s/99999 ≤ (2 : ℝ)/99999 := by
      exact div_le_div_of_nonneg_right (by linarith only [hs]) (by norm_num)
    have hcoeff : 2*(1/q)+b ≤ 22 := by linarith only [hqinv,hb']
    have he' : e ≤ (1 : ℝ)/10^7 := (div_le_iff₀ hn').2 (by norm_num; linarith only [hnn])
    linarith only [hfirst, (mul_le_mul_of_nonneg_right hcoeff he).trans
      (mul_le_mul_of_nonneg_left he' (by norm_num : (0:ℝ) ≤ 22))]
  have hsmall : (2*s) ≤ (2*s/99999)*f t := by
    have hh : (2*s/99999)*99999 ≤ (2*s/99999)*f t :=
      mul_le_mul_of_nonneg_left (by norm_num only [Nat.cast_ofNat] at hfmin; linarith only [hfmin]) (by positivity)
    convert hh using 1 <;> ring
  have haux : (b*windowFraction+2*s-0.00005)*f t ≤
      (J/n/q)*f (t-1) + b*(J/n)*f t + q*(3*(1-J/n)-c*v)*f (t+1) := by
    have hL₁ := mul_le_mul_of_nonneg_right hj₁ hfl
    have hL₂ := mul_le_mul_of_nonneg_right hj₂ hf.le
    have hL₃ := mul_le_mul_of_nonneg_right hj₃ hfr
    have herror := mul_le_mul_of_nonneg_right herr hf.le
    have he' : f (t-1)*(e/q) ≤ 2*f t*(e/q) :=
      mul_le_mul_of_nonneg_right hfprev (div_nonneg he hq.le)
    calc
      _ ≤ (s - e/q)*f (t-1) + b*(windowFraction-e)*f t + s*f (t+1) := by
        have h := congrArg (fun z : ℝ => s*z) hfsum
        change s*(f (t-1)+f (t+1)) = s*(2*f t-2) at h
        linear_combination herror + hsmall + he' - h
      _ ≤ _ := add_le_add (add_le_add hL₁ hL₂) hL₃
  have htpos : 1 ≤ t := (Finset.mem_Ico.mp ht).1
  have hpow : q^(t-1) = q^t/q := by
    apply (eq_div_iff hq.ne').mpr
    rw [← pow_succ, Nat.sub_add_cancel htpos]
  have hfinal := mul_le_mul_of_nonneg_left haux (mul_nonneg hn'.le (pow_nonneg hq.le t))
  unfold a weight
  change _ ≤ q ^ (t-1) * f (t-1) * J + q ^ t * f t * (b*J) +
    q ^ (t+1) * f (t+1) * (3*((n : ℝ)-J)-c*n*v)
  rw [hpow, pow_succ]
  convert hfinal using 1
  · ring
  · field_simp [hn'.ne', hq.ne']
    <;> ring

/-- Apply the numerical row margin to a finite recurrence witness. The
window remains below the degree used in the Hamming-ball rank bound. -/
theorem schur_window_witness {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 10^12 ≤ n) {v : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v ≤ 0.0588)
    (T : Matrix α α ℝ) (E : ℕ → Matrix α α ℝ)
    (hE : ∀ j ≤ n, (E j).PosSemidef ∧ (E j).rank ≤ n.choose j * 3^j ∧ ∀ i, 0 < E j i i)
    (hrec : ∀ b c : ℝ, SchurRow b c → ∀ j : ℕ, 1 ≤ j → j < n →
      (T ⊙ E j - ((((j+1 : ℕ) : ℝ) • E (j+1) + (b*j) • E j) +
        (3*((n : ℝ)-j+1)-c*(n : ℝ)*v) • E (j-1))).PosSemidef) :
    ∃ κ : ℕ, ∃ s : ℝ, ∃ F : Matrix α α ℝ,
      (κ : ℝ) ≤ windowFraction*n ∧ 0 ≤ s ∧ 3-8*v-8*targetRate+0.00015 ≤ s ∧
      F.PosSemidef ∧ (∀ i, 0 < F i i) ∧
      (T ⊙ F - ((n : ℝ)*s) • F).PosSemidef ∧
      (F.rank : ℝ) ≤ ∑ j ∈ Finset.range (κ+1), (n.choose j : ℝ)*3^j := by
  obtain ⟨b,c,hrow,hb,hb',hA₀,hA₁,hmargin⟩ := schur_row_with_margin hv₀ hv₁
  let A := 3*(1-windowFraction)-c*v
  let q := Real.sqrt (windowFraction/A)
  let s := b*windowFraction + 2*Real.sqrt (windowFraction*A) - 0.00005
  let κ : ℕ := ⌊windowFraction*(n : ℝ)⌋₊
  let L := κ-100000
  let a := weight q 100000
  let R (t : ℕ) := E (L+t)
  let U (t : ℕ) : ℝ := (L+t : ℕ)
  let B (t : ℕ) := b*U t
  let D (t : ℕ) := 3*((n : ℝ)-U t)-c*(n : ℝ)*v
  have hx : 0 < windowFraction := by norm_num [windowFraction]
  have hq : 0 < q := Real.sqrt_pos.mpr (div_pos hx (by dsimp [A]; linarith only [hA₀]))
  have hn' : (10^12 : ℝ) ≤ n := by exact_mod_cast hn
  have hκ₁ : (κ : ℝ) ≤ windowFraction*n := Nat.floor_le (by positivity)
  have hκ₂ : windowFraction*(n : ℝ) < (κ : ℝ)+1 := Nat.lt_floor_add_one _
  have hwκ : 100000 ≤ κ := by
    have hmain : (100000 : ℝ) < windowFraction*(n : ℝ) := by
      norm_num [windowFraction]
      linarith only [hn']
    have h' : (99999 : ℝ) < (κ : ℝ) := by linarith only [hmain,hκ₂]
    have : 99999 < κ := by exact_mod_cast h'
    omega
  have hκn : κ < n := by
    have h : windowFraction*(n : ℝ) < n := by norm_num [windowFraction]; linarith only [hn']
    exact_mod_cast (hκ₁.trans_lt h)
  have hL : L+100000=κ := Nat.sub_add_cancel hwκ
  have hLt (t : ℕ) (ht : t ≤ 100000) : L+t ≤ κ := by omega
  have ha : ∀ t ∈ Finset.Ico 1 100000, 0 < a t := by
    intro t ht
    exact mul_pos (pow_pos hq _) (profile_positive ht)
  have hR : ∀ t ≤ 100000, (R t).PosSemidef ∧ ∀ i, 0 < R t i i := by
    intro t ht
    exact ⟨(hE _ ((hLt t ht).trans hκn.le)).1, (hE _ ((hLt t ht).trans hκn.le)).2.2⟩
  have hrecR : ∀ t ∈ Finset.Ico 1 100000, (T ⊙ R t -
      (U (t+1) • R (t+1) + B t • R t + D (t-1) • R (t-1))).PosSemidef := by
    intro t ht
    have ht' := Finset.mem_Ico.mp ht
    have h := hrec b c hrow (L+t) (by omega) (((hLt t ht'.2.le)).trans_lt hκn)
    have he : L+(t-1)=L+t-1 := by omega
    have he' : L+(t+1)=L+t+1 := by omega
    have hcast : (((L+t-1 : ℕ) : ℝ)) = ((L+t : ℕ) : ℝ)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ L+t), Nat.cast_one]
    have hD : D (t-1) = 3*((n : ℝ)-((L+t : ℕ) : ℝ)+1)-c*(n : ℝ)*v := by
      simp only [D, U, he, hcast]
      ring
    simpa only [R, U, B, he, he', hD] using h
  have hcoeff : ∀ t ∈ Finset.range (100000+1),
      (if t ∈ Finset.Ico 1 100000 then (n : ℝ)*s*a t else 0) ≤
        a (t-1)*U t + a t*B t + a (t+1)*D t := by
    intro t ht
    by_cases h : t ∈ Finset.Ico 1 100000
    · rw [if_pos h]
      have ht' := Finset.mem_Ico.mp h
      have hJu : ((L+t : ℕ) : ℝ) ≤ windowFraction*n :=
        (by exact_mod_cast hLt t ht'.2.le : ((L+t : ℕ) : ℝ) ≤ (κ : ℝ)).trans hκ₁
      have hJl : windowFraction*(n : ℝ)-100000 ≤ ((L+t : ℕ) : ℝ) := by
        have hh : κ+1 ≤ L+t+100000 := by omega
        have hh' : (κ : ℝ)+1 ≤ ((L+t : ℕ) : ℝ)+100000 := by exact_mod_cast hh
        linarith only [hκ₂, hh']
      exact window_coefficient hn h hb hb' hJl hJu hA₀ hA₁
    · rw [if_neg h]
      have ht' := Finset.mem_range.mp ht
      have hh : t = 0 ∨ t = 100000 := by
        by_contra! hc'
        exact h (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      rcases hh with rfl | rfl
      · have hD₀ : 0 ≤ D 0 := by
          have h₀ : U 0 ≤ windowFraction*n := by
            have hh := hLt 0 (Nat.zero_le 100000)
            have hcast : ((L+0 : ℕ) : ℝ) ≤ (κ : ℝ) := Nat.cast_le.mpr hh
            exact hcast.trans hκ₁
          have hpos : 0 ≤ (n : ℝ)*A :=
            mul_nonneg (Nat.cast_nonneg _) (by dsimp [A]; linarith only [hA₀])
          calc
            0 ≤ (n : ℝ)*A := hpos
            _ ≤ D 0 := by dsimp only [D,A]; nlinarith only [h₀]
        simpa only [Nat.zero_sub, zero_add, a, weight_zero, zero_mul, zero_add]
          using mul_nonneg (weight_nonneg hq.le 100000 1) hD₀
      · simp only [a, weight_end, weight_after, zero_mul, add_zero]
        exact mul_nonneg (weight_nonneg hq.le _ _) (Nat.cast_nonneg _)
  let F : Matrix α α ℝ := ∑ t ∈ Finset.Ico 1 100000, a t • R t
  have hw : F.PosSemidef ∧ (∀ i, 0 < F i i) ∧ (T ⊙ F - ((n : ℝ)*s) • F).PosSemidef :=
    schur_weighted_window (by omega : 2 ≤ 100000) T R a U D B ((n : ℝ)*s)
      (weight_zero q _) (weight_end q _) (weight_after q _) ha hR hrecR hcoeff
  have hbound : 3-8*v-8*targetRate+0.00015 ≤ s := by
    dsimp [s, A]
    norm_num [spectralMargin] at hmargin
    linarith only [hmargin]
  have hs : 0 ≤ s := by
    have h : (0 : ℝ) < 3-8*v-8*targetRate+0.00015 := by
      norm_num [targetRate]
      linarith only [hv₁]
    exact (h.trans_le hbound).le
  have hRank : (F.rank : ℝ) ≤ ∑ j ∈ Finset.range (κ+1), (n.choose j : ℝ)*3^j :=
    schur_window_rank n κ L 100000 hL.le a E (fun j hj => (hE j (hj.trans hκn.le)).2.1)
  clear_value F
  obtain ⟨hF,hdiag,hwindow⟩ := hw
  exact ⟨κ,s,F,hκ₁,hs,hbound,hF,hdiag,hwindow,hRank⟩

run_cmd do
  for result in #[``schur_window_witness] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
