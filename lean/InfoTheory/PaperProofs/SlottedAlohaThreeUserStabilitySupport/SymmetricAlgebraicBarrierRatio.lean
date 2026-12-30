import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricAlgebraicCoordinates
import Lean.Util.CollectAxioms

/-! Exact Bernoulli and geometric scalar bounds for the symmetric barrier. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

private theorem algebraic_barrier_matched_signs {p r s lam eta t u : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r) (hrp : r ≤ p) (hs : s = r*(1-p))
    (hl : 0 < lam) (hls : lam < s) (hehalf : 1/2 < eta) (heone : eta ≤ 1)
    (ht : 0 < t) (ht1 : t < 1) (hu : 0 ≤ u)
    (hmatch : 2*s*eta^2*t^2 = 2*(s-lam)+(2*p-1)*(lam*(2*eta+lam))*t) :
    let L := lam*(2*eta+lam)
    let a := 2*s*eta^2
    let B := 2*(s-lam)+(4*s*eta-L)*u+a*u^2
    let N := L-a*u
    0 < B+(2*p-1)*(u+t)*N ∧ 0 < 4*s*eta-2*(1-p)*L-2*a*t := by
  let L := lam*(2*eta+lam)
  let a := 2*s*eta^2
  let B := 2*(s-lam)+(4*s*eta-L)*u+a*u^2
  let N := L-a*u
  let M := L/(2*r*eta)
  let v := (1-M)/eta
  have he : 0 < eta := by linarith only [hehalf]
  have hc : 0 < 1-p := sub_pos.mpr hp1
  have hs0 : 0 < s := hl.trans hls
  have hb : 0 < 2*(s-lam) := by linarith only [hls]
  have ha : 0 < a := by dsimp [a]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hf : 0 < 2*eta+lam := by positivity
  have hden : 0 < 2*r*eta := by positivity
  have hsP : s ≤ p*(1-p) := hs.trans_le (mul_le_mul_of_nonneg_right hrp hc.le)
  have hsp : s ≤ p := hsP.trans (mul_le_of_le_one_right hp.le (by linarith only [hp]))
  have hsl : lam < 1/4 := hls.trans_le (hsP.trans (by nlinarith only [sq_nonneg (p-1/2)]))
  have hpl : lam < p := hls.trans_le hsp
  have hsep : lam*(1-p) < 2*p*eta := by
    have hmul := mul_pos hp (show 0 < 2*eta-1 by linarith only [hehalf])
    nlinarith only [hmul,hpl,mul_nonneg hp.le hl.le]
  have hLmax : L < 2*r*eta := by
    have h₁ := mul_lt_mul_of_pos_right hls hf
    have h₂ := mul_lt_mul_of_pos_left (show (1-p)*(2*eta+lam) < 2*eta by nlinarith only [hsep]) hr
    dsimp only [L]
    rw [hs] at h₁
    nlinarith only [h₁,h₂]
  have hM : 0 < M := div_pos hL hden
  have hM1 : M < 1 := (div_lt_one hden).2 hLmax
  have hLM : 2*r*eta*M = L := mul_div_cancel₀ L hden.ne'
  have hv : 0 < v := div_pos (sub_pos.mpr hM1) he
  have hvEq : eta*v = 1-M := mul_div_cancel₀ _ he.ne'
  have hR : 2*r*eta < p*(2*eta+lam)^2 := by
    have h₁ := mul_le_mul_of_nonneg_right hrp (show 0 ≤ 2*eta by positivity)
    have h₂ := mul_pos he (show 0 < 2*eta-1 by linarith only [hehalf])
    have h₃ : 2*eta < (2*eta+lam)^2 := by
      nlinarith only [h₂,sq_nonneg lam,mul_nonneg he.le hl.le]
    exact (show 2*r*eta ≤ p*(2*eta) by nlinarith only [h₁]).trans_lt
      (mul_lt_mul_of_pos_left h₃ hp)
  have hptest : lam/(2*eta+lam) < p*M := by
    apply (div_lt_iff₀ hf).2
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_right hn hden.le
    have heq := congrArg (fun x => p*(2*eta+lam)*x) hLM
    have hineq := mul_lt_mul_of_pos_left hR hl
    dsimp only [L] at heq
    nlinarith only [heq,hineq,hh]
  have hlink : 2*r*M-2*lam = 2*r*M*(lam/(2*eta+lam)) := by
    field_simp [hf.ne']
    dsimp only [L] at hLM
    nlinarith only [hLM]
  have hLv : L*v = 2*r*M*(1-M) := by
    rw [← hLM, ← hvEq]
    ring
  change a*t^2 = 2*(s-lam)+(2*p-1)*L*t at hmatch
  have heval : a*v^2-(2*p-1)*L*v-2*(s-lam) =
      2*r*(p*M^2-M)+2*lam := calc
    _ = 2*r*(1-p)*(eta*v)^2 - (2*p-1)*(L*v) - 2*(r*(1-p)-lam) := by
      dsimp only [a]
      rw [hs]
      ring
    _ = _ := by rw [hvEq,hLv]; ring
  have hvpos : 0 < a*v^2-(2*p-1)*L*v-2*(s-lam) := by
    have h := mul_pos (mul_pos (show 0 < 2*r by positivity) hM) (sub_pos.mpr hptest)
    nlinarith only [h,heval,hlink]
  have hsecond : 0 < a*t-(2*p-1)*L := by
    apply pos_of_mul_pos_right _ ht.le
    nlinarith only [hmatch,hb]
  have hfact : a*v^2-(2*p-1)*L*v-2*(s-lam) =
      (v-t)*(a*v+(a*t-(2*p-1)*L)) := by
    linear_combination hmatch
  rw [hfact] at hvpos
  have htv := sub_pos.mp (pos_of_mul_pos_left hvpos
    (add_nonneg (mul_nonneg ha.le hv.le) hsecond.le))
  have htM : eta*t < 1-M := by
    rw [← hvEq]
    exact mul_lt_mul_of_pos_left htv he
  have hlead : 0 < 4*s*eta-2*(1-p)*L-2*a*t := by
    have heq : 4*s*eta-2*(1-p)*L-2*a*t = 4*s*eta*(1-M-eta*t) := by
      dsimp only [a]
      rw [hs, ← hLM]
      ring
    rw [heq]
    exact mul_pos (by positivity) (sub_pos.mpr htM)
  let C := 4*s*eta-2*(1-p)*L-(2*p-1)*a*t
  have hC : 0 < C := by
    dsimp only [C]
    by_cases hcp : 0 ≤ 2*p-1
    · have hat : eta*t ≤ 1 := (mul_le_of_le_one_right he.le ht1.le).trans heone
      have hbound : (2*p-1)*a*t ≤ 2*s*eta*(2*p-1) := by
        have hh := mul_le_of_le_one_right hcp hat
        have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*s*eta by positivity)
        dsimp only [a]
        nlinarith only [hh']
      have hp3 : 0 < 3-2*p := by linarith only [hp1]
      have h₁ := mul_lt_mul_of_pos_right hls (show 0 < 2*eta*(3-2*p) by positivity)
      have h₂ := mul_pos hl (show 0 < eta-(1-p)*lam by
        nlinarith only [hsl,hehalf,mul_nonneg hp.le hl.le])
      dsimp only [L]
      nlinarith only [h₁,h₂,hbound]
    · have hh := mul_lt_mul_of_pos_left hLmax (show 0 < 2*(1-p) by positivity)
      have hbase : 2*(1-p)*L < 4*s*eta := by
        rw [hs]
        nlinarith only [hh]
      have hh' := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hcp) ha.le) ht.le
      nlinarith only [hbase,hh']
  have hD : 0 < B+(2*p-1)*(u+t)*N := by
    have heq : B+(2*p-1)*(u+t)*N =
        a*t^2+C*u+2*(1-p)*a*u^2 := by
      dsimp only [B,N,C]
      linear_combination -hmatch
    rw [heq]
    positivity
  exact ⟨hD,hlead⟩

private theorem algebraic_barrier_ratio_core {p r s lam eta y u D : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r) (hrp : r ≤ p) (hs : s = r*(1-p))
    (hl : 0 < lam) (hls : lam < s) (hehalf : 1/2 < eta) (heone : eta ≤ 1)
    (hy : 1 < y) (hu0 : 0 < u) (hD : 0 < D)
    (hUK : u ≤ lam*(2*eta+lam)/(2*s*eta^2))
    (hGeom : D = (1+u)^2*(lam*(2*eta+lam)-2*s*eta^2*u) +
      u*(2*(s-lam)+(4*s*eta-lam*(2*eta+lam))*u+2*s*eta^2*u^2))
    (hroot : (lam*(2*eta+lam)/(2*s*eta^2))*y^2 +
      (2*p-1)*(lam*(2*eta+lam)/(2*s*eta^2))*(lam*(2*eta+lam)/(2*(s-lam)))*y -
      lam*(2*eta+lam)/(2*(s-lam)) = 0) :
    let q := (lam*(2*eta+lam)-2*s*eta^2*u)/D
    let w := 1+u
    let g := 1-1/y
    let den := 1-w^2*q+(2*p-1)*u*q*(w-g)
    0 < den ∧ (1-p)/(1-g)*(u*(1-2*g*w*q+g^2*q)/den) ≤
      (1-p)*(lam*(2*eta+lam)/(2*s*eta^2))*y := by
  let L := lam*(2*eta+lam)
  let a := 2*s*eta^2
  let K := L/a
  let b := 2*(s-lam)
  let c := 2*p-1
  let N := L-a*u
  let B := b+(4*s*eta-L)*u+a*u^2
  let t := 1/y
  let g := 1-t
  let q := N/D
  let den := 1-(1+u)^2*q+c*u*q*(1+u-g)
  let num := 1-2*g*(1+u)*q+g^2*q
  let U := B+c*(u+t)*N
  let V := (u+t)^2*N+u*B
  let Gap := 4*s*eta-2*(1-p)*L-2*a*t
  have he : 0 < eta := by linarith only [hehalf]
  have hs0 : 0 < s := hl.trans hls
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; linarith only [hls]
  have hL : 0 < L := by dsimp [L]; positivity
  have hy0 : 0 < y := zero_lt_one.trans hy
  have ht : 0 < t := one_div_pos.mpr hy0
  have ht1 : t < 1 := (div_lt_one hy0).2 hy
  change (L/a)*y^2 + c*(L/a)*(L/b)*y-L/b=0 at hroot
  have hnorm : b*y^2+c*L*y-a=0 := calc
    _ = (a*b/L)*((L/a)*y^2+c*(L/a)*(L/b)*y-L/b) := by
      field_simp [ha.ne',hb.ne',hL.ne']
    _ = 0 := by rw [hroot,mul_zero]
  have hmatch : a*t^2 = b+c*L*t := by
    dsimp only [t]
    field_simp [hy0.ne']
    nlinarith only [hnorm]
  have hGeom' : D = (1+u)^2*N+u*B := hGeom
  obtain ⟨hU,hGap⟩ := algebraic_barrier_matched_signs hp hp1 hr hrp hs hl hls hehalf heone ht ht1 hu0.le hmatch
  change 0 < U at hU
  change 0 < Gap at hGap
  have hKa : a*K = L := mul_div_cancel₀ _ ha.ne'
  have hN : N = a*(K-u) := by dsimp only [N]; rw [mul_sub,hKa]
  have hpoly : B+a*(u+t)*(K*c-u-t) = u*Gap := by
    have heq := congrArg (fun x => c*(u+t)*x) hKa
    dsimp only [B,Gap]
    linear_combination heq-hmatch
  have hdiff : K*U-V = (K-u)*u*Gap := calc
    _ = (K-u)*(B+a*(u+t)*(K*c-u-t)) := by dsimp only [U,V]; rw [hN]; ring
    _ = _ := by rw [hpoly]; ring
  have hVU : V/U ≤ K := by
    apply (div_le_iff₀ hU).2
    have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hUK) hu0.le) hGap.le
    linarith only [hdiff,h]
  have hqD : q*D = N := div_mul_cancel₀ _ hD.ne'
  have hDen : den*D = u*U := by
    have hh := congrArg (fun x => (c*u*(u+t)-(1+u)^2)*x) hqD
    dsimp only [den,U,g]
    linear_combination hGeom'+hh
  have hNum : num*D = V := by
    have hh := congrArg (fun x => (g^2-2*g*(1+u))*x) hqD
    dsimp only [num,V,g] at hh ⊢
    linear_combination hGeom'+hh
  have hpos : 0 < den := pos_of_mul_pos_left (by rw [hDen]; exact mul_pos hu0 hU) hD.le
  have hratio : u*num/den = V/U := by
    symm
    apply (div_eq_iff hU.ne').2
    symm
    calc
      _ = (num/den)*(u*U) := by rw [mul_div_assoc]; ring
      _ = (num/den)*(den*D) := by rw [hDen]
      _ = V := by rw [← mul_assoc, div_mul_cancel₀ _ hpos.ne',hNum]
  have hpre : (1-p)/(1-g) = (1-p)*y := by
    dsimp only [g,t]
    field_simp [hy0.ne']
    ring
  refine ⟨hpos,?_⟩
  change (1-p)/(1-g)*(u*num/den) ≤ (1-p)*K*y
  rw [hratio,hpre]
  have hh := mul_le_mul_of_nonneg_left hVU (show 0 ≤ (1-p)*y by positivity)
  nlinarith only [hh]

/-- The matched Bernoulli barrier bounds the scalar contour ratio, with
strict positivity of its denominator on the open arc. -/
theorem symmetric_bernoulli_barrier_ratio_le {p r s lam y u : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r) (hrp : r ≤ p) (hs : s = r*(1-p))
    (hl : 0 < lam) (hls : lam < s) (hy : 1 < y)
    (hu : u ∈ Set.Ioo 0 (lam*(2-lam)/(2*s*(1-lam)^2)))
    (hroot : (lam*(2-lam)/(2*s*(1-lam)^2))*y^2 +
      (2*p-1)*(lam*(2-lam)/(2*s*(1-lam)^2))*(lam*(2-lam)/(2*(s-lam)))*y -
      lam*(2-lam)/(2*(s-lam)) = 0) :
    let D := lam*(1+2*s*u)*(2-lam+2*(1-lam)*u)
    let q := (lam*(2-lam)-2*s*(1-lam)^2*u)/D
    let w := 1+u
    let g := 1-1/y
    let den := 1-w^2*q+(2*p-1)*u*q*(w-g)
    0 < den ∧ (1-p)/(1-g)*(u*(1-2*g*w*q+g^2*q)/den) ≤
      (1-p)*(lam*(2-lam)/(2*s*(1-lam)^2))*y := by
  have hs0 := hl.trans hls
  have hs4 : s ≤ 1/4 := (hs.trans_le (mul_le_mul_of_nonneg_right hrp (sub_pos.mpr hp1).le)).trans
    (by nlinarith only [sq_nonneg (p-1/2)])
  have he : 1/2 < 1-lam := by linarith only [hls,hs4]
  have he1 : 1-lam ≤ 1 := by linarith only [hl]
  have hBound : 2*(1-lam)+lam = 2-lam := by ring
  have hu0 := hu.1
  have hD : 0 < lam*(1+2*s*u)*(2-lam+2*(1-lam)*u) := by
    have h1 : 0 < 1-lam := by linarith only [he]
    have h2 : 0 < 2-lam := by linarith only [he]
    positivity
  simpa only [hBound] using
    (algebraic_barrier_ratio_core hp hp1 hr hrp hs hl hls he he1 hy hu0 hD
      (by simpa only [hBound] using hu.2.le) (by ring) (by simpa only [hBound] using hroot))

/-- The matched geometric barrier bounds the scalar contour ratio, with
strict positivity of its denominator on the open arc. -/
theorem symmetric_geometric_barrier_ratio_le {p r s lam y u : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r) (hrp : r ≤ p) (hs : s = r*(1-p))
    (hl : 0 < lam) (hls : lam < s) (hy : 1 < y)
    (hu : u ∈ Set.Ioo 0 (lam*(2+lam)/(2*s)))
    (hroot : (lam*(2+lam)/(2*s))*y^2 +
      (2*p-1)*(lam*(2+lam)/(2*s))*(lam*(2+lam)/(2*(s-lam)))*y -
      lam*(2+lam)/(2*(s-lam)) = 0) :
    let D := lam*(2+lam+2*(1+lam)*u)
    let q := (lam*(2+lam)-2*s*u)/D
    let w := 1+u
    let g := 1-1/y
    let den := 1-w^2*q+(2*p-1)*u*q*(w-g)
    0 < den ∧ (1-p)/(1-g)*(u*(1-2*g*w*q+g^2*q)/den) ≤
      (1-p)*(lam*(2+lam)/(2*s))*y := by
  have hu0 := hu.1
  have hD : 0 < lam*(2+lam+2*(1+lam)*u) := by positivity
  simpa only [mul_one, one_pow] using
    (algebraic_barrier_ratio_core hp hp1 hr hrp hs hl hls (show (1/2 : ℝ) < 1 by norm_num)
      le_rfl hy hu0 hD (by simpa only [mul_one,one_pow] using hu.2.le)
      (by ring) (by simpa only [mul_one,one_pow] using hroot))

open Lean Elab Command in
run_cmd do
  for n in [``symmetric_bernoulli_barrier_ratio_le, ``symmetric_geometric_barrier_ratio_le] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
