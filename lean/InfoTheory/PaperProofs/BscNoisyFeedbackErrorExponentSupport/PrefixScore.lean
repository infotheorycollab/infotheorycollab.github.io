import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.RivalDirection

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

variable {m M : ℕ}

def signRow (x : Fin M → Word m) (i : Fin M) (t : Fin m) := bitSign (x i t)

def combinedRow (x : Fin M → Word m) (b : RivalVector M) (t : Fin m) :=
  ∑ k, b k*signRow x k t

structure FlatPrefix (x : Fin M → Word m) (ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  pair : ∀ i j, i ≠ j → |∑ t, signRow x i t * signRow x j t| ≤ ε
  four : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l →
    |∑ t, signRow x k t * signRow x l t * (signRow x i t*signRow x j t)| ≤ ε

theorem sign_sq (x : Fin M → Word m) (k : Fin M) (t : Fin m) :
    signRow x k t * signRow x k t = 1 := by
  unfold signRow bitSign
  split <;> norm_num

theorem gram_entry {x : Fin M → Word m} {ε : ℝ} (hx : FlatPrefix x ε)
    (k j : Fin M) :
    |(∑ t, signRow x k t * signRow x j t) - (if k=j then (m:ℝ) else 0)| ≤ ε := by
  by_cases h : k=j
  · simpa [h,sign_sq] using hx.nonneg
  · simpa [h] using hx.pair k j h

theorem combined_entry {x : Fin M → Word m} {ε : ℝ} (hx : FlatPrefix x ε)
    (b : RivalVector M) (j : Fin M) :
    |(∑ t, combinedRow x b t * signRow x j t) - m*b j| ≤ ε*rivalNorm b := by
  have he : (∑ t, combinedRow x b t * signRow x j t) - m*b j =
      ∑ k, b k * ((∑ t, signRow x k t * signRow x j t) - if k=j then (m:ℝ) else 0) := by
    simp only [combinedRow,Finset.sum_mul,mul_assoc,mul_sub,Finset.sum_sub_distrib,
      Finset.mul_sum,mul_ite,mul_zero]
    rw [Finset.sum_comm]
    simp [mul_comm]
  rw [he,rivalNorm,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul,mul_comm ε]
  exact mul_le_mul_of_nonneg_left (gram_entry hx k j) (abs_nonneg _)

theorem gram_quadratic {x : Fin M → Word m} {i : Fin M} {ε : ℝ} (he : 0 ≤ ε)
    (b : RivalVector M) (hi : b i = 0) (W : Fin m → ℝ) (D : ℝ)
    (hW : ∀ k l, i ≠ k → i ≠ l →
      |(∑ t, signRow x k t * signRow x l t * W t) - if k=l then D else 0| ≤ ε) :
    |(∑ t, (combinedRow x b t)^2 * W t) - D*rivalEnergy b| ≤ ε*(rivalNorm b)^2 := by
  let G := fun k l => (∑ t, signRow x k t * signRow x l t * W t) - if k=l then D else 0
  have ha (t) : (combinedRow x b t)^2 * W t =
      ∑ k, ∑ l, b k * b l * (signRow x k t * signRow x l t * W t) := by
    rw [combinedRow,sq,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hh (k) : ∑ l, b k * b l * (if k=l then D else 0) = D*(b k)^2 := by
    simp [mul_ite]
    ring
  have hg : (∑ t, (combinedRow x b t)^2 * W t) - D*rivalEnergy b =
      ∑ k, ∑ l, b k*b l*G k l := by
    simp only [ha,G,mul_sub,Finset.sum_sub_distrib,hh,rivalEnergy,Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hn : ε*(rivalNorm b)^2 = ∑ k, ∑ l, ε*|b k| *|b l| := by
    simp only [rivalNorm,sq,← Finset.mul_sum,← Finset.sum_mul]
    ring
  rw [hg,hn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_))
  by_cases hk : i=k
  · simp [← hk,hi]
  by_cases hl : i=l
  · simp [← hl,hi]
  rw [abs_mul,abs_mul,show ε*|b k| *|b l| = |b k| *|b l| *ε by ring]
  exact mul_le_mul_of_nonneg_left (hW k l hk hl) (by positivity)

end
open Lean Elab Command in
run_cmd do
  for result in #[``combined_entry,``gram_quadratic,``sign_sq,``gram_entry] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

variable {m M : ℕ}

def echoVariance (u : ℝ) := (1+ksProxy u)/2

theorem echo_variance_bounds {u : ℝ} (hu : 0 < u ∧ u < 1) :
    1/2 ≤ echoVariance u ∧ echoVariance u ≤ 1 := by
  unfold echoVariance
  obtain ⟨h,_,hh⟩ := proxy_bounds hu
  constructor <;> linarith

theorem echo_mean_linear (p q : ℝ) (a b : Bool) :
    reflectedMean p q a b = (1-2*p)*(1-2*q)/2 * (bitSign a + bitSign b) := by
  cases a <;> cases b <;> simp [reflectedMean,bitSign] <;> ring

theorem echo_variance_linear {p q : ℝ} (hu : 0 < (1-2*p)*(1-2*q)) (a b : Bool) :
    let u := (1-2*p)*(1-2*q)
    ksProxy |reflectedMean p q a b| =
      echoVariance u - (1-echoVariance u)*(bitSign a * bitSign b) := by
  have h₀ : ksProxy 0 = 1 := by simp [ksProxy]
  cases a <;> cases b <;> simp [reflectedMean,bitSign,echoVariance,abs_of_pos hu,h₀] <;> ring

theorem prefix_variance {x : Fin M → Word m} {ε : ℝ} (hx : FlatPrefix x ε)
    {i j : Fin M} (hij : i ≠ j) (b : RivalVector M) (hi : b i = 0)
    {p q : ℝ} (hu : 0 < (1-2*p)*(1-2*q) ∧ (1-2*p)*(1-2*q) < 1) :
    ∑ t, (combinedRow x b t)^2 * ksProxy |reflectedMean p q (x i t) (x j t)| ≤
      echoVariance ((1-2*p)*(1-2*q)) * m * rivalEnergy b + ε*(rivalNorm b)^2 := by
  let V := echoVariance ((1-2*p)*(1-2*q))
  have hv : 0 ≤ V := by unfold V; linarith [(echo_variance_bounds hu).1]
  have hd : 0 ≤ 1-V := sub_nonneg.mpr (echo_variance_bounds hu).2
  have hA := gram_quadratic (x:=x) hx.nonneg b hi (fun _ => 1) (m:ℝ)
    (fun k l _ _ => by simpa only [mul_one] using gram_entry hx k l)
  have hB := gram_quadratic (x:=x) hx.nonneg b hi
    (fun t => signRow x i t * signRow x j t) 0
    (fun k l hk hl => by simpa using hx.four i j k l hij hk hl)
  simp only [mul_one] at hA
  simp only [zero_mul,sub_zero] at hB
  have he (t) : (combinedRow x b t)^2 * ksProxy |reflectedMean p q (x i t) (x j t)| =
      V*(combinedRow x b t)^2 - (1-V)*((combinedRow x b t)^2 * (signRow x i t * signRow x j t)) := by
    rw [echo_variance_linear hu.1]
    unfold V signRow
    ring
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum]
  change V*_ - (1-V)*_ ≤ V*m*rivalEnergy b + ε*(rivalNorm b)^2
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hA).2 hv,
    mul_le_mul_of_nonneg_left (abs_le.mp hB).1 hd]

end
open Lean Elab Command in
run_cmd do
  for result in #[``echo_variance_linear,``prefix_variance,``echo_variance_bounds,
    ``echo_mean_linear] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

variable {m M : ℕ}

def scoreVector (x : Fin M → Word m) (s : ℝ) (z : Word m) : RivalVector M :=
  fun k => (∑ t, signRow x k t * bitSign (z t))/((m:ℝ)*s)

theorem prefix_score {m : ℕ} (hm : 0 < m) (x : Fin M → Word m)
    {s : ℝ} (hs : 0 < s) (z : Word m) (b : RivalVector M) (j : Fin M) :
    ∑ t, combinedRow x b t * bitSign (z t) =
      (m:ℝ)*s*((∑ k, b k*(scoreVector x s z k - if k=j then 1 else 0))+b j) := by
  have he (k) : m*s*(b k*scoreVector x s z k) = ∑ t, b k*signRow x k t*bitSign (z t) := by
    rw [scoreVector]
    simp only [mul_assoc,← Finset.mul_sum]
    field_simp
  simp only [mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,mul_one,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,sub_add_cancel,combinedRow,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => (he k).symm

theorem prefix_drift {x : Fin M → Word m} {ε : ℝ} (hx : FlatPrefix x ε)
    {i : Fin M} (j : Fin M) (b : RivalVector M) (hi : b i = 0)
    {p q : ℝ} (hu : 0 < (1-2*p)*(1-2*q)) :
    let s := (1-2*p)*(1-2*q)/2
    ∑ t, combinedRow x b t * reflectedMean p q (x i t) (x j t) ≤
      m*s*b j + 2*s*ε*rivalNorm b := by
  intro s
  have hs : 0 ≤ s := by unfold s; positivity
  have h₁ := (abs_le.mp (combined_entry hx b i)).2
  have h₂ := (abs_le.mp (combined_entry hx b j)).2
  rw [hi,mul_zero,sub_zero] at h₁
  have he (t) : combinedRow x b t * reflectedMean p q (x i t) (x j t) =
      s*(combinedRow x b t * signRow x i t) + s*(combinedRow x b t * signRow x j t) := by
    rw [echo_mean_linear]
    unfold s signRow
    ring
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left h₁ hs,mul_le_mul_of_nonneg_left h₂ hs]

theorem centered_score {x : Fin M → Word m} {ε : ℝ} (hx : FlatPrefix x ε)
    (hm : 0 < m) {i : Fin M} (j : Fin M) (b : RivalVector M) (hi : b i = 0)
    {p q : ℝ} (hu : 0 < (1-2*p)*(1-2*q)) (z : Word m)
    (h : rivalEnergy b ≤ ∑ k, b k * (scoreVector x ((1-2*p)*(1-2*q)/2) z k -
        if k = j then 1 else 0)) :
    let s := (1-2*p)*(1-2*q)/2
    m*s*rivalEnergy b - 2*s*ε*rivalNorm b ≤
      ∑ t, combinedRow x b t * (bitSign (z t) - reflectedMean p q (x i t) (x j t)) := by
  intro s
  have hs : 0 < s := by unfold s; positivity
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [prefix_score hm x hs z b j]
  have hp := prefix_drift hx j b hi hu
  dsimp only at hp
  unfold s at *
  linarith only [hp,mul_le_mul_of_nonneg_left h (show 0 ≤ m*((1-2*p)*(1-2*q)/2) by positivity)]

end
open Lean Elab Command in
run_cmd do
  for result in #[``prefix_score,``prefix_drift,``centered_score] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
