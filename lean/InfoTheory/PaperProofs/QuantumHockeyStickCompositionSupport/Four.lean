module
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.Five

@[expose] public section
/-! Heterogeneous classical padding via preservation of a single excess and a common tail. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Experiment

structure Budget where
  g : ℝ
  s : ℝ
  hg : 1 ≤ g
  hs : 0 < s
  hu : s ≤ 1

namespace Budget
def pair (h : Budget) := canonical h.g h.s
def weight (h : Budget) := h.g*h.s/(h.g+1)
theorem valid (h : Budget) : h.pair.Valid :=
  (rr_valid (lt_of_lt_of_le zero_lt_one h.hg)).flagged h.hs.le h.hu h.hs.le h.hu
theorem weight_pos (h : Budget) : 0 < h.weight :=
  div_pos (mul_pos (lt_of_lt_of_le zero_lt_one h.hg) h.hs)
    (add_pos (lt_of_lt_of_le zero_lt_one h.hg) zero_lt_one)
end Budget

structure Register where
  label : Type
  [fin : Fintype label]
  [dec : DecidableEq label]
  exp : Experiment label

attribute [instance] Register.fin Register.dec

def Register.extend (X : Register) (p : Budget) : Register :=
  ⟨_,p.pair.times X.exp⟩

def Register.pad (X : Register) : List Budget → Register
  | [] => X
  | p :: ps => (X.pad ps).extend p

def AtTail (X : Register) (g s t x : ℝ) : Prop :=
  X.exp.Valid ∧ X.exp.Score 1 t x ∧ ∀ u, g^2*t ≤ u → X.exp.Score 1 u (1-s)

variable {X Y : Register} {g s t x y : ℝ}

theorem step_value (p : Budget) (hv : X.exp.Valid) (ht : 0 ≤ t)
    (ha : X.exp.Score 1 t x) (hb : X.exp.Score 1 (p.g^2*t) y) :
    (X.extend p).exp.Score 1 (p.g*t) (1-p.s+p.s*((p.g*x+y)/(p.g+1))) := by
  have hg := lt_of_lt_of_le zero_lt_one p.hg
  have h1 : X.exp.Score (1*p.g) (p.g*t) (p.g*x) := by rw [one_mul]; exact ha.of_one hg.le
  have h2 : X.exp.Score 1 (p.g*t*p.g) y := by rw [show p.g*t*p.g=p.g^2*t by ring]; exact hb
  have h3 := (rr_step h1 h2 hg).scale p.hs.le
  rw [mul_one, ← one_mul p.s, show 1*p.s*(p.g*t) = p.g*t*(1*p.s) by ring] at h3
  change ((canonical p.g p.s).times X.exp).Score _ _ _
  have h4 : ((rr p.g).times X.exp).Score (1*p.s) (p.g*t*p.s)
      (p.s*((p.g*x+y)/(p.g+1))) := by simpa [mul_comm,mul_assoc,mul_left_comm] using h3
  have h5 := h4.times_flagged hv zero_le_one (mul_nonneg hg.le ht) p.hu p.hu
  rw [add_comm, ← one_mul (1-p.s)]
  exact h5

theorem AtTail.extend (h : AtTail X g s t x) (hg : 1 ≤ g) (ht : 0 < t)
    {p : Budget} (hp : g ≤ p.g) :
    AtTail (X.extend p) g (p.s*s) (p.g*t) (1-p.s+p.s*((p.g*x+(1-s))/(p.g+1))) := by
  have hp0 := lt_of_lt_of_le zero_lt_one p.hg
  have hg0 := lt_of_lt_of_le zero_lt_one hg
  refine ⟨p.valid.times h.1,step_value p h.1 ht.le h.2.1
    (h.2.2 _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg0.le hp 2) ht.le)),?_⟩
  intro u hu
  have hu' : g^2*t ≤ u/p.g := by
    rw [le_div_iff₀ hp0]
    linarith
  have hpos := lt_of_lt_of_le (by positivity : 0 < g^2*t) hu'
  have hq : g^2*t ≤ p.g^2*(u/p.g) :=
    hu'.trans (le_mul_of_one_le_left hpos.le (one_le_pow₀ p.hg))
  have hh := step_value p h.1 hpos.le (h.2.2 _ hu') (h.2.2 _ hq)
  rw [mul_div_cancel₀ _ hp0.ne'] at hh
  convert hh using 1
  field_simp
  ring

theorem pad_value (h : AtTail X g s t x) (j : AtTail Y g s t y) (hg : 1 ≤ g)
    (ht : 0 < t) (ps : List Budget) (hp : ∀ p ∈ ps, g ≤ p.g) :
    ∃ v, AtTail (Y.pad ps) g ((ps.map Budget.s).prod*s) ((ps.map Budget.g).prod*t) v ∧
      AtTail (X.pad ps) g ((ps.map Budget.s).prod*s) ((ps.map Budget.g).prod*t)
        (v+(ps.map Budget.weight).prod*(x-y)) := by
  induction ps with
  | nil => exact ⟨y, by simpa [Register.pad] using j, by simpa [Register.pad] using h⟩
  | cons p ps ih =>
    have hp' := hp p (by simp)
    obtain ⟨v,hv,hw⟩ := ih (fun q hq => hp q (by simp [hq]))
    have hpos : 0 < (ps.map Budget.g).prod*t := by
      apply mul_pos _ ht
      exact List.prod_pos (fun z hz => by
        obtain ⟨r,_,rfl⟩ := List.mem_map.mp hz
        exact lt_of_lt_of_le zero_lt_one r.hg)
    have hv' := hv.extend hg hpos hp'
    have hw' := hw.extend hg hpos hp'
    simp only [Register.pad,List.map_cons,List.prod_cons,mul_assoc]
    refine ⟨_,hv',?_⟩
    have h0 := lt_of_lt_of_le zero_lt_one p.hg
    convert hw' using 1
    unfold Budget.weight
    field_simp
    ring

theorem classical_tail {a b : ℝ} (hg : 1 ≤ g) (ha : 0 < a) (hau : a ≤ 1)
    (hb : 0 < b) (hbu : b ≤ 1) :
    AtTail ⟨_,(canonical g a).times (canonical g b)⟩ g (a*b) 1 (1-2*a*b/(g+1)) := by
  have hg0 := lt_of_lt_of_le zero_lt_one hg
  have hv := rr_valid hg0
  have hvb : (canonical g b).Valid := hv.flagged hb.le hbu hb.le hbu
  refine ⟨(hv.flagged ha.le hau ha.le hau).times hvb,?_,?_⟩
  · obtain ⟨h1,h2⟩ := rr_tail hg (by simp : 1*g ≤ g) zero_le_one
    have hrr := rr_match (s := 1) hv (by simpa using h1) (by simpa using h2) hg0
    have h3 : ((rr g).times (rr g)).Score (1*b) (1*b) (b*(1-2*1/(g+1))) :=
      by simpa using hrr.scale hb.le
    have h4 := (h3.times_flagged hv zero_le_one zero_le_one hbu hbu).comm
    have h5 := h4.scale ha.le
    rw [mul_one, ← one_mul a] at h5
    have h6 := h5.times_flagged hvb zero_le_one zero_le_one hau hau
    change ((canonical g a).times (canonical g b)).Score 1 1 _
    convert h6 using 1 <;> first | rfl | (field_simp; ring)
  · intro u hu
    rw [mul_one] at hu
    have hu0 : 0 < u := lt_of_lt_of_le (by positivity : 0 < g^2) hu
    have h1 : ((rr g).times (rr g)).Score 1 u 0 := by
      have ha1 : (rr g).Score (1*g) u 0 :=
        (rr_tail hg (by rw [one_mul]; nlinarith) (by positivity)).1
      have hb1 : (rr g).Score 1 (u*g) 0 :=
        (rr_tail hg (by nlinarith [mul_nonneg (by nlinarith : 0 ≤ u-1) hg0.le]) zero_le_one).1
      simpa using rr_step ha1 hb1 hg0
    have h3 : ((rr g).times (rr g)).Score (1*b) (u*b) 0 :=
      by simpa [mul_comm] using h1.scale hb.le
    have h4 := (h3.times_flagged hv zero_le_one hu0.le hbu hbu).comm
    have h5 : ((rr g).times (canonical g b)).Score (1*a) (u*a) (a*(1-b)) :=
      by simpa [canonical,mul_comm] using h4.scale ha.le
    have h6 := h5.times_flagged hvb zero_le_one hu0.le hau hau
    change ((canonical g a).times (canonical g b)).Score 1 u _
    convert h6 using 1 <;> first | rfl | ring

open Lean in
run_cmd do
  for n in #[``classical_tail, ``pad_value] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Universal separation with the exact attenuation factor of every extra register. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Experiment

variable {g s p q w z a b : ℝ}

theorem Family.five_padded (h : Family g s p q w z)
    (ha : 0 < a) (hau : a < 1) (hb : 0 < b) (hbu : b < 1)
    (hsep : 1-1/g < 1-s) (ps : List Budget) (hp : ∀ p ∈ ps, g ≤ p.g) :
    let X := five g s p q w z a
    let Y := five g s p q w z b
    let u := 1-a*(1-s)
    let v := 1-b*(1-s)
    let quantum : Register := ⟨_,X.swap.times Y.swap⟩
    let classical : Register := ⟨_,(canonical g u).times (canonical g v)⟩
    let t := (ps.map Budget.g).prod
    ∃ x y, Optimum (difference 2 s p q w z 1) x ∧
      (classical.pad ps).exp.Score 1 t y ∧
      (quantum.pad ps).exp.Score 1 t
        (y+(ps.map Budget.weight).prod*a*b*(x-classicalTwo g (1-s))) ∧
      y < y+(ps.map Budget.weight).prod*a*b*(x-classicalTwo g (1-s)) ∧
      1 ≤ t ∧ t < g^2*t := by
  intro X Y u v quantum classical t
  obtain ⟨x,hx,he⟩ := h.threshold
  have hs := h.hs
  have hu := h.hu
  have hu0 : 0 < u := by unfold u; nlinarith
  have hv0 : 0 < v := by unfold v; nlinarith
  have hu1 : u ≤ 1 := by unfold u; nlinarith
  have hv1 : v ≤ 1 := by unfold v; nlinarith
  have hc : AtTail classical g (u*v) 1 (1-2*u*v/(g+1)) :=
    classical_tail h.hg.le hu0 hu1 hv0 hv1
  have hq : AtTail quantum g (u*v) 1
      (1-2*u*v/(g+1)+a*b*(x-classicalTwo g (1-s))) := by
    refine ⟨(h.five_local ha.le hau.le).1.swap.times (h.five_local hb.le hbu.le).1.swap,
      ?_,?_⟩
    · convert (h.five_exact ha.le hau.le hb.le hbu.le hx).2 using 1
    · intro r hr
      rw [mul_one] at hr
      exact h.five_tail ha.le hau.le hb.le hbu.le hr
  obtain ⟨y,hc',hq'⟩ := pad_value hq hc h.hg.le zero_lt_one ps hp
  have hwt : 0 < (ps.map Budget.weight).prod :=
    List.prod_pos (fun _ hz => by obtain ⟨r,_,rfl⟩ := List.mem_map.mp hz; exact r.weight_pos)
  have ht : 1 ≤ t := List.one_le_prod (fun _ hz => by
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hz
    exact r.hg)
  have hpos := sub_pos.mpr (he.mpr hsep)
  refine ⟨x,y,hx,?_,?_,lt_add_of_pos_right _ (by positivity),ht,?_⟩
  · simpa only [mul_one] using hc'.2.1
  · simpa only [mul_one,add_sub_cancel_left,mul_assoc] using hq'.2.1
  · exact lt_mul_of_one_lt_left (lt_of_lt_of_le zero_lt_one ht) (by nlinarith [h.hg])

theorem five_parameter_choice {δ₁ δ₂ δ : ℝ} (hg : 1 < g)
    (h₁ : 0 < δ₁) (h₂ : 0 < δ₂) (h₁' : δ₁ < δ) (h₂' : δ₂ < δ) (hu : δ < 1)
    (hsep : 1-1/g < δ) :
    ∃ p q w z, Family g (1-δ) p q w z ∧
      let X := five g (1-δ) p q w z (δ₁/δ)
      let Y := five g (1-δ) p q w z (δ₂/δ)
      X.Valid ∧ Y.Valid ∧ X.Score 1 g δ₁ ∧ X.swap.Score 1 g δ₁ ∧
      Y.Score 1 g δ₂ ∧ Y.swap.Score 1 g δ₂ ∧
      ∀ (ps : List Budget), (∀ p ∈ ps, g ≤ p.g) →
        let quantum : Register := ⟨_,X.swap.times Y.swap⟩
        let classical : Register := ⟨_,(canonical g (1-δ₁)).times (canonical g (1-δ₂))⟩
        let t := (ps.map Budget.g).prod
        ∃ x y, (quantum.pad ps).exp.Score 1 t x ∧
          (classical.pad ps).exp.Score 1 t y ∧ y < x ∧ 1 ≤ t ∧ t < g^2*t := by
  have hd := h₁.trans h₁'
  have ha := div_pos h₁ hd
  have hb := div_pos h₂ hd
  have hau := (div_lt_one hd).mpr h₁'
  have hbu := (div_lt_one hd).mpr h₂'
  obtain ⟨p,q,w,z,h⟩ := family_exists hg (sub_pos.mpr hu) (by linarith : 1-δ < 1)
  have hx := h.five_local ha.le hau.le
  have hy := h.five_local hb.le hbu.le
  simp only [sub_sub_cancel,div_mul_cancel₀ _ hd.ne'] at hx hy
  refine ⟨p,q,w,z,h,hx.1,hy.1,hx.2.1,hx.2.2,hy.2.1,hy.2.2,?_⟩
  intro ps hp
  have hq := h.five_padded ha hau hb hbu (by simpa using hsep) ps hp
  obtain ⟨x,y,_,hc,hq',hl,ht,hu'⟩ := hq
  rw [sub_sub_cancel, div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne'] at hc
  exact ⟨_,_,hq',hc,hl,ht,hu'⟩

open Lean in
run_cmd do
  for n in #[``Family.five_padded, ``five_parameter_choice] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Exact exclusive-flag lift, with four local basis states. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment
open scoped Matrix MatrixOrder ComplexOrder

def corePair (p q w z : ℝ) : Experiment Bit :=
  ⟨lawDiag ![p,q], ket (amplitude ![w,z])⟩

def four (s p q w z a : ℝ) := (corePair p q w z).flagged a (a*s)

variable {g s p q w z a b t : ℝ}

theorem Family.core_valid (h : Family g s p q w z) : (corePair p q w z).Valid := by
  refine ⟨⟨PosSemidef.diagonal ?_,?_⟩,⟨ket_psd _,?_⟩⟩
  · intro i
    change (0 : ℂ) ≤ (![p,q] i : ℝ)
    exact_mod_cast (h.diag_pos i).le
  · rw [corePair,lawDiag,trace_diagonal,← Complex.ofReal_sum]
    simp [Fin.sum_univ_two,h.hpq]
  · rw [corePair,ket,trace_vecMulVec,dotProduct_comm]
    simp only [dotProduct,Pi.star_apply,amplitude_norm _ h.weight_pos,← Complex.ofReal_sum]
    simp [Fin.sum_univ_two,h.hwz]

theorem Family.core_forward (h : Family g s p q w z) :
    (corePair p q w z).Score 1 (g*s) (1-s) := by
  have hg : 0 < g := by linarith [h.hg]
  have ho := weighted_optimum h.diag_pos h.weight_pos (by simp [Fin.sum_univ_two,h.hpq])
    (by simp [Fin.sum_univ_two,h.hwz]) (mul_pos hg h.hs)
    (mul_pos (sub_pos.mpr h.hg) h.hs).le h.forward_root
  rw [show 1-g*s+(g-1)*s=1-s by ring] at ho
  simpa [Score,H,corePair,perturb] using ho

theorem Family.core_tail (h : Family g s p q w z) (ht : g ≤ t) :
    (corePair p q w z).Score t s (t-s) := by
  have hg : 0 < g := by linarith [h.hg]
  have ht0 := hg.trans_le ht
  have hh : resolvent ![p,q] ![w,z] 0 = 1/(s/g) := by
    simp [resolvent, Fin.sum_univ_two, h.hr]
  have ho := weighted_below h.diag_pos h.weight_pos (by simp [Fin.sum_univ_two,h.hpq])
    (by simp [Fin.sum_univ_two,h.hwz]) (div_pos h.hs hg)
    (div_le_div_of_nonneg_left h.hs.le hg ht) hh
  have hh' : (corePair p q w z).Score 1 (s/t) (1-s/t) := by
    simpa [Score,H,corePair,perturb] using ho
  have he := hh'.of_one ht0.le
  rwa [mul_sub t, mul_one,mul_div_cancel₀ _ ht0.ne'] at he

theorem Family.four_local (h : Family g s p q w z) (ha : 0 < a) (hu : a ≤ 1) :
    let X := four s p q w z a
    X.Valid ∧ X.Score 1 g (1-a*s) ∧ ∀ t, g ≤ t → X.swap.Score 1 t (1-a*s) := by
  intro X
  have hg : 0 < g := by linarith [h.hg]
  have has := mul_pos ha h.hs
  have has' := (mul_le_of_le_one_right ha.le h.hu.le).trans hu
  have hv : X.Valid := h.core_valid.flagged ha.le hu has.le has'
  refine ⟨hv,?_,?_⟩
  · have hf : (corePair p q w z).Score (1*a) (g*(a*s)) (a*(1-s)) := by
      rw [one_mul,mul_left_comm g]
      exact h.core_forward.of_one ha.le
    have he := hf.flagged zero_le_one hg.le hu has'
    rw [show 1-a*s = a*(1-s)+1*(1-a) by ring]
    exact he
  · intro t ht
    have hf : (corePair p q w z).Score (t*a) (1*(a*s)) (a*(t-s)) := by
      rw [one_mul,mul_comm t]
      exact (h.core_tail ht).scale ha.le
    have he := hf.flagged (hg.le.trans ht) zero_le_one hu has'
    rw [show 1-a*s = a*(t-s)+t*(1-a)-(t-1) by ring]
    exact he.reverse hv

theorem Family.core_square (h : Family g s p q w z) {x : ℝ}
    (hx : Optimum (perturb (words 2 p q) (words 2 w z) (t*s^2)) x) :
    ((corePair p q w z).times (corePair p q w z)).Score 1 (t*s^2) x := by
  apply Score.square
  simp only [corePair,tensor_law,tensor_ket 2 h.weight_pos]
  exact hx

theorem Family.four_square (h : Family g s p q w z) (ha : 0 < a) (hau : a ≤ 1)
    (hb : 0 < b) (hbu : b ≤ 1) (ht : 0 ≤ t) {x : ℝ}
    (hx : Optimum (perturb (words 2 p q) (words 2 w z) (t*s^2)) x) :
    ((four s p q w z a).times (four s p q w z b)).Score 1 t (1-a*b+a*b*x) := by
  have has := (mul_le_of_le_one_right ha.le h.hu.le).trans hau
  have hbs := (mul_le_of_le_one_right hb.le h.hu.le).trans hbu
  have h0 := h.core_square hx
  have h1 : ((corePair p q w z).times (corePair p q w z)).Score
      ((1*a)*b) ((t*(a*s))*(b*s)) (a*b*x) := by
    rw [one_mul,show t*(a*s)*(b*s) = a*b*(t*s^2) by ring]
    exact h0.of_one (mul_pos ha hb).le
  have h2 := h1.times_flagged h.core_valid (by positivity) (mul_nonneg ht (mul_pos ha h.hs).le)
    hbu hbs
  have h3 := h2.comm.times_flagged (h.four_local hb hbu).1 zero_le_one ht hau has
  rw [show 1-a*b+a*b*x = a*b*x+1*a*(1-b)+1*(1-a) by ring]
  exact h3

theorem Family.four_exact (h : Family g s p q w z) (ha : 0 < a) (hau : a ≤ 1)
    (hb : 0 < b) (hbu : b ≤ 1) :
    ∃ x, Optimum (difference 2 s p q w z 1) x ∧
      ((four s p q w z a).times (four s p q w z b)).Score 1 1
        (1-2*(a*s)*(b*s)/(g+1)+a*b*(x-classicalTwo g (1-s))) := by
  have hg0 : 0 < g := by linarith [h.hg]
  have ht : 1/g^2 < 1 := (div_lt_iff₀ (by positivity : 0 < g^2)).mpr (by nlinarith [h.hg])
  obtain ⟨c,⟨hc,hr,ho⟩,_⟩ := h.above 2 ht
  refine ⟨_,ho,?_⟩
  rw [← copies_resolvent,← words_resolvent] at hr
  have hw := weighted_optimum (words_pos 2 h.hp h.hq) (words_pos 2 h.hw h.hz)
    (words_sum 2 h.hpq) (words_sum 2 h.hwz) (by have := h.hs; positivity) hc.le hr
  rw [classical_formula h.hg h.hs h.hu]
  convert h.four_square ha hau hb hbu zero_le_one hw using 1
  field_simp
  ring

theorem Family.four_tail (h : Family g s p q w z) (ha : 0 < a) (hau : a ≤ 1)
    (hb : 0 < b) (hbu : b ≤ 1) (ht : g^2 ≤ t) :
    ((four s p q w z a).swap.times (four s p q w z b).swap).Score 1 t (1-(a*s)*(b*s)) := by
  have hg : 0 < g := by linarith [h.hg]
  have ht0 := lt_of_lt_of_le (pow_pos hg 2) ht
  have hs := h.hs
  have he : resolvent (words 2 p q) (words 2 w z) 0 = 1/(s^2/g^2) := by
    rw [words_resolvent, copies_zero, h.hr, div_pow, one_div, inv_div]
  have hle : (1/t)*s^2 ≤ s^2/g^2 := by
    rw [div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) ht
  have hw := weighted_below (words_pos 2 h.hp h.hq) (words_pos 2 h.hw h.hz)
    (words_sum 2 h.hpq) (words_sum 2 h.hwz) (by positivity) hle he
  have hh := h.four_square ha hau hb hbu (by positivity) hw
  have hv := (h.four_local ha hau).1.times (h.four_local hb hbu).1
  have hr := (hh.reverse hv).scale ht0.le
  rw [mul_one_div,div_self ht0.ne',mul_one] at hr
  rw [show 1-a*s*(b*s) = t*(1-a*b+a*b*(1-1/t*s^2)-(1-1/t)) by field_simp; ring]
  exact hr

open Lean in
run_cmd do
  for n in #[``Family.four_local, ``Family.four_exact, ``Family.four_tail] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end
