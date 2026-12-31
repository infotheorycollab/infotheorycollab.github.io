module
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.Channel

@[expose] public section
/-! Exact pure-private upper pair and its positive randomized-response operators. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] {R S X Y V : Op ι} {g : ℝ}

def tilde (g : ℝ) (R X Y : Op ι) :=
  R + ((g : ℂ)^2-1)⁻¹ • (X + (g : ℂ) • Y)

def response (g : ℝ) (A B : Op ι) :=
  ((g : ℂ)-1)⁻¹ • ((g : ℂ) • A - B)

omit [Fintype ι] in
theorem tilde_mono (hg : 1 < g) (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    (tilde g R X Y - R).PosSemidef := by
  have hp : (0 : ℂ) ≤ (g : ℂ)^2-1 := by exact_mod_cast (show 0 ≤ g^2-1 by nlinarith)
  have hg0 : (0 : ℂ) ≤ g := by exact_mod_cast (show 0 ≤ g by linarith)
  rw [tilde,add_sub_cancel_left]
  exact (hx.add (hy.smul hg0)).smul (inv_nonneg.mpr hp)

theorem tilde_priv (hg : 1 < g) (hy : Split (S-(g : ℂ) • R) Y V) :
    (g : ℂ) • tilde g R X Y - tilde g S Y X = V := by
  have hn : (g : ℂ)^2-1 ≠ 0 := by exact_mod_cast (show g^2-1 ≠ 0 by nlinarith)
  apply smul_right_injective _ hn
  dsimp only
  unfold tilde
  rw [smul_sub,smul_comm _ (g : ℂ),smul_add,smul_add _ S,smul_inv_smul₀ hn,smul_inv_smul₀ hn]
  calc
    _ = ((g : ℂ)^2-1) • (Y - (S-(g : ℂ) • R)) := by module
    _ = _ := by rw [hy.sub,sub_sub_cancel]

theorem tilde_response (hg : 1 < g) (hr : State R) (hs : State S)
    (hy : Split (S-(g : ℂ) • R) Y V) (X : Op ι) :
    (response g (tilde g R X Y) (tilde g S Y X)).PosSemidef ∧
    (response g (tilde g R X Y) (tilde g S Y X)).trace.re = 1+Y.trace.re/(g-1) := by
  have hn : (g : ℂ)-1 ≠ 0 := by exact_mod_cast (sub_pos.mpr hg).ne'
  have hp : (0 : ℂ) ≤ (g : ℂ)-1 := by exact_mod_cast (sub_pos.mpr hg).le
  rw [response,tilde_priv hg hy]
  refine ⟨hy.hy.smul (inv_nonneg.mpr hp),?_⟩
  have he := congrArg Matrix.trace hy.sub
  rw [trace_sub,trace_sub,trace_smul,hr.2,hs.2,smul_eq_mul,mul_one] at he
  have he' : V.trace = Y.trace - (1-(g : ℂ)) := by rw [he,sub_sub_cancel]
  have heq : (((g : ℂ)-1)⁻¹ • V).trace = ((1+Y.trace.re/(g-1) : ℝ) : ℂ) := by
    rw [trace_smul,smul_eq_mul,he',Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_sub,
      Complex.ofReal_one,trace_ofReal hy.hx]
    field_simp
    ring
  rw [heq,Complex.ofReal_re]

omit [Fintype ι] in
theorem reconstruct (hg : 1 < g) (A B : Op ι) :
    A = (high g : ℂ) • response g A B + (low g : ℂ) • response g B A := by
  have hn : (g : ℂ)-1 ≠ 0 := by exact_mod_cast (sub_pos.mpr hg).ne'
  have hm : (g : ℂ)+1 ≠ 0 := by exact_mod_cast (show g+1 ≠ 0 by linarith)
  apply smul_right_injective _ hm
  simp only [high,low,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one,smul_add,
    smul_smul,mul_div_cancel₀ _ hm]
  apply smul_right_injective _ hn
  dsimp only
  unfold response
  rw [smul_add,smul_comm _ (g : ℂ),smul_inv_smul₀ hn,one_smul,smul_inv_smul₀ hn]
  module

open Lean in
run_cmd do
  for n in #[``tilde_mono, ``tilde_priv, ``tilde_response, ``reconstruct] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Weighted one-copy dominance, including the zero-prior endpoints. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

def classical (g δ a b : ℝ) := ∑ i, max (a * canon g δ i - b * canon g δ i.rev) 0

theorem classical_nonneg (g δ a b : ℝ) : 0 ≤ classical g δ a b :=
  Finset.sum_nonneg (fun _ _ => le_max_right _ _)

theorem weighted_bound {a b g δ u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 1 < g)
    (hu : u ≤ 1) (hv : 0 ≤ v) (hf : u-g*v ≤ δ) (hr : (1-v)-g*(1-u) ≤ δ) :
    a*u-b*v ≤ classical g δ a b := by
  let c := (1-δ)/(1+g)
  have hc : c*(1+g) = 1-δ := div_mul_cancel₀ _ (by linarith)
  have h1 : a*δ ≤ classical g δ a b := by
    unfold classical
    rw [Fin.sum_univ_four]
    change a*δ ≤ max (a*δ-b*0) 0 + max (a*(g*c)-b*c) 0 +
      max (a*c-b*(g*c)) 0 + max (a*0-b*δ) 0
    simp only [mul_zero,sub_zero]
    exact (((le_max_left _ _).trans (le_add_of_nonneg_right (le_max_right _ _))).trans
      (le_add_of_nonneg_right (le_max_right _ _))).trans (le_add_of_nonneg_right (le_max_right _ _))
  by_cases h : a*g ≤ b
  · exact le_trans (by linarith [mul_le_mul_of_nonneg_left hf ha,
      mul_le_mul_of_nonneg_right h hv] : a*u-b*v ≤ a*δ) h1
  have h2 : a*δ+(a*(g*c)-b*c)+max (a*c-b*(g*c)) 0 ≤ classical g δ a b := by
    unfold classical
    rw [Fin.sum_univ_four]
    change _ ≤ max (a*δ-b*0) 0 + max (a*(g*c)-b*c) 0 +
      max (a*c-b*(g*c)) 0 + max (a*0-b*δ) 0
    simp only [mul_zero,sub_zero]
    exact le_trans (add_le_add (add_le_add (le_max_left _ _) (le_max_left _ _)) le_rfl)
      (le_add_of_nonneg_right (le_max_right _ _))
  apply le_trans _ h2
  by_cases h' : b*g ≤ a
  · have h3 := le_max_left (a*c-b*(g*c)) 0
    linarith [mul_le_mul_of_nonneg_left hr hb, mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr hu),
      congrArg (a*·) hc, congrArg (b*·) hc]
  have h3 := le_max_right (a*c-b*(g*c)) 0
  have hh : a*u-b*v ≤ a*δ+(a*(g*c)-b*c) := by
    apply le_of_mul_le_mul_left _ (show 0 < g^2-1 by nlinarith)
    linarith only [mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr (le_of_not_ge h')),
      mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr (le_of_not_ge h)),
      congrArg ((a*g-b)*(g-1)*·) hc]
  exact hh.trans (le_add_of_nonneg_right h3)

open Lean in
run_cmd do
  for n in #[``weighted_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Uniform trace bounds for preparations of the lifted pair. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Experiment ι} {g δ : ℝ}

def coin (g : ℝ) : Fin 2 → ℝ := ![high g,low g]

def mass (g δ : ℝ) := 1+δ/(g-1)

def Upper (X : Experiment ι) (g δ : ℝ) (K : Fin 2 → Op ι) : Prop :=
  (∀ i, (K i).PosSemidef ∧ (K i).trace.re ≤ mass g δ) ∧
  (prepare K (coin g)-X.r).PosSemidef ∧
  (prepare K (fun i => coin g i.rev)-X.s).PosSemidef

theorem upper_exists (h : Admissible X g δ) (hg : 1 < g) : ∃ K, Upper X g δ K := by
  obtain ⟨A,B,_,ha,_,_,_,_,hf⟩ := jordan (diff_herm h.1 g)
  obtain ⟨C,D,_,hc,_,_,_,_,hr⟩ := jordan (diff_herm h.1.swap g)
  let R := tilde g X.r A C
  let S := tilde g X.s C A
  let K : Fin 2 → Op ι := ![response g R S,response g S R]
  have h₁ := tilde_response hg h.1.1 h.1.2 hc A
  have h₂ := tilde_response hg h.1.2 h.1.1 ha C
  have h₃ : C.trace.re ≤ δ := by
    obtain ⟨T,ht,he⟩ := hr.2
    exact he.symm.trans_le (h.2.2 T ht)
  have h₄ : A.trace.re ≤ δ := by
    obtain ⟨T,ht,he⟩ := hf.2
    exact he.symm.trans_le (h.2.1 T ht)
  refine ⟨K,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact ⟨h₁.1,h₁.2.trans_le (add_le_add le_rfl (div_le_div_of_nonneg_right h₃
        (sub_pos.mpr hg).le))⟩
    · exact ⟨h₂.1,h₂.2.trans_le (add_le_add le_rfl (div_le_div_of_nonneg_right h₄
        (sub_pos.mpr hg).le))⟩
  · rw [prepare,Fin.sum_univ_two]
    change ((high g : ℂ) • response g R S + (low g : ℂ) • response g S R - X.r).PosSemidef
    rw [← reconstruct hg R S]
    exact tilde_mono hg ha.hx hc.hx
  · rw [prepare,Fin.sum_univ_two,add_comm]
    change ((high g : ℂ) • response g S R + (low g : ℂ) • response g R S - X.s).PosSemidef
    rw [← reconstruct hg S R]
    exact tilde_mono hg hc.hx ha.hx

theorem coin_prob (hg : 1 < g) :
    (∀ i, 0 ≤ coin g i) ∧ ∑ i, coin g i = 1 ∧ ∑ i : Fin 2, coin g i.rev = 1 := by
  have h0 : 0 < g := by linarith
  have he : high g + low g = 1 := by unfold high low; field_simp
  refine ⟨?_,by rw [Fin.sum_univ_two]; exact he,by rw [Fin.sum_univ_two,add_comm]; exact he⟩
  intro i
  fin_cases i
  · change 0 ≤ high g
    unfold high
    positivity
  · change 0 ≤ low g
    unfold low
    positivity

omit [DecidableEq ι] in
theorem psd_trace {A : Op ι} (ha : A.PosSemidef) : 0 ≤ A.trace.re :=
  (Complex.le_def.mp ha.trace_nonneg).1

omit [DecidableEq ι] in
theorem prepare_mass {β : Type} [Fintype β] {K : β → Op ι} {m : ℝ}
    (hk : ∀ i, (K i).trace.re ≤ m) {p : β → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    (prepare K p).trace.re ≤ m := by
  simp only [prepare,trace_sum,Complex.re_sum,trace_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hk i) (hp i)).trans
    (by rw [← Finset.sum_mul,hs,one_mul])

open Lean in
run_cmd do
  for n in #[``upper_exists, ``coin_prob, ``prepare_mass] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! A positive side register can contribute at most its trace times the classical value. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {X : Experiment ι} {g δ a b M : ℝ}

theorem psd_bound {T A : Op ι} (ht : Effect T) (ha : A.PosSemidef) :
    (T*A).trace.re ≤ A.trace.re := by
  have h := positivePairing ht.2 ha
  rw [sub_mul,one_mul,trace_sub,Complex.sub_re] at h
  exact sub_nonneg.mp h

omit [DecidableEq ι] in
theorem herm_H (hv : X.Valid) (a b : ℝ) : (X.H a b).IsHermitian := by
  simp only [Matrix.IsHermitian,H,conjTranspose_sub,conjTranspose_smul,
    show X.rᴴ = X.r from hv.1.1.isHermitian,show X.sᴴ = X.s from hv.2.1.isHermitian]
  simp

theorem classical_upper (h : Admissible X g δ) (hg : 1 < g)
    (ha : 0 ≤ a) (hb : 0 ≤ b) {T : Op ι} (ht : Effect T) :
    (T*X.H a b).trace.re ≤ classical g δ a b := by
  have hf : (T*diff X g).trace.re ≤ δ := h.2.1 T ht
  have hr : ((1-T)*diff X.swap g).trace.re ≤ δ := h.2.2 _ (complement ht)
  rw [diff_value] at hf
  rw [reverse_value h.1] at hr
  simp only [H,mul_sub,mul_smul_comm,trace_sub,trace_smul,smul_eq_mul,Complex.sub_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact weighted_bound ha hb hg (test_bounds ht h.1.1).2 (test_bounds ht h.1.2).1 hf hr

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem kron_sub (A : Op κ) (B C : Op ι) : A ⊗ₖ (B-C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext i j
  simp [mul_sub]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem sub_kron (A B : Op κ) (C : Op ι) : (A-B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext i j
  simp [sub_mul]

theorem side_upper (h : Admissible X g δ) (hg : 1 < g) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {A : Op κ} (hs : A.PosSemidef) (hm : A.trace.re ≤ M)
    {T : Op (κ × ι)} (ht : Effect T) :
    (T*(A ⊗ₖ X.H a b)).trace.re ≤ M * classical g δ a b := by
  obtain ⟨U,V,_,hsplit,_,_,_,_,ho⟩ := jordan (herm_H h.1 a b)
  have hu : U.trace.re ≤ classical g δ a b := by
    obtain ⟨P,hp,he⟩ := ho.2
    exact he.symm.trans_le (classical_upper h hg ha hb hp)
  rw [hsplit.sub,kron_sub,mul_sub,trace_sub,Complex.sub_re]
  apply le_trans (sub_le_self _ (positivePairing ht.1 (hs.kronecker hsplit.hy)))
  apply le_trans (psd_bound ht (hs.kronecker hsplit.hx))
  rw [trace_kronecker,← trace_ofReal hs,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  exact mul_le_mul hm hu (psd_trace hsplit.hx) ((psd_trace hs).trans hm)

open Lean in
run_cmd do
  for n in #[``classical_upper, ``side_upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! An arbitrary family of positive preparations dominating the side experiment. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {ι κ β : Type} [Fintype ι] [Fintype κ] [Fintype β] [DecidableEq ι] [DecidableEq κ]
  {X : Experiment ι} {g δ t M : ℝ} {K : β → Op κ} {p q : β → ℝ}

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem expand_side (K : β → Op κ) (p q : β → ℝ) (X : Experiment ι) (t : ℝ) :
    (prepare K p ⊗ₖ X.r - (t : ℂ) • (prepare K q ⊗ₖ X.s)) =
      ∑ i, K i ⊗ₖ X.H (p i) (t*q i) := by
  ext a b
  simp only [prepare,H,Matrix.sum_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    kroneckerMap_apply,Complex.ofReal_mul,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem upper_penalty (h : Admissible X g δ) (hg : 1 < g) (ht : 0 ≤ t)
    (hk : ∀ i, (K i).PosSemidef ∧ (K i).trace.re ≤ M)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    {R S : Op κ} (hr : (prepare K p-R).PosSemidef)
    (hs' : (prepare K q-S).PosSemidef) (hs0 : S.trace = 1)
    {T : Op (κ × ι)} (hT : Effect T) :
    (T*(R ⊗ₖ X.r - (t : ℂ) • (S ⊗ₖ X.s))).trace.re ≤
      M * (∑ i, classical g δ (p i) (t*q i)) + (M-1)*t := by
  have h1 := positivePairing hT.1 (hr.kronecker h.1.1.1)
  rw [sub_kron,mul_sub,trace_sub,Complex.sub_re] at h1
  have h2 := psd_bound hT (hs'.kronecker h.1.2.1)
  rw [trace_kronecker,h.1.2.2,mul_one,trace_sub,hs0,Complex.sub_re,Complex.one_re,
    sub_kron,mul_sub,trace_sub,Complex.sub_re] at h2
  have h3 := prepare_mass (fun i => (hk i).2) hq hs
  have h4 : (T*(prepare K p ⊗ₖ X.r - (t : ℂ) • (prepare K q ⊗ₖ X.s))).trace.re ≤
      M * (∑ i, classical g δ (p i) (t*q i)) := by
    rw [expand_side,Matrix.mul_sum,trace_sum,Complex.re_sum,Finset.mul_sum]
    exact sum_le_sum fun i _ => side_upper h hg (hp i) (mul_nonneg ht (hq i))
      (hk i).1 (hk i).2 hT
  simp only [mul_sub,mul_smul_comm,trace_sub,trace_smul,smul_eq_mul,Complex.sub_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h4 ⊢
  linarith [mul_le_mul_of_nonneg_left h2 ht,mul_le_mul_of_nonneg_left h3 ht]

open Lean in
run_cmd do
  for n in #[``upper_penalty] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Dimension-independent bound with one distinguished coordinate and arbitrary remaining dimensions. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  {κ : α → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  {X : Experiment ι} {g δ t : ℝ} {Y : ∀ i, Experiment (κ i)} {G Δ : α → ℝ}

def mixedCurve (g δ t : ℝ) (G : α → ℝ) :=
  ∑ v : α → Fin 2, classical g δ (∏ i, coin (G i) (v i)) (t * ∏ i, coin (G i) (v i).rev)

def overhead (G Δ : α → ℝ) := ∏ i, mass (G i) (Δ i)

omit [∀ i, DecidableEq (κ i)] in
theorem many_mass {A : ∀ i, Op (κ i)} {m : α → ℝ}
    (ha : ∀ i, (A i).PosSemidef ∧ (A i).trace.re ≤ m i) :
    (many A).trace.re ≤ ∏ i, m i := by
  have he : (many A).trace = ((∏ i, (A i).trace.re : ℝ) : ℂ) := by
    rw [many_trace,Complex.ofReal_prod]
    exact prod_congr rfl fun i _ => (trace_ofReal (ha i).1).symm
  rw [he,Complex.ofReal_re]
  exact prod_le_prod₀ (fun i _ => psd_trace (ha i).1) (fun i _ => (ha i).2)

set_option maxHeartbeats 800000 in
theorem dimension_independent (h : Admissible X g δ) (hg : 1 < g) (ht : 0 ≤ t)
    (hy : ∀ i, Admissible (Y i) (G i) (Δ i)) (hG : ∀ i, 1 < G i)
    {T : Op ((∀ i, κ i) × ι)} (hT : Effect T) :
    (T*(many (fun i => (Y i).r) ⊗ₖ X.r - (t : ℂ) • (many (fun i => (Y i).s) ⊗ₖ X.s))).trace.re ≤
    mixedCurve g δ t G + (overhead G Δ - 1) * (mixedCurve g δ t G + t) := by
  choose K hk using fun i => upper_exists (hy i) (hG i)
  let L (v : α → Fin 2) := many (fun i => K i (v i))
  have hL (v : α → Fin 2) : (L v).PosSemidef ∧ (L v).trace.re ≤ overhead G Δ :=
    ⟨many_psd (fun i => ((hk i).1 (v i)).1),many_mass (fun i => (hk i).1 (v i))⟩
  let p (v : α → Fin 2) := ∏ i, coin (G i) (v i)
  let q (v : α → Fin 2) := ∏ i, coin (G i) (v i).rev
  have hp (v : α → Fin 2) : 0 ≤ p v := prod_nonneg (fun i _ => (coin_prob (hG i)).1 _)
  have hq (v : α → Fin 2) : 0 ≤ q v := prod_nonneg (fun i _ => (coin_prob (hG i)).1 _)
  have hs : ∑ v, q v = 1 := by
    unfold q
    rw [← Fintype.prod_sum (κ := fun _ : α => Fin 2) (fun i j => coin (G i) j.rev)]
    exact prod_eq_one fun i _ => (coin_prob (hG i)).2.2
  have hr := many_mono (fun i => (hy i).1.1.1) (fun i => (hk i).2.1)
  have hs' := many_mono (fun i => (hy i).1.2.1) (fun i => (hk i).2.2)
  rw [many_prepare K (fun i => coin (G i))] at hr
  rw [many_prepare K (fun i j => coin (G i) j.rev)] at hs'
  have hu := upper_penalty h hg ht hL hp hq hs hr hs'
    (many_state (fun i => (hy i).1.2)).2 hT
  apply le_trans hu
  change overhead G Δ * mixedCurve g δ t G + (overhead G Δ-1)*t ≤ _
  exact le_of_eq (by ring)

open Lean in
run_cmd do
  for n in #[``dimension_independent] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end
