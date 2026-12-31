module
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.Witness
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
/-! The explicit rank-three separating projector on two qutrit registers. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix
open scoped Matrix MatrixOrder ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
theorem lift_projection {E : Matrix ι κ ℂ} (he : Eᴴ * E = 1) {P : Op κ} (hp : P*P = P) :
    (E*P*Eᴴ)*(E*P*Eᴴ) = E*P*Eᴴ ∧ (E*P*Eᴴ).trace = P.trace := by
  constructor
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (E*P) Eᴴ E, he,
      Matrix.mul_one, Matrix.mul_assoc E P P, hp]
  · rw [trace_mul_cycle, he, one_mul]

omit [DecidableEq ι] [DecidableEq κ] in
theorem lift_score (E : Matrix ι κ ℂ) (P : Op κ) (H : Op ι) :
    (E*P*Eᴴ * H).trace = (P * (Eᴴ * H * E)).trace := by
  rw [Matrix.mul_assoc (E*P) Eᴴ, Matrix.mul_assoc E P, trace_mul_comm E, Matrix.mul_assoc P]

theorem compressed_diff (k : ℕ) (s p q w z t : ℝ) (hw : ∀ i, 0 < ![w,z] i) :
    (tensor k emb)ᴴ * difference k s p q w z t * tensor k emb =
    perturb (words k p q) (words k w z) (t*s^k) := by
  rw [difference, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← tensor_star, ← tensor_mul, ← tensor_mul, ← tensor_mul, ← tensor_mul,
    emb_R, ← Matrix.mul_assoc embᴴ (emb * _) embᴴ, ← Matrix.mul_assoc embᴴ emb, emb_iso,
    Matrix.one_mul, Matrix.mul_assoc, emb_iso, Matrix.mul_one,
    Matrix.mul_assoc embᴴ (qS _ _ _), emb_S, ← Matrix.mul_assoc embᴴ emb, emb_iso,
    Matrix.one_mul, tensor_law, tensor_smul, tensor_ket k (by assumption), smul_smul,
    perturb, Complex.ofReal_mul, Complex.ofReal_pow]

def testTwo (p q w z c : ℝ) := testOp (words 2 p q) (words 2 w z) c
def witness (p q w z c : ℝ) := tensor 2 emb * testTwo p q w z c * (tensor 2 emb)ᴴ

variable {g s p q w z c : ℝ}

theorem Family.witness_rank (h : Family g s p q w z) (hc : 0 < c) :
    let T := witness p q w z c
    Effect T ∧ T*T = T ∧ T.rank = 3 := by
  intro T
  have he : (tensor 2 emb)ᴴ * tensor 2 emb = 1 := by
    rw [← tensor_star, ← tensor_mul, emb_iso, tensor_one]
  obtain ⟨heff,hproj,htrace⟩ := test_projection (words_pos 2 h.hp h.hq)
    (words_pos 2 h.hw h.hz) hc.le
  obtain ⟨h1,h2⟩ := lift_projection he hproj
  refine ⟨lift_effect he heff,h1,?_⟩
  have hr : (T.rank : ℂ) = 3 := by
    unfold T witness testTwo
    rw [← projection_rank h1, h2, htrace]
    norm_num [Fintype.card_fun]
  exact_mod_cast hr

theorem Family.witness_score (h : Family g s p q w z) (hc : 0 < c) :
    let r := binomialS 2 p q w z c
    (witness p q w z c * difference 2 s p q w z 1).trace.re =
      1-s^2+c + r*(s^2*r-1)/(-deriv (binomialS 2 p q w z) c) := by
  intro r
  have he : binomialS 2 p q w z = resolvent (words 2 p q) (words 2 w z) := by
    funext y
    rw [words_resolvent, copies_resolvent]
  have hd := words_pos 2 h.hp h.hq
  have hw := words_pos 2 h.hw h.hz
  rw [witness, lift_score, compressed_diff _ _ _ _ _ _ _ h.weight_pos, one_mul,
    testTwo, test_score hd hw (words_sum 2 h.hpq) (words_sum 2 h.hwz) hc.le, he,
    (resolvent_derivative hd hc.le).deriv, neg_neg]
  unfold r
  rw [he]

theorem Family.witness_gap (h : Family g s p q w z) (hδ : 1-1/g < 1-s) :
    let c := excessRoot g s
    let r := binomialS 2 p q w z c
    let T := witness p q w z c
    Effect T ∧ T*T = T ∧ T.rank = 3 ∧
      (T * difference 2 s p q w z 1).trace.re - classicalTwo g (1-s) =
        r*(s^2*r-1)/(-deriv (binomialS 2 p q w z) c) ∧
      classicalTwo g (1-s) < (T * difference 2 s p q w z 1).trace.re := by
  intro c r T
  have hg : 0 < g := by linarith [h.hg]
  have hs := h.hs
  have hc : 0 < c := div_pos (mul_pos (by positivity) (sub_pos.mpr h.hg)) (by positivity)
  obtain ⟨ha,hb,hr⟩ := h.witness_rank hc
  have hsc := h.witness_score hc
  have hx : classicalTwo g (1-s) = 1-s^2+c := classical_formula h.hg hs h.hu
  refine ⟨ha,hb,hr,?_,?_⟩
  · change (witness p q w z c * _).trace.re - _ = _
    rw [hsc, hx, add_sub_cancel_left]
  · have hj : 1/s^2 < r := h.sign.mpr hδ
    have hr0 : 0 < r := lt_trans (by positivity) hj
    have hpos : 0 < s^2*r-1 := by
      rw [sub_pos, mul_comm]
      exact (div_lt_iff₀ (by positivity : 0 < s^2)).mp hj
    have he : binomialS 2 p q w z = resolvent (words 2 p q) (words 2 w z) := by
      funext y
      rw [words_resolvent, copies_resolvent]
    have hd : 0 < -deriv (binomialS 2 p q w z) c := by
      rw [he, (resolvent_derivative (words_pos 2 h.hp h.hq) hc.le).deriv, neg_neg]
      exact second_pos (words_pos 2 h.hp h.hq) (words_pos 2 h.hw h.hz) hc.le
    change _ < (witness p q w z c * _).trace.re
    rw [hsc, hx]
    exact lt_add_of_pos_right _ (div_pos (mul_pos hr0 hpos) hd)

open Lean in
run_cmd do
  for n in #[``Family.witness_gap, ``Family.witness_score] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! A negative direction for the partial transpose of the complementary test. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix
open scoped Matrix MatrixOrder ComplexOrder

def pt {ι : Type} (H : Op (Fin 2 → ι)) : Op (Fin 2 → ι) :=
  of fun i j => H ![i 0,j 1] ![j 0,i 1]

theorem pt_herm {ι : Type} {H : Op (Fin 2 → ι)} (h : H.IsHermitian) :
    (pt H).IsHermitian := by
  ext i j
  exact h.apply _ _

abbrev Bit := Fin 2
abbrev Trit := Fin 2 ⊕ Unit
def sharedIdx (i : Bit × Bit) : Fin 2 → Trit := ![Sum.inl i.1, Sum.inl i.2]

theorem tensor_emb_apply (i : Fin 2 → Bit) (j : Fin 2 → Bit) :
    tensor 2 emb (Sum.inl ∘ i) j = if i = j then 1 else 0 := by
  simp only [tensor, of_apply, Function.comp_apply, emb, fromRows_apply_inl,
    Matrix.one_apply, Fintype.prod_boole, funext_iff]
  split <;> simp_all

theorem lifted_entry (P : Op (Fin 2 → Bit)) (i j : Fin 2 → Bit) :
    (tensor 2 emb * P * (tensor 2 emb)ᴴ) (Sum.inl ∘ i) (Sum.inl ∘ j) = P i j := by
  simp [Matrix.mul_apply, tensor_emb_apply]

theorem complement_entries (p q w z c : ℝ) (i j : Bit × Bit) :
    (pt (1-witness p q w z c)).submatrix sharedIdx sharedIdx i j =
    (second (words 2 p q) (words 2 w z) c : ℂ)⁻¹ *
      (secVec (words 2 p q) (words 2 w z) c ![i.1,j.2] *
        star (secVec (words 2 p q) (words 2 w z) c ![j.1,i.2])) := by
  have h (u v : Bit) :
      (![Sum.inl u, Sum.inl v] : Fin 2 → Trit) = Sum.inl ∘ ![u,v] := by
    funext a
    fin_cases a <;> rfl
  have h' (i j : Fin 2 → Bit) : (Sum.inl ∘ i : Fin 2 → Trit) = Sum.inl ∘ j ↔ i = j := by
    exact ⟨fun he => funext fun a => Sum.inl.inj (congrFun he a), by rintro rfl; rfl⟩
  simp only [submatrix_apply, pt, of_apply, sharedIdx, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  simp only [h, Matrix.sub_apply, witness, lifted_entry, testTwo, testOp,
    Matrix.one_apply, h', Matrix.smul_apply, smul_eq_mul, ket, vecMulVec_apply, Pi.star_apply]
  ring

def symCoeff (a b d : ℝ) (i j : Bit) : ℂ :=
  ↑((!![a,b;b,d] : Matrix Bit Bit ℝ) i j)

def negDir (a b d : ℝ) (i : Bit × Bit) : ℂ :=
  ↑((!![2*b,d-a;d-a,-2*b] : Matrix Bit Bit ℝ) i.1 i.2)

theorem neg_direction {a b d n : ℝ} (hb : 0 < b) (hn : 0 < n) (hdet : a*d < b^2)
    {H : Op (Bit × Bit)}
    (he : ∀ i j, H i j = (n : ℂ)⁻¹ *
      (symCoeff a b d i.1 j.2 * star (symCoeff a b d j.1 i.2))) :
    ¬H.PosSemidef := by
  intro hh
  have h := hh.dotProduct_mulVec_nonneg (negDir a b d)
  have ev : H *ᵥ negDir a b d = (((a*d-b^2)/n : ℝ) : ℂ) • negDir a b d := by
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;>
      simp [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, he, symCoeff,
        negDir, div_eq_mul_inv] <;> ring
  rw [ev, dotProduct_smul, smul_eq_mul] at h
  have hv : negDir a b d ≠ 0 := by
    intro h0
    have hh0 := congrFun h0 (0,0)
    simp [negDir, hb.ne'] at hh0
  have hs := dotProduct_star_self_pos_iff.mpr hv
  have hneg : (((a*d-b^2)/n : ℝ) : ℂ) < 0 := by
    exact_mod_cast div_neg_of_neg_of_pos (sub_neg.mpr hdet) hn
  have hp := (Complex.lt_def.mp hs).1
  have hm := (Complex.lt_def.mp hneg).1
  have hh' := (Complex.le_def.mp h).1
  simp only [Complex.zero_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hp hm hh'
  exact (not_lt.mpr hh') (mul_neg_of_neg_of_pos hm hp)

theorem secVec_entries {p q w z c : ℝ} (hw : 0 < w) (hz : 0 < z) (i j : Bit) :
    secVec (words 2 p q) (words 2 w z) c ![i,j] =
      symCoeff (w/(p^2+c)) (Real.sqrt (w*z)/(p*q+c)) (z/(q^2+c)) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [secVec, amplitude, words, Fin.prod_univ_two, symCoeff, ← sq,
      Real.sqrt_sq hw.le, Real.sqrt_sq hz.le, mul_comm z w, mul_comm q p]

theorem Family.negative_det {g s p q w z c : ℝ} (h : Family g s p q w z) (hc : 0 < c) :
    w/(p^2+c) * (z/(q^2+c)) < (Real.sqrt (w*z)/(p*q+c))^2 := by
  have hp := h.hp
  have hq := h.hq
  have hw := h.hw
  have hz := h.hz
  have hneq : p ≠ q := by
    intro he
    have hpq := h.hpq
    have hm := h.hm
    have hg := h.hg
    have hg0 : 0 < g+1 := by linarith
    rw [eq_div_iff hg0.ne'] at hm
    have hp' : p = 1/2 := by linarith
    rw [← he, hp'] at hm
    nlinarith [sq_nonneg (2*s-1)]
  have hd : w/(p^2+c) * (z/(q^2+c)) < (Real.sqrt (w*z)/(p*q+c))^2 := by
    rw [div_mul_div_comm, div_pow, Real.sq_sqrt (by positivity)]
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    nlinarith [mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr hneq))]
  exact hd

theorem Family.neg_pt {g s p q w z c : ℝ} (h : Family g s p q w z) (hc : 0 < c) :
    ¬(pt (1-witness p q w z c)).PosSemidef := by
  have hp := h.hp
  have hq := h.hq
  have hw := h.hw
  have hz := h.hz
  have hd := h.negative_det hc
  intro ht
  apply neg_direction (by positivity : 0 < Real.sqrt (w*z)/(p*q+c))
    (second_pos (words_pos 2 hp hq) (words_pos 2 hw hz) hc.le) hd _ (ht.submatrix sharedIdx)
  intro i j
  rw [complement_entries, secVec_entries hw hz, secVec_entries hw hz]

theorem Family.negative_eigenvalue {g s p q w z c : ℝ} (h : Family g s p q w z)
    (hc : 0 < c) :
    ∃ hH : (pt (1-witness p q w z c)).IsHermitian, ∃ i, hH.eigenvalues i < 0 := by
  have hH := pt_herm (h.witness_rank hc).1.2.isHermitian
  refine ⟨hH, ?_⟩
  by_contra! hn
  exact h.neg_pt hc (hH.posSemidef_iff_eigenvalues_nonneg.mpr hn)

open Lean in
run_cmd do
  for n in #[``Family.negative_eigenvalue, ``neg_direction] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Support ranks of the local states, and Schmidt rank of the discarded vector. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix
open scoped Matrix MatrixOrder ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem rank_two_of_projection {A P B : Op ι} (hp : A*P = A) (hb : B*A = P)
    (htrace : P.trace = 2) : A.rank = 2 := by
  have hpp : P*P = P := by
    calc
      _ = (B*A)*P := by rw [hb]
      _ = _ := by rw [Matrix.mul_assoc,hp,hb]
  have he : P.rank = 2 := by
    rw [projection_rank hpp] at htrace
    exact_mod_cast htrace
  apply le_antisymm
  · have h := rank_mul_le_right A P
    rwa [hp,he] at h
  · have h := rank_mul_le_right B A
    rwa [hb,he] at h

omit [DecidableEq ι] [DecidableEq κ] in
theorem join_mul (A B : Op ι) (C D : Op κ) :
    joinOp A C * joinOp B D = joinOp (A*B) (C*D) := by
  simp [joinOp, fromBlocks_multiply]

variable {g s p q w z c : ℝ}

theorem Family.rank_R (h : Family g s p q w z) : (qR p q).rank = 2 := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast h.hp.ne'
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast h.hq.ne'
  apply rank_two_of_projection (P := joinOp (1 : Op Bit) (0 : Op Unit))
    (B := joinOp (diagonal ![(p : ℂ)⁻¹,(q : ℂ)⁻¹]) 0)
  · simp [qR,join_mul]
  · rw [qR, join_mul, Matrix.zero_mul, lawDiag, diagonal_mul_diagonal]
    congr 1
    rw [← diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [hp,hq]
  · norm_num [join_trace]

theorem Family.rank_S (h : Family g s p q w z) : (qS s w z).rank = 2 := by
  let ψ := amplitude ![w,z]
  have hn : star ψ ⬝ᵥ ψ = 1 := by
    simp only [ψ, dotProduct, Pi.star_apply, amplitude_norm _ h.weight_pos,
      ← Complex.ofReal_sum]
    simp [Fin.sum_univ_two, h.hwz]
  have he : ket ψ * ket ψ = ket ψ := by
    rw [ket, vecMulVec_mul_vecMulVec, hn, one_smul]
  have hs : (s : ℂ) ≠ 0 := by exact_mod_cast h.hs.ne'
  have hd : ((1-s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr h.hu).ne'
  apply rank_two_of_projection (P := joinOp (ket ψ) (1 : Op Unit))
    (B := joinOp ((s : ℂ)⁻¹ • ket ψ) (((1-s : ℝ) : ℂ)⁻¹ • (1 : Op Unit)))
  · rw [qS, join_mul, mul_one, smul_mul_assoc, he]
  · rw [qS, join_mul, smul_mul_assoc, mul_smul_comm, he, smul_smul, inv_mul_cancel₀ hs,
      one_smul, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, inv_mul_cancel₀ hd, one_smul]
  · rw [join_trace, ket, trace_vecMulVec, dotProduct_comm, hn]
    norm_num

def coeff (p q w z c : ℝ) : Op Bit :=
  of fun i j => secVec (words 2 p q) (words 2 w z) c ![i,j]

theorem Family.schmidt_two (h : Family g s p q w z) (hc : 0 < c) :
    (coeff p q w z c).rank = 2 := by
  have hw := h.hw
  have hz := h.hz
  have hd := h.negative_det hc
  have hdet : (coeff p q w z c).det ≠ 0 := by
    rw [det_fin_two]
    simp only [coeff, of_apply, secVec_entries hw hz, symCoeff, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact_mod_cast (sub_neg.mpr (by simpa only [sq] using hd :
      w/(p^2+c) * (z/(q^2+c)) < Real.sqrt (w*z)/(p*q+c) * (Real.sqrt (w*z)/(p*q+c)))).ne
  simpa using rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))

open Lean in
run_cmd do
  for n in #[``Family.rank_R, ``Family.rank_S, ``Family.schmidt_two] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Exact bivariate identity, canonical parameters and the printed rational specialization. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix
open scoped Matrix MatrixOrder ComplexOrder

variable {g s p q w z : ℝ}

theorem Family.factor (h : Family g s p q w z) :
    let m := p*q
    let c := excessRoot g s
    binomialS 2 p q w z c - 1/s^2 =
      s^3*(g-1)^2*(g*(1-s)-g+1) / ((g+1)^3*(m+c)*((m+c)^2+c*(1-4*m))) := by
  intro m c
  have hp := h.hp
  have hq := h.hq
  have hs := h.hs
  have hg : 0 < g := by linarith [h.hg]
  have hc : 0 < c := div_pos (mul_pos (by positivity) (sub_pos.mpr h.hg)) (by positivity)
  have hd : 0 < (m+c)^2+c*(1-4*m) := by
    have h0 : 0 ≤ 1-4*m := by unfold m; nlinarith [h.hpq, sq_nonneg (p-q)]
    have hm : 0 < m := mul_pos hp hq
    positivity
  have hmc : 0 < m+c := add_pos (mul_pos hp hq) hc
  rw [two_rational hp hq hc h.hpq h.hwz, h.ha]
  let a := g*(1-s)/(g+1)
  let N := a^2*m+c*(a*(2-a)-m)+c^2
  let D := (m+c)*((m+c)^2+c*(1-4*m))
  have hD : 0 < D := mul_pos hmc hd
  have he : (N*s^2-D)*(g+1)^3 = s^2*(s^3*(g-1)^2*(g*(1-s)-g+1)) := by
    unfold N D a m c excessRoot
    rw [h.hm]
    field_simp
    ring
  rw [mul_assoc ((g+1)^3) (m+c)]
  change N/D - 1/s^2 = _ / ((g+1)^3*D)
  rw [div_sub_div N 1 hD.ne' (by positivity), mul_one,
    div_eq_div_iff (mul_pos hD (by positivity)).ne' (mul_pos (by positivity) hD).ne']
  rw [← mul_assoc, he]
  ring

theorem canonical_family (hg : 1 < g) (hs : 0 < s) (hu : s < 1) :
    let m := (1-s)*s/(g+1)
    let a := g*(1-s)/(g+1)
    let p := (1+Real.sqrt (1-4*m))/2
    let q := 1-p
    Family g s p q ((p-a)/(p-q)) ((a-q)/(p-q)) := by
  intro m a p q
  have h := parameters hg (by linarith : 0 < 1-s) (by linarith)
  simp only [sub_sub_cancel] at h
  obtain ⟨hq,hqa,hap,_,hw,_,hz,_,hwz,hm,ha,hr⟩ := h
  refine ⟨hg,hs,hu,?_,hq,hw,hz,by unfold q; ring,hwz,?_,ha,hr⟩
  · exact lt_trans hq (lt_trans hqa hap)
  · rw [mul_comm s]
    exact hm

theorem benchmark_family : Family (9/7) (1/2) (7/8) (1/8) (19/24) (5/24) := by
  constructor <;> norm_num

theorem derivative_two (p q w z c : ℝ) (hp : 0 < p) (hq : 0 < q) (hc : 0 < c) :
    -deriv (binomialS 2 p q w z) c = secularMoment 2 p q w z c := by
  have he : binomialS 2 p q w z = resolvent (words 2 p q) (words 2 w z) := by
    funext y
    rw [words_resolvent, copies_resolvent]
  rw [he, (resolvent_derivative (words_pos 2 hp hq) hc.le).deriv, neg_neg]
  unfold second
  rw [← Equiv.sum_comp (finTwoArrowEquiv Bit).symm]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, words, Fin.prod_univ_two,
    finTwoArrowEquiv, secularMoment, mul_comm q p]
  ring

theorem benchmark_score :
    (witness (7/8) (1/8) (19/24) (5/24) (1/32) *
      difference 2 (1/2) (7/8) (1/8) (19/24) (5/24) 1).trace.re =
      3471535/4434624 := by
  have hc : (0 : ℝ) < 1/32 := by norm_num
  rw [benchmark_family.witness_score hc, derivative_two _ _ _ _ _ (by norm_num)
    (by norm_num) hc, binomial_two]
  norm_num [secularMoment]

open Lean in
run_cmd do
  for n in #[``Family.factor, ``canonical_family, ``benchmark_family, ``benchmark_score] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end
