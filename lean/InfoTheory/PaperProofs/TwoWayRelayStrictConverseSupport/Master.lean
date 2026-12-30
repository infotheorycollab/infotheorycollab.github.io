import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Arm
import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Model
import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Strict

/-! The master inequality. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse


namespace Sys

variable {ι κ : Type*} {n : ℕ}
variable [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

lemma IB_le (S : Sys ι κ n) :
    S.IB ≤ Real.log (Fintype.card κ) -
      condEnt S.P (fun ω : Om ι κ n => ω.1.2) (fun ω => (ω.1.1, ω.2.1)) := by
  unfold IB
  have h := condEnt_le_comp (μ := S.P) (U := fun ω : Om ι κ n => ω.1.2)
    (O := fun ω : Om ι κ n => (ω.1.1, ω.2.1)) (by fun_prop) (by fun_prop)
    (f := fun p : ι × Tr n => (p.1, p.2.2.1)) (by fun_prop)
  linarith

/-- **Lemma: conditional dependence of the messages.** Reliable cut-set rates force the two
messages to be dependent given the transcript. -/
theorem MI_lower (S : Sys ι κ n) {s x : ℝ} (h : S.Pow s) (hn : 0 < n)
    (hA : n * (Cap s - x) ≤ S.IA) (hB : n * (Cap s - x) ≤ S.IB) :
    n * Gf s x ≤ S.MI (fun ω : Om ι κ n => ω.2.1) := by
  have hUA : Measurable fun ω : Om ι κ n => ω.1.1 := by fun_prop
  have hUB : Measurable fun ω : Om ι κ n => ω.1.2 := by fun_prop
  have hO : Measurable fun ω : Om ι κ n => ω.2.1 := by fun_prop
  have h1 := S.mac_info_le h hn (Real.sqrt_nonneg _) (S.abs_rho_le_kap h hn hA)
  have h2 := S.IA_le
  have h3 := S.IB_le
  have c1 := condEnt_prod (μ := S.P) hUA hUB hO
  have c2 := condEnt_prod (μ := S.P) hUB hUA hO
  have c3 := condEnt_equiv (μ := S.P) (U := fun ω : Om ι κ n => (ω.1.1, ω.1.2)) (by fun_prop) hO
    (Equiv.prodComm ι κ)
  change condEnt S.P (fun ω : Om ι κ n => (ω.1.2, ω.1.1)) _ = S.HM at c3
  change S.HM = _ at c1
  rw [c3] at c2
  have hcard : Real.log (Fintype.card (ι × κ)) =
      Real.log (Fintype.card ι) + Real.log (Fintype.card κ) := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (by simp) (by simp)]
  have h4 : S.MI (fun ω : Om ι κ n => ω.2.1) =
    condEnt S.P (fun ω : Om ι κ n => ω.1.1) (fun ω => ω.2.1) +
      condEnt S.P (fun ω : Om ι κ n => ω.1.2) (fun ω => ω.2.1) - S.HM := rfl
  rw [h4]
  unfold Gf
  unfold kap at h1 ⊢
  linarith

/-- The first arm in the form used below. -/
theorem arm_one (S : Sys ι κ n) (D : Design) {s x : ℝ} (hD : D.Adm) (h : S.Pow s)
    (hr : |S.rho| ≤ n * kap s x) :
    condEnt S.P (fun ω : Om ι κ n => ω.1) (fun ω => (S.Wl D.γ D.β D.lam ω, ω.2.1.2)) -
      condEnt S.P (fun ω : Om ι κ n => ω.1) (O1 (S.aA D.γ D.β) Prod.fst) ≤
      -S.IB + n / 2 * Real.log ((1 + s) * D.Lf s) + n / 2 * Real.log (D.u s x) := by
  have hs := h.pos
  have hom : D.lam * √D.γ = D.om := by
    unfold Design.lam Design.om; rw [mul_assoc, Real.mul_self_sqrt hD.hγ.le]
  have hσ : (1 + s) * D.Lf s = (1 - D.β * D.om) ^ 2 * s + D.v := by
    unfold Design.Lf; field_simp
  have := D.v_pos
  refine S.arm (k := kap s x) (α := D.al) h hr (by rw [hσ]; positivity) (D.u_pos hs) ?_ ?_
  · rw [hσ, hom]; exact le_rfl
  · rw [hom]; exact le_rfl

/-- The second probe-shifted relay output. -/
noncomputable def Wl2 (S : Sys ι κ n) (γ β l : ℝ) (ω : Om ι κ n) : V n :=
  ω.2.1.1 + l • (S.aB γ β ω.1 ω.2.1.2 + ω.2.2.2)

/-- The second arm, by exchange of the terminals. -/
theorem arm_two (S : Sys ι κ n) (D : Design) {s x : ℝ} (hD : D.Adm) (h : S.Pow s)
    (hr : |S.rho| ≤ n * kap s x) :
    condEnt S.P (fun ω : Om ι κ n => ω.1) (fun ω => (S.Wl2 D.γ D.β D.lam ω, ω.2.1.2)) -
      condEnt S.P (fun ω : Om ι κ n => ω.1) (O1 (S.aB D.γ D.β) Prod.snd) ≤
      -S.IA + n / 2 * Real.log ((1 + s) * D.Lf s) + n / 2 * Real.log (D.u s x) := by
  have k := S.swap.arm_one D hD h.swap (by rw [rho_swap]; exact hr)
  rw [IB_swap] at k
  have hb := S.measurable_aB D.γ D.β
  have hbM : Measurable fun ω : Om ι κ n => S.aB D.γ D.β ω.1 ω.2.1.2 := measurable_msg hb (by fun_prop)
  have hbs := S.swap.measurable_aA D.γ D.β
  have hbsM : Measurable fun ω : Om κ ι n => S.swap.aA D.γ D.β ω.1 ω.2.1.2 :=
    measurable_msg hbs (by fun_prop)
  have hU : Measurable fun ω : Om ι κ n => ω.1 := by fun_prop
  have hW2 : Measurable fun ω : Om ι κ n => (S.Wl2 D.γ D.β D.lam ω, ω.2.1.2) := by
    unfold Wl2; fun_prop
  have hO2 := measurable_O1 (ι := ι) (κ := κ) hb (pr := Prod.snd) measurable_snd
  have e1 : condEnt S.swap.P (fun ω : Om κ ι n => ω.1)
      (fun ω => (S.swap.Wl D.γ D.β D.lam ω, ω.2.1.2)) =
      condEnt S.P (fun ω : Om ι κ n => ω.1) (fun ω => (S.Wl2 D.γ D.β D.lam ω, ω.2.1.2)) := by
    rw [S.condEnt_swap (by fun_prop) (by unfold Wl; fun_prop)]
    have hf : Measurable fun p : V n × (V n × V n) => (p.1, p.2.swap) := by fun_prop
    have c1 := condEnt_obs (μ := S.P) hU hW2 (f := fun p : V n × (V n × V n) => (p.1, p.2.swap))
      (g := fun p => (p.1, p.2.swap)) hf hf (fun _ => rfl)
    have c2 := condEnt_equiv (μ := S.P) hU (hf.comp hW2) (Equiv.prodComm ι κ)
    exact c2.trans c1
  have e2 : condEnt S.swap.P (fun ω : Om κ ι n => ω.1) (O1 (S.swap.aA D.γ D.β) Prod.fst) =
      condEnt S.P (fun ω : Om ι κ n => ω.1) (O1 (S.aB D.γ D.β) Prod.snd) := by
    rw [S.condEnt_swap (by fun_prop) (measurable_O1 hbs measurable_fst)]
    have hf : Measurable fun p : Tr n × V n => (((p.1.1, p.1.2.swap) : Tr n), p.2) := by fun_prop
    have c1 := condEnt_obs (μ := S.P) hU hO2
      (f := fun p : Tr n × V n => (((p.1.1, p.1.2.swap) : Tr n), p.2))
      (g := fun p => ((p.1.1, p.1.2.swap), p.2)) hf hf (fun _ => rfl)
    have c2 := condEnt_equiv (μ := S.P) hU (hf.comp hO2) (Equiv.prodComm ι κ)
    exact c2.trans c1
  rw [e1, e2] at k
  exact k

/-- Normalized mean `(p X_A + q X_B)/√v` of a probe-shifted relay output. -/
noncomputable def cen (S : Sys ι κ n) (w p q : ℝ) (m : ι × κ) (d : V n × V n) : V n :=
  (√w)⁻¹ • (p • S.xA m.1 d + q • S.xB m.2 d)

omit [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Fintype κ]
  [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
lemma measurable_cen (S : Sys ι κ n) (w p q : ℝ) (m : ι × κ) : Measurable (S.cen w p q m) := by
  have := S.mA m.1; have := S.mB m.2; unfold cen; fun_prop

/-- The two fresh-noise informations against the unshifted one. -/
theorem Inf_pair (S : Sys ι κ n) (D : Design) {s k : ℝ} (hD : D.Adm) (h : S.Pow s)
    (hr : |S.rho| ≤ n * k) :
    S.Inf (S.cen D.v (1 + D.om) (1 - D.β * D.om)) + S.Inf (S.cen D.v (1 - D.β * D.om) (1 + D.om)) ≤
      2 * S.Inf S.s + n * (D.om ^ 2 * (1 + D.β) ^ 2 * (s + k) / (2 * D.v)) := by
  have hv := D.v_pos
  have hsv : 0 < √D.v := Real.sqrt_pos.mpr hv
  set e := D.om * (1 + D.β) / (2 * √D.v) with he
  let δ : ι × κ → V n × V n → V n := fun m d => e • ((1 : ℝ) • S.xA m.1 d + (-1 : ℝ) • S.xB m.2 d)
  have hδm : ∀ m, Measurable (δ m) := fun m => (S.measurable_lin 1 (-1) m).fun_const_smul e
  have k1 : ∀ m d, S.cen D.v (1 + D.om) (1 - D.β * D.om) m d = D.a • S.s m d + δ m d := by
    intro m d; funext i
    simp only [cen, Design.a, Sys.s, δ, he, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp; ring
  have k2 : ∀ m d, S.cen D.v (1 - D.β * D.om) (1 + D.om) m d = D.a • S.s m d - δ m d := by
    intro m d; funext i
    simp only [cen, Design.a, Sys.s, δ, he, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp; ring
  have i1 := (S.Inf_eq (S.measurable_cen D.v (1 + D.om) (1 - D.β * D.om))).1
  have i2 := (S.Inf_eq (S.measurable_cen D.v (1 - D.β * D.om) (1 + D.om))).1
  have i3 := (S.Inf_eq S.measurable_s).1
  have hδi : Integrable (fun ω : Om ι κ n => nsq (δ ω.1 ω.2.1.2)) S.P :=
    integrable_nsq_smul e (h.lin 1 (-1)).1
  obtain ⟨i4, e4⟩ := S.isPost_D.tower (φ := fun m d => nsq (δ m d)) (by fun_prop) (by fun_prop)
    (fun m => measurable_nsq.comp (hδm m)) hδi
  have hpt : ∀ ω : Om ι κ n, info (S.ppi ω.2.1.2) (fun m => S.cen D.v (1 + D.om)
      (1 - D.β * D.om) m ω.2.1.2) + info (S.ppi ω.2.1.2) (fun m => S.cen D.v (1 - D.β * D.om)
      (1 + D.om) m ω.2.1.2) ≤ 2 * info (S.ppi ω.2.1.2) (fun m => S.s m ω.2.1.2) +
      ∑ m, S.ppi ω.2.1.2 m * nsq (δ m ω.2.1.2) := by
    intro ω
    have hw := S.wts_ppi ω.2.1.2
    have m1 := info_midpoint hw (fun m => D.a • S.s m ω.2.1.2) (fun m => δ m ω.2.1.2)
    have m2 := info_smul_le hw (fun m => S.s m ω.2.1.2) hD.ha0 hD.ha1
    simp only [k1, k2]
    linarith
  have hI := integral_mono (i1.fun_add i2) ((i3.const_mul 2).fun_add i4) hpt
  rw [integral_add i1 i2, integral_add (i3.const_mul 2) i4, integral_const_mul, ← e4] at hI
  have hE : ∫ ω : Om ι κ n, nsq (δ ω.1 ω.2.1.2) ∂S.P ≤
      n * (D.om ^ 2 * (1 + D.β) ^ 2 * (s + k) / (2 * D.v)) := by
    simp only [δ, nsq_smul]
    rw [integral_const_mul]
    have h1 := (h.lin 1 (-1)).2
    have h2 := (abs_le.mp hr).1
    have he2 : e ^ 2 = D.om ^ 2 * (1 + D.β) ^ 2 / (4 * D.v) := by
      rw [he, div_pow, mul_pow, mul_pow, Real.sq_sqrt hv.le]; norm_num
    have h3 : ∫ ω : Om ι κ n, nsq ((1 : ℝ) • S.xA ω.1.1 ω.2.1.2 + (-1 : ℝ) • S.xB ω.1.2 ω.2.1.2) ∂S.P ≤
        n * (2 * (s + k)) := by linarith
    refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg e)).trans (le_of_eq ?_)
    rw [he2]; field_simp; ring
  unfold Inf
  linarith

/-- **Proposition 1 (master inequality).** Every code with deficit `x` satisfies
`G(x)/(2K) ≤ r(x)`. -/
theorem master (hT : GaussianT2) (hL : GaussianLogSobolev) (S : Sys ι κ n) (D : Design) {s : ℝ}
    (hD : D.Adm) (h : S.Pow s) (hn : 0 < n) :
    0 ≤ S.deficit s ∧ Gf s (S.deficit s) / (2 * D.K) ≤ D.r s (S.deficit s) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := h.pos
  set x := S.deficit s with hx
  have hmin : n * (Cap s - x) = min S.IA S.IB := by
    rw [hx]; unfold deficit; field_simp; ring
  have hA : n * (Cap s - x) ≤ S.IA := hmin ▸ min_le_left _ _
  have hB : n * (Cap s - x) ≤ S.IB := hmin ▸ min_le_right _ _
  have hx0 : 0 ≤ x := S.deficit_nonneg h hn
  refine ⟨hx0, ?_⟩
  have hr := S.abs_rho_le_kap h hn hA
  obtain ⟨hPD, hleak⟩ := S.leak_le h
  have hle : S.leak ≤ n * (2 * x) := by linarith
  have h2x : 0 ≤ 2 * x := by linarith
  -- lower and upper bounds on the conditional dependence
  have m1 := S.MI_lower h hn hA hB
  have m2 := S.dependence_le hL h hD.hγ hD.hβ hD.hβγ
  -- the two arms
  have a1 := S.arm_one D hD h hr
  have a2 := S.arm_two D hD h hr
  have hv := D.v_pos
  have hsv : √D.v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have hom : D.lam * √D.γ = D.om := by
    unfold Design.lam Design.om; rw [mul_assoc, Real.mul_self_sqrt hD.hγ.le]
  have w1 : ∀ ω : Om ι κ n, √(1 + D.lam ^ 2) • S.Un (S.cen D.v (1 + D.om) (1 - D.β * D.om)) Prod.fst
      D.lam ω = S.Wl D.γ D.β D.lam ω := fun ω => by
    funext i
    have hsv' : √(1 + D.lam ^ 2) ≠ 0 := hsv
    simp only [Un, cen, Qn, Wl, Z, Sys.s, aA, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      ← hom, Design.v]
    field_simp; ring
  have w2 : ∀ ω : Om ι κ n, √(1 + D.lam ^ 2) • S.Un (S.cen D.v (1 - D.β * D.om) (1 + D.om)) Prod.snd
      D.lam ω = S.Wl2 D.γ D.β D.lam ω := fun ω => by
    funext i
    have hsv' : √(1 + D.lam ^ 2) ≠ 0 := hsv
    simp only [Un, cen, Qn, Wl2, Z, Sys.s, aB, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      ← hom, Design.v]
    field_simp; ring
  have b1 := S.replace hT hPD (S.measurable_cen D.v (1 + D.om) (1 - D.β * D.om)) (pr := Prod.fst)
    measurePreserving_fst D.lam h2x hD.hθ0 hD.hθ hle
  have b2 := S.replace hT hPD (S.measurable_cen D.v (1 - D.β * D.om) (1 + D.om)) (pr := Prod.snd)
    measurePreserving_snd D.lam h2x hD.hθ0 hD.hθ hle
  simp only [w1] at b1
  simp only [w2] at b2
  have p := S.Inf_pair D hD h hr
  have hlog : Real.log ((1 + s) * D.Lf s) + Real.log (D.u s x) - 2 * Cap s =
      Real.log (D.u s x * D.Lf s) := by
    rw [Real.log_mul (by linarith) (D.Lf_pos hs).ne', Real.log_mul (D.u_pos hs).ne' (D.Lf_pos hs).ne']
    unfold Cap; ring
  have hsum : S.Jp (S.aA D.γ D.β) Prod.fst + S.Jp (S.aB D.γ D.β) Prod.snd ≤ n * (2 * D.r s x) := by
    have e : n * (2 * D.r s x) = 2 * n * x + n * Real.log (D.u s x * D.Lf s) +
        n * (D.om ^ 2 * (1 + D.β) ^ 2 * (s + kap s x) / (2 * D.v)) + 2 * (n * Rth D.θ (2 * x)) := by
      unfold Design.r; field_simp; ring
    rw [e, ← hlog]
    unfold Jp
    linarith
  have hK := D.K_pos hD
  have hfin : n * Gf s x ≤ n * (D.K * (2 * D.r s x)) := by
    calc n * Gf s x ≤ D.K * (S.Jp (S.aA D.γ D.β) Prod.fst + S.Jp (S.aB D.γ D.β) Prod.snd) :=
          m1.trans m2
      _ ≤ D.K * (n * (2 * D.r s x)) := mul_le_mul_of_nonneg_left hsum hK.le
      _ = _ := by ring
  have := le_of_mul_le_mul_left hfin hn'
  rw [div_le_iff₀ (by positivity)]
  linarith

end Sys

namespace Code

variable {n NA NB : ℕ}

/-- **Master inequality for codes.** -/
theorem master (hT : GaussianT2) (hL : GaussianLogSobolev) (c : Code n NA NB) [NeZero NA] [NeZero NB]
    (hn : 0 < n) {s : ℝ} (hs : 0 < s) (hp : c.PowerLE s) (D : Design) (hD : D.Adm) :
    0 ≤ c.toSys.deficit s ∧
      Gf s (c.toSys.deficit s) / (2 * D.K) ≤ D.r s (c.toSys.deficit s) :=
  c.toSys.master hT hL D hD (c.pow_of hs hp) hn

end Code

/-- Every code has a deficit larger than `x⋆` when the master inequality fails at `x⋆`. -/
theorem lt_deficit (hT : GaussianT2) (hL : GaussianLogSobolev) {s : ℝ} (hs : 0 < s)
    (D : Design) (hD : D.Adm) {xs : ℝ} (hv : D.r s xs < Gf s xs / (2 * D.K))
    (n NA NB : ℕ) (c : Code n NA NB) (_ : NeZero NA) (_ : NeZero NB) (hn : 0 < n)
    (hp : c.PowerLE s) : xs < c.toSys.deficit s := by
  obtain ⟨m1, m2⟩ := c.master hT hL hn hs hp D hD
  exact D.lt_of_violation hD hs hv m1 m2

/-- **Proposition 1, second part.** A design whose master inequality fails at `x⋆` bounds the whole
capacity region. -/
theorem converse_region (hT : GaussianT2) (hL : GaussianLogSobolev) {s : ℝ} (hs : 0 < s)
    (D : Design) (hD : D.Adm) {xs : ℝ} (hv : D.r s xs < Gf s xs / (2 * D.K)) {p : ℝ × ℝ}
    (hp : p ∈ region s) : min p.1 p.2 ≤ cutset s - xs / Real.log 2 :=
  region_of_deficit (fun n NA NB c h1 h2 hn hP =>
    (lt_deficit hT hL hs D hD hv n NA NB c h1 h2 hn hP).le) hp

/-- Upper bound on the symmetric capacity from a design. -/
theorem Csym_le (hT : GaussianT2) (hL : GaussianLogSobolev) {s : ℝ} (hs : 0 < s)
    (D : Design) (hD : D.Adm) {xs : ℝ} (hv : D.r s xs < Gf s xs / (2 * D.K)) :
    Csym s ≤ cutset s - xs / Real.log 2 :=
  csSup_le ⟨0, zero_mem_region s⟩ fun R hR => by
    have := converse_region hT hL hs D hD hv hR
    simpa using this

/-- **Theorem 1.** For every `S > 0` the cut-set bound is not tight: there is `ε(S) > 0` such that
every rate pair in the capacity region satisfies `min(R_A, R_B) ≤ ½ log₂(1+S) - ε(S)`; in
particular `C_sym(S) < ½ log₂(1+S)`. -/
theorem cutset_not_tight (hT : GaussianT2) (hL : GaussianLogSobolev) {s : ℝ} (hs : 0 < s) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ region s, min p.1 p.2 ≤ cutset s - ε) ∧ Csym s < cutset s := by
  obtain ⟨D, xs, hD, hx, hv⟩ := Design.exists_violation hs
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h0 : 0 < xs / Real.log 2 := by positivity
  exact ⟨⟨xs / Real.log 2, h0, fun p hp => converse_region hT hL hs D hD hv hp⟩,
    lt_of_le_of_lt (Csym_le hT hL hs D hD hv) (by linarith)⟩

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse
