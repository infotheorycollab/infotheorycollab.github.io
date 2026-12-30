import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.JointLaw
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Duality
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Floor

/-! Theorem 1, Part 2 (matching asymptotic achievability), and the exact exponent
`lim_k -(1/k) log₂ p_k(⌊k r⌋) = E_f(r)` (`eq:exact-exponent`).

Appendix A: a finite cover of the simplex `Δ(𝒳 × 𝒴)` (compactness) by neighbourhoods on which a
fixed conditional kernel `K_j` is near-optimal; for an input of type `P`, cell-wise rounding of
`P ⊗ K_j` to a joint `k`-type with `(𝒳 × 𝒴)`-marginal exactly `P`; and a public guess of the input
type among the at most `(k+1)^{|𝒳||𝒴|}` count vectors. The only cited input is Csiszár–Körner
Lemma 2.5 (`CKShellBound`). -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge Filter Topology

noncomputable section

variable {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]

lemma cnt_le {k : ℕ} {γ : Type} (z : Fin k → γ) (a : γ) : cnt z a ≤ k := by
  classical
  rw [cnt_eq]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-! ### Kernels and rounding -/

section Kernel

variable {W : Type} [Fintype W]

/-- The `(𝒳 × 𝒴)`-marginal. -/
def marg (J : ProbDist (𝒳 × 𝒴 × W)) : ProbDist (𝒳 × 𝒴) := J.map fun ω => (ω.1, ω.2.1)

lemma marg_pmf (J : ProbDist (𝒳 × 𝒴 × W)) (xy : 𝒳 × 𝒴) :
    (marg J).pmf xy = ∑ w, J.pmf (xy.1, xy.2, w) := by
  classical
  unfold marg ProbDist.map
  simp only
  rw [Fintype.sum_prod_type, Finset.sum_eq_single xy.1]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single xy.2]
    · simp
    · intro b _ hb; refine Finset.sum_eq_zero fun w _ => ?_
      rw [if_neg]; intro h; exact hb (congrArg Prod.snd h)
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha; refine Finset.sum_eq_zero fun p _ => ?_
    rw [if_neg]; intro h; exact ha (congrArg Prod.fst h)
  · intro h; exact absurd (Finset.mem_univ _) h

open Classical in
/-- The conditional kernel `K(w | x, y) = J(x, y, w) / J(x, y)` (a point mass at `w₀` off the
support). -/
def kern (J : ProbDist (𝒳 × 𝒴 × W)) (w0 : W) (xy : 𝒳 × 𝒴) (w : W) : ℝ :=
  if (marg J).pmf xy = 0 then (if w = w0 then 1 else 0) else J.pmf (xy.1, xy.2, w) / (marg J).pmf xy

lemma kern_nonneg (J : ProbDist (𝒳 × 𝒴 × W)) (w0 : W) (xy : 𝒳 × 𝒴) (w : W) :
    0 ≤ kern J w0 xy w := by
  unfold kern; split_ifs
  · norm_num
  · norm_num
  · exact div_nonneg (J.nonneg _) ((marg J).nonneg _)

lemma kern_sum (J : ProbDist (𝒳 × 𝒴 × W)) (w0 : W) (xy : 𝒳 × 𝒴) :
    ∑ w, kern J w0 xy w = 1 := by
  classical
  unfold kern
  by_cases h : (marg J).pmf xy = 0
  · simp only [h, if_true]; simp
  · simp only [h, if_false]
    rw [← Finset.sum_div, ← marg_pmf, div_self h]

lemma kern_le_one (J : ProbDist (𝒳 × 𝒴 × W)) (w0 : W) (xy : 𝒳 × 𝒴) (w : W) :
    kern J w0 xy w ≤ 1 := by
  rw [← kern_sum J w0 xy]
  exact Finset.single_le_sum (fun w _ => kern_nonneg J w0 xy w) (Finset.mem_univ w)

lemma marg_mul_kern (J : ProbDist (𝒳 × 𝒴 × W)) (w0 : W) (ω : 𝒳 × 𝒴 × W) :
    (marg J).pmf (ω.1, ω.2.1) * kern J w0 (ω.1, ω.2.1) ω.2.2 = J.pmf ω := by
  unfold kern
  by_cases h : (marg J).pmf (ω.1, ω.2.1) = 0
  · rw [h, zero_mul]
    have hs := marg_pmf J (ω.1, ω.2.1)
    rw [h] at hs
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => J.nonneg _)).mp hs.symm ω.2.2
      (Finset.mem_univ _)
    exact this.symm
  · rw [if_neg h, mul_div_cancel₀ _ h]

/-- Cell-wise rounding (Appendix A): a joint `k`-sequence whose `(𝒳 × 𝒴)`-counts are those of
`(x, y)` and whose empirical law is within `1/k` of `P ⊗ K` in every cell. -/
lemma exists_tau {k : ℕ} [NeZero k] (J : ProbDist (𝒳 × 𝒴 × W)) (w0 : W) (x : Fin k → 𝒳)
    (y : Fin k → 𝒴) :
    ∃ τ : Fin k → 𝒳 × 𝒴 × W, cnt (fun i => ((τ i).1, (τ i).2.1)) = cnt (fun i => (x i, y i)) ∧
      ∀ ω, |((unif k).map τ).pmf ω - ((unif k).map fun i => (x i, y i)).pmf (ω.1, ω.2.1) *
        kern J w0 (ω.1, ω.2.1) ω.2.2| ≤ 1 / k := by
  classical
  set n := cnt (fun i => (x i, y i))
  have hround : ∀ xy : 𝒳 × 𝒴, ∃ c : W → ℕ, ∑ w, c w = n xy ∧
      ∀ w, |(c w : ℝ) - n xy * kern J w0 xy w| ≤ 1 :=
    fun xy => exists_round (kern J w0 xy) (kern_nonneg J w0 xy) (kern_sum J w0 xy) (n xy)
  choose cc hcs hce using hround
  set C : 𝒳 × 𝒴 × W → ℕ := fun ω => cc (ω.1, ω.2.1) ω.2.2
  have hmarg : ∀ xy : 𝒳 × 𝒴, (∑ ω, if (ω.1, ω.2.1) = xy then C ω else 0) = n xy := by
    intro xy
    rw [Fintype.sum_prod_type, Finset.sum_eq_single xy.1]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single xy.2]
      · simp only [Prod.mk.eta, if_true, C]; exact hcs xy
      · intro b _ hb; refine Finset.sum_eq_zero fun w _ => ?_
        rw [if_neg]; intro h; exact hb (congrArg Prod.snd h)
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; refine Finset.sum_eq_zero fun p _ => ?_
      rw [if_neg]; intro h; exact ha (congrArg Prod.fst h)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hC : ∑ ω, C ω = k := by
    rw [← sum_cnt (fun i => (x i, y i))]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun ω : 𝒳 × 𝒴 × W => (ω.1, ω.2.1)) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [Finset.sum_filter]
    convert hmarg xy
  obtain ⟨τ, hτ⟩ := exists_seq_of_cnt C hC
  refine ⟨τ, ?_, fun ω => ?_⟩
  · funext xy
    rw [cnt_comp τ (fun ω => (ω.1, ω.2.1)), hτ]
    convert hmarg xy
  · rw [unif_map_pmf, unif_map_pmf, hτ]
    have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
    have := hce (ω.1, ω.2.1) ω.2.2
    rw [div_mul_eq_mul_div, ← sub_div, abs_div, abs_of_pos hk]
    exact div_le_div_of_nonneg_right this hk.le

end Kernel

/-! ### A polynomial is eventually below an exponential -/

lemma poly_le_exp (R : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 2 * ((k : ℝ) + 1) ^ R ≤ (2 : ℝ) ^ ((k : ℝ) * ε) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set a := ε * Real.log 2 with ha
  have ha0 : 0 < a := mul_pos hε hl
  set c0 : ℝ := 2 * 2 ^ R * (R + 1).factorial / a ^ (R + 1)
  refine ⟨⌈c0⌉₊ + 1, fun k hk => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkc : c0 ≤ k := le_trans (Nat.le_ceil c0) (by exact_mod_cast (show ⌈c0⌉₊ ≤ k by omega))
  have hexp : (2 : ℝ) ^ ((k : ℝ) * ε) = Real.exp (k * a) := by
    rw [Real.rpow_def_of_pos (by norm_num), ha]; ring_nf
  rw [hexp]
  have h1 := Real.pow_div_factorial_le_exp ((k : ℝ) * a) (by positivity) (R + 1)
  refine le_trans ?_ h1
  have h2 : ((k : ℝ) + 1) ^ R ≤ (2 * k) ^ R := pow_le_pow_left₀ (by positivity) (by linarith) R
  rw [le_div_iff₀ (by positivity)]
  calc 2 * ((k : ℝ) + 1) ^ R * (R + 1).factorial ≤ 2 * (2 * k) ^ R * (R + 1).factorial := by
        gcongr
    _ = (2 * 2 ^ R * (R + 1).factorial) * k ^ R := by rw [mul_pow]; ring
    _ = c0 * a ^ (R + 1) * k ^ R := by
        simp only [c0]; field_simp
    _ ≤ k * a ^ (R + 1) * k ^ R := by gcongr
    _ = ((k : ℝ) * a) ^ (R + 1) := by ring

/-! ### Assembly -/

/-- **Theorem 1, Part 2 (achievability), non-asymptotic form.** Given the cited Csiszár–Körner
Lemma 2.5: for every `r ≥ 0` and `η > 0`, `p_k(⌊k r⌋) ≥ 2^{-k (E_f(r) + η)}` for all large `k`. -/
theorem achievability (hck : CKShellBound) [Nonempty 𝒳] [Nonempty 𝒴] (f : 𝒳 → 𝒴 → Bool)
    (c : OutConv) {r : ℝ} (hr : 0 ≤ r) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ _ : NeZero k,
      (2 : ℝ) ^ (-((k : ℝ) * (Ef f c r + η))) ≤ pk f c k ⌊(k : ℝ) * r⌋₊ := by
  classical
  set E := Ef f c r with hE
  -- Step 1: near-optimal auxiliary sequence and continuity radius for every `μ`
  have hstep1 : ∀ μ : ProbDist (𝒳 × 𝒴), ∃ A : AuxSeq μ, ∃ δ : ℝ, 0 < δ ∧
      ∀ J : ProbDist (𝒳 × 𝒴 × (Fin A.m → A.β)), (∀ ω, |J.pmf ω - A.joint.pmf ω| < δ) →
        max ((canon J).L f c) ((canon J).U f c - r) < E + 2 * η / 3 := by
    intro μ
    have hlt : EfMu f c μ r < E + η / 3 := lt_of_le_of_lt (EfMu_le_Ef f c μ hr) (by linarith)
    obtain ⟨_, ⟨A, rfl⟩, hA⟩ := exists_lt_of_csInf_lt
      (s := Set.range fun A : AuxSeq μ => max (A.L f c) (A.U f c - r))
      ⟨_, ⟨AuxSeq.empty μ, rfl⟩⟩ hlt
    obtain ⟨δ, hδ, hloc⟩ := (PC_obj (m := A.m) (β := A.β) f c r).local A.joint
      (show (0 : ℝ) < η / 3 by positivity)
    refine ⟨A, δ, hδ, fun J hJ => ?_⟩
    have := hloc J hJ
    rw [A.L_canon, A.U_canon] at this
    linarith
  choose Af δf hδf hAf using hstep1
  -- Step 2: compactness of the simplex
  let toPD : ∀ p : 𝒳 × 𝒴 → ℝ, p ∈ stdSimplex ℝ (𝒳 × 𝒴) → ProbDist (𝒳 × 𝒴) :=
    fun p hp => ⟨p, hp.1, hp.2⟩
  let Uf : (𝒳 × 𝒴 → ℝ) → Set (𝒳 × 𝒴 → ℝ) := fun p =>
    if hp : p ∈ stdSimplex ℝ (𝒳 × 𝒴) then Metric.ball p (δf (toPD p hp) / 2) else Set.univ
  have hU : ∀ p ∈ stdSimplex ℝ (𝒳 × 𝒴), Uf p ∈ 𝓝 p := by
    intro p hp
    simp only [Uf, dif_pos hp]
    exact Metric.ball_mem_nhds p (by have := hδf (toPD p hp); positivity)
  obtain ⟨t, htS, hcover⟩ := (isCompact_stdSimplex ℝ (𝒳 × 𝒴)).elim_nhds_subcover Uf hU
  -- Step 3: uniform constants over the finite cover
  let δt : (𝒳 × 𝒴 → ℝ) → ℝ := fun p =>
    if hp : p ∈ stdSimplex ℝ (𝒳 × 𝒴) then δf (toPD p hp) else 1
  let mt : (𝒳 × 𝒴 → ℝ) → ℕ := fun p =>
    if hp : p ∈ stdSimplex ℝ (𝒳 × 𝒴) then
      (cG 𝒳 𝒴 (Af (toPD p hp)).m (Af (toPD p hp)).β + 2) * (Af (toPD p hp)).m else 0
  set K1 : ℕ := t.sup fun p => ⌈2 / δt p⌉₊ + 1
  set Q : ℕ := t.sup mt
  set Rexp : ℕ := Q + Fintype.card (𝒳 × 𝒴)
  obtain ⟨K2, hK2⟩ := poly_le_exp Rexp (show (0 : ℝ) < η / 3 by positivity)
  refine ⟨max (max K1 K2) 1, fun k hk _ => ?_⟩
  have hk1 : K1 ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk)
  have hk2 : K2 ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk)
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from NeZero.one_le)
  set B : ℝ := 1 / 2 * (((k : ℝ) + 1) ^ Q)⁻¹ * (2 : ℝ) ^ (-((k : ℝ) * (E + 2 * η / 3)))
  -- Step 4: a protocol for each input type
  have hstep4 : ∀ (x0 : Fin k → 𝒳) (y0 : Fin k → 𝒴), ∃ p : SProt (Fin k → 𝒳) (Fin k → 𝒴)
      (Fin k → Bool), p.DepthLe ⌊(k : ℝ) * r⌋₊ ∧ ∀ x y,
        cnt (fun i => (x i, y i)) = cnt (fun i => (x0 i, y0 i)) →
          B ≤ p.prob x y (fun s => SProt.SuccOut c s (fk f x y)) := by
    intro x0 y0
    set P := (unif k).map fun i => (x0 i, y0 i)
    have hPS : P.pmf ∈ stdSimplex ℝ (𝒳 × 𝒴) := ⟨P.nonneg, P.sum_one⟩
    obtain ⟨p, hpt, hpU⟩ := Set.mem_iUnion₂.mp (hcover hPS)
    have hpS := htS p hpt
    simp only [Uf, dif_pos hpS] at hpU
    set μ := toPD p hpS
    set A := Af μ
    have hδ := hδf μ
    obtain ⟨ω0⟩ := nonempty_of_probDist A.P
    obtain ⟨τ, hτm, hτe⟩ := exists_tau A.joint (A.full ω0) x0 y0
    -- the rounded type is close to the joint law of `A`
    have hmargA : marg A.joint = μ := by
      unfold marg AuxSeq.joint
      rw [map_comp_eq]
      exact A.law
    have hdist : ∀ xy, |P.pmf xy - μ.pmf xy| < δf μ / 2 := by
      intro xy
      have := (dist_pi_lt_iff (by positivity)).mp (Metric.mem_ball.mp hpU) xy
      rwa [Real.dist_eq] at this
    have hkδ : 1 / (k : ℝ) < δf μ / 2 := by
      have hle : ⌈2 / δt p⌉₊ + 1 ≤ k := le_trans (Finset.le_sup (f := fun p => ⌈2 / δt p⌉₊ + 1) hpt) hk1
      have hδt : δt p = δf μ := by simp [δt, hpS, μ]
      rw [hδt] at hle
      have h3 : 2 / δf μ < k := lt_of_le_of_lt (Nat.le_ceil _)
        (by exact_mod_cast (show ⌈2 / δf μ⌉₊ < k by omega))
      rw [div_lt_iff₀ hkpos]
      rw [div_lt_iff₀ hδ] at h3
      linarith
    have hclose : ∀ ω, |((unif k).map τ).pmf ω - A.joint.pmf ω| < δf μ := by
      intro ω
      have e1 := hτe ω
      have e2 : |P.pmf (ω.1, ω.2.1) * kern A.joint (A.full ω0) (ω.1, ω.2.1) ω.2.2 - A.joint.pmf ω| <
          δf μ / 2 := by
        rw [← marg_mul_kern A.joint (A.full ω0) ω, hmargA, ← sub_mul, abs_mul]
        have hk0 := kern_nonneg A.joint (A.full ω0) (ω.1, ω.2.1) ω.2.2
        have hk1' := kern_le_one A.joint (A.full ω0) (ω.1, ω.2.1) ω.2.2
        rw [abs_of_nonneg hk0]
        calc |P.pmf (ω.1, ω.2.1) - μ.pmf (ω.1, ω.2.1)| * kern A.joint (A.full ω0) (ω.1, ω.2.1) ω.2.2
            ≤ |P.pmf (ω.1, ω.2.1) - μ.pmf (ω.1, ω.2.1)| * 1 :=
              mul_le_mul_of_nonneg_left hk1' (abs_nonneg _)
          _ < δf μ / 2 := by rw [mul_one]; exact hdist _
      calc |((unif k).map τ).pmf ω - A.joint.pmf ω|
          ≤ |((unif k).map τ).pmf ω - P.pmf (ω.1, ω.2.1) * kern A.joint (A.full ω0) (ω.1, ω.2.1) ω.2.2| +
            |P.pmf (ω.1, ω.2.1) * kern A.joint (A.full ω0) (ω.1, ω.2.1) ω.2.2 - A.joint.pmf ω| :=
            abs_sub_le _ _ _
        _ < δf μ / 2 + δf μ / 2 := by linarith
        _ = δf μ := by ring
    have hobj : max ((tauSeq τ).L f c) ((tauSeq τ).U f c - r) < E + 2 * η / 3 := by
      have := hAf μ ((unif k).map τ) hclose
      rw [← (tauSeq τ).L_canon, ← (tauSeq τ).U_canon, tauSeq_joint]
      exact this
    obtain ⟨prot, hdep, hsucc⟩ := typeProt_exists f τ hck c hr
    refine ⟨prot, hdep, fun x y hxy => le_trans ?_ (hsucc x y (hxy.trans hτm.symm))⟩
    -- compare constants
    have hm : (cG 𝒳 𝒴 A.m A.β + 2) * A.m ≤ Q := by
      have := Finset.le_sup (f := mt) hpt
      simpa [mt, hpS, μ, A] using this
    have hK : (1 / (3 * ((k : ℝ) + 1) ^ cG 𝒳 𝒴 A.m A.β)) ^ A.m ≥ (((k : ℝ) + 1) ^ Q)⁻¹ := by
      have h3 : (3 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
      have hb : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
      rw [one_div, inv_pow, ge_iff_le]
      apply inv_anti₀ (by positivity)
      calc (3 * ((k : ℝ) + 1) ^ cG 𝒳 𝒴 A.m A.β) ^ A.m
          ≤ (((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) ^ cG 𝒳 𝒴 A.m A.β) ^ A.m := by gcongr
        _ = ((k : ℝ) + 1) ^ ((cG 𝒳 𝒴 A.m A.β + 2) * A.m) := by rw [← pow_add, ← pow_mul]; ring_nf
        _ ≤ ((k : ℝ) + 1) ^ Q := pow_le_pow_right₀ hb hm
    have h2 : (2 : ℝ) ^ (-((k : ℝ) * (E + 2 * η / 3))) ≤
        (2 : ℝ) ^ (-((k : ℝ) * max ((tauSeq τ).L f c) ((tauSeq τ).U f c - r))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    simp only [B]
    have hpos1 : (0 : ℝ) ≤ (2 : ℝ) ^ (-((k : ℝ) * (E + 2 * η / 3))) := by positivity
    have hpos2 : (0 : ℝ) ≤ (((k : ℝ) + 1) ^ Q)⁻¹ := by positivity
    calc 1 / 2 * (((k : ℝ) + 1) ^ Q)⁻¹ * (2 : ℝ) ^ (-((k : ℝ) * (E + 2 * η / 3)))
        ≤ 1 / 2 * (1 / (3 * ((k : ℝ) + 1) ^ cG 𝒳 𝒴 A.m A.β)) ^ A.m *
            (2 : ℝ) ^ (-((k : ℝ) * (E + 2 * η / 3))) := by gcongr
      _ ≤ _ := by gcongr
  -- Step 5: public guess of the input type
  choose Pf hPd hPs using hstep4
  obtain ⟨x₀⟩ := ‹Nonempty 𝒳›
  obtain ⟨y₀⟩ := ‹Nonempty 𝒴›
  let ι := 𝒳 × 𝒴 → Fin (k + 1)
  let toIdx : (Fin k → 𝒳) → (Fin k → 𝒴) → ι := fun x y a =>
    ⟨cnt (fun i => (x i, y i)) a, Nat.lt_succ_of_le (cnt_le _ _)⟩
  let ps : ι → SProt (Fin k → 𝒳) (Fin k → 𝒴) (Fin k → Bool) := fun nn =>
    if h : ∃ xy : (Fin k → 𝒳) × (Fin k → 𝒴), toIdx xy.1 xy.2 = nn then Pf h.choose.1 h.choose.2
    else Pf (fun _ => x₀) (fun _ => y₀)
  have hdep : (SProt.mix ps).DepthLe ⌊(k : ℝ) * r⌋₊ := SProt.depthLe_mix fun nn => by
    simp only [ps]; split_ifs <;> exact hPd _ _
  have hcardι : (Fintype.card ι : ℝ) = ((k : ℝ) + 1) ^ Fintype.card (𝒳 × 𝒴) := by
    simp [ι]
  have hmixB : ∀ x y, 1 / (Fintype.card ι : ℝ) * B ≤
      (SProt.mix ps).prob x y (fun s => SProt.SuccOut c s (fk f x y)) := by
    intro x y
    refine le_trans ?_ (SProt.prob_mix_ge ps (toIdx x y) x y _)
    have hex : ∃ xy : (Fin k → 𝒳) × (Fin k → 𝒴), toIdx xy.1 xy.2 = toIdx x y := ⟨(x, y), rfl⟩
    have hps : ps (toIdx x y) = Pf hex.choose.1 hex.choose.2 := by simp only [ps, dif_pos hex]
    rw [hps]
    have hc : cnt (fun i => (x i, y i)) = cnt (fun i => (hex.choose.1 i, hex.choose.2 i)) := by
      funext a
      have := congrFun hex.choose_spec a
      exact (congrArg Fin.val this).symm
    exact mul_le_mul_of_nonneg_left (hPs _ _ x y hc) (by positivity)
  have hpk := SProt.le_pk f c (SProt.mix ps) hdep _ hmixB
  refine le_trans ?_ hpk
  -- Step 6: arithmetic
  rw [hcardι]
  have hpoly := hK2 k hk2
  simp only [B]
  have hb : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have e1 : (2 : ℝ) ^ (-((k : ℝ) * (E + η))) =
      (2 : ℝ) ^ (-((k : ℝ) * (E + 2 * η / 3))) * ((2 : ℝ) ^ ((k : ℝ) * (η / 3)))⁻¹ := by
    rw [← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]; ring_nf
  rw [e1]
  have hR : ((k : ℝ) + 1) ^ Rexp = ((k : ℝ) + 1) ^ Q * ((k : ℝ) + 1) ^ Fintype.card (𝒳 × 𝒴) := by
    rw [← pow_add]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((k : ℝ) * (E + 2 * η / 3))) := by positivity
  have key : ((2 : ℝ) ^ ((k : ℝ) * (η / 3)))⁻¹ ≤
      1 / ((k : ℝ) + 1) ^ Fintype.card (𝒳 × 𝒴) * (1 / 2 * (((k : ℝ) + 1) ^ Q)⁻¹) := by
    rw [show 1 / ((k : ℝ) + 1) ^ Fintype.card (𝒳 × 𝒴) * (1 / 2 * (((k : ℝ) + 1) ^ Q)⁻¹) =
      (2 * ((k : ℝ) + 1) ^ Rexp)⁻¹ by rw [hR]; field_simp]
    exact inv_anti₀ (by positivity) hpoly
  calc (2 : ℝ) ^ (-((k : ℝ) * (E + 2 * η / 3))) * ((2 : ℝ) ^ ((k : ℝ) * (η / 3)))⁻¹
      ≤ (2 : ℝ) ^ (-((k : ℝ) * (E + 2 * η / 3))) *
          (1 / ((k : ℝ) + 1) ^ Fintype.card (𝒳 × 𝒴) * (1 / 2 * (((k : ℝ) + 1) ^ Q)⁻¹)) :=
        mul_le_mul_of_nonneg_left key hpos.le
    _ = _ := by ring

/-- **Theorem 1, Part 2 (`eq:exact-exponent`).** Given the cited Csiszár–Körner Lemma 2.5, for every
`r ≥ 0`, `lim_{k → ∞} -(1/k) log₂ p_k(⌊k r⌋) = E_f(r)`. -/
theorem exact_exponent (hck : CKShellBound) [Nonempty 𝒳] [Nonempty 𝒴] (f : 𝒳 → 𝒴 → Bool)
    (c : OutConv) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun k : ℕ => -(1 / (k : ℝ)) * log2 (pk f c k ⌊(k : ℝ) * r⌋₊)) atTop
      (𝓝 (Ef f c r)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop 1] with k hk
    haveI : NeZero k := ⟨by omega⟩
    exact lt_of_lt_of_le ha (converse_floor f c r hr)
  · intro b hb
    obtain ⟨K, hK⟩ := achievability hck f c hr (η := (b - Ef f c r) / 2) (by linarith)
    filter_upwards [eventually_ge_atTop (max K 1)] with k hk
    haveI : NeZero k := ⟨by have := le_trans (le_max_right K 1) hk; omega⟩
    have h := hK k (le_trans (le_max_left _ _) hk) inferInstance
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
    have hpk : 0 < pk f c k ⌊(k : ℝ) * r⌋₊ := pk_pos f c
    have hl := Real.log_le_log (by positivity) h
    rw [Real.log_rpow (by norm_num)] at hl
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2 : -((k : ℝ) * (Ef f c r + (b - Ef f c r) / 2)) ≤ log2 (pk f c k ⌊(k : ℝ) * r⌋₊) := by
      unfold log2; rw [le_div_iff₀ hl2]; linarith
    have : -(1 / (k : ℝ)) * log2 (pk f c k ⌊(k : ℝ) * r⌋₊) ≤ Ef f c r + (b - Ef f c r) / 2 := by
      rw [neg_mul, one_div, ← div_eq_inv_mul, neg_le, le_div_iff₀ hkpos]
      linarith
    linarith

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
