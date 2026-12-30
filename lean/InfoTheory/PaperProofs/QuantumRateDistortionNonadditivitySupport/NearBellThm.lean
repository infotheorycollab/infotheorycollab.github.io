import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.NearBell
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.UnionBound
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.BiasTheorem

/-!
# Theorem 4 (uniform near-Bell converse) and Theorem 5 (no fixed-`K` formula)
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Matrix Real
open scoped Matrix ComplexOrder ComplexConjugate BigOperators

/-- Bell overlap `⟨Φ_d|ω|Φ_d⟩ = d⁻¹ ∑_{a,a'} ω(aa, a'a')`. -/
def bellOv {R : Type} [Fintype R] (ω : Matrix (R × R) (R × R) ℂ) : ℝ :=
  (∑ a, ∑ a', ω (a, a) (a', a')).re / Fintype.card R

/-- The near-Bell parameter `τ = ε / (1 - √(2√(dε)))²`. -/
def tauNB (d ε : ℝ) : ℝ := ε / (1 - Real.sqrt (2 * Real.sqrt (d * ε))) ^ 2

section Thm4

variable {R X Y : Type} [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

theorem sum4_comm {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (F : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, F a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm

theorem sq_norm_re (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [Complex.star_def, Complex.mul_conj']; norm_cast

/-- The Bell coefficient matrix has squared norm equal to the Bell overlap. -/
theorem frob_Bmat_eq (hR : 0 < Fintype.card R) {ω : Matrix (R × R) (R × R) ℂ}
    {M : Matrix (R × X) (R × Y) ℂ} (hP : IsPurif ω M) : frob (Bmat M) = bellOv ω := by
  have hd : (0 : ℝ) < Fintype.card R := by exact_mod_cast hR
  have hs : sd R ^ 2 = 1 / Fintype.card R := by
    rw [eq_div_iff hd.ne']; exact sd_sq hR
  have key : ∑ x, ∑ y, Bmat M x y * star (Bmat M x y) =
      ((sd R ^ 2 : ℝ) : ℂ) * ∑ a, ∑ a', ω (a, a) (a', a') := by
    have hP' : ∀ a a', ω (a, a) (a', a') =
        ∑ x, ∑ y, M (a, x) (a, y) * star (M (a', x) (a', y)) := fun a a' => (hP a a a' a').symm
    simp only [hP']
    simp only [Bmat, Matrix.of_apply, star_mul', star_sum, Finset.mul_sum, Finset.sum_mul]
    rw [sum4_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  unfold frob bellOv
  simp only [sq_norm_re]
  simp only [← Complex.re_sum]
  rw [key, Complex.re_ofReal_mul, hs]
  ring

/-- `Tr_B ω = I/d` and a purification give the uniform reference marginal. -/
theorem refMarg_uniform {ω : Matrix (R × R) (R × R) ℂ} {M : Matrix (R × X) (R × Y) ℂ}
    (hP : IsPurif ω M)
    (hωR : ∀ a a', ∑ b, ω (a, b) (a', b) = if a = a' then ((1 / Fintype.card R : ℝ) : ℂ) else 0) :
    RefMarg M (fun _ => 1 / (Fintype.card R : ℝ)) := by
  intro a a'
  show _ = if a = a' then ((1 / Fintype.card R : ℝ) : ℂ) else 0
  rw [← hωR a a']
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => hP a b a' b

theorem tauNB_bounds {d ε : ℝ} (hd : 0 < d) (hε0 : 0 ≤ ε) (hdε : d * ε ≤ 1 / 64) :
    0 ≤ tauNB d ε ∧ tauNB d ε ≤ 4 * ε ∧ d * tauNB d ε ≤ 1 / 16 := by
  have h1 : Real.sqrt (d * ε) ≤ 1 / 8 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have h2 : Real.sqrt (2 * Real.sqrt (d * ε)) ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have hη0 := Real.sqrt_nonneg (2 * Real.sqrt (d * ε))
  have hden : 1 / 4 ≤ (1 - Real.sqrt (2 * Real.sqrt (d * ε))) ^ 2 := by nlinarith
  have hpos : 0 < (1 - Real.sqrt (2 * Real.sqrt (d * ε))) ^ 2 := by linarith
  have ht0 : 0 ≤ tauNB d ε := div_nonneg hε0 hpos.le
  have ht4 : tauNB d ε ≤ 4 * ε := by
    unfold tauNB; rw [div_le_iff₀ hpos]; nlinarith
  refine ⟨ht0, ht4, ?_⟩
  nlinarith

/-- **Theorem 4 (matrix form).** For a purification matrix `M` with uniform reference marginal and
Bell coefficient norm at least `1 - ε`, the spectral excess is at most `τ` and the entropy obeys the
two lower bounds of the theorem. -/
theorem thm4_purif (hR : 2 ≤ Fintype.card R) {M : Matrix (R × X) (R × Y) ℂ}
    (hM : RefMarg M (fun _ => 1 / (Fintype.card R : ℝ))) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hdε : (Fintype.card R : ℝ) * ε ≤ 1 / 64) (hC : 1 - ε ≤ frob (Bmat M)) :
    (∑ i, max (sv M i - 1 / Fintype.card R) 0 ≤ tauNB (Fintype.card R) ε) ∧
    negPLogP (1 / Fintype.card R + tauNB (Fintype.card R) ε) +
        (Fintype.card R - 2) * negPLogP (1 / Fintype.card R) +
        negPLogP (1 / Fintype.card R - tauNB (Fintype.card R) ε) ≤ S (M * Mᴴ) ∧
    log2 (Fintype.card R) - Fintype.card R * tauNB (Fintype.card R) ε ^ 2 /
        ((1 - (Fintype.card R : ℝ) ^ 2 * tauNB (Fintype.card R) ε ^ 2) * Real.log 2) ≤
      negPLogP (1 / Fintype.card R + tauNB (Fintype.card R) ε) +
        (Fintype.card R - 2) * negPLogP (1 / Fintype.card R) +
        negPLogP (1 / Fintype.card R - tauNB (Fintype.card R) ε) := by
  have hR0 : 0 < Fintype.card R := by omega
  have hd : (0 : ℝ) < Fintype.card R := by exact_mod_cast hR0
  obtain ⟨ht0, -, hdt⟩ := tauNB_bounds hd hε0 hdε
  have hex := excess_bound hR0 hM hε0 hdε hC
  have hsum : ∑ i, sv M i = 1 := sum_sv_eq_one hM (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hd.ne'])
  refine ⟨hex, ?_, Hw_lower hR ht0 (by linarith)⟩
  rw [S_MMH]
  exact entropy_excess (sv M) (sv_nonneg M) hsum hR ht0 (by linarith) hex

/-- **Theorem 4.** For every state `ω` on `R × R` with `ω_R = I/d` and Bell overlap at least
`1 - ε` (`dε ≤ 1/64`), every purification `M` has spectral excess at most `τ` and
`S(Ψ_{RX}) ≥ H(1/d + τ, 1/d, …, 1/d, 1/d - τ) ≥ log₂ d - dτ²/((1 - d²τ²) ln 2)`. -/
theorem thm4 (hR : 2 ≤ Fintype.card R) {ω : Matrix (R × R) (R × R) ℂ}
    (hωR : ∀ a a', ∑ b, ω (a, b) (a', b) = if a = a' then ((1 / Fintype.card R : ℝ) : ℂ) else 0)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hdε : (Fintype.card R : ℝ) * ε ≤ 1 / 64) (hΦ : 1 - ε ≤ bellOv ω)
    {M : Matrix (R × X) (R × Y) ℂ} (hP : IsPurif ω M) :
    (∑ i, max (sv M i - 1 / Fintype.card R) 0 ≤ tauNB (Fintype.card R) ε) ∧
    negPLogP (1 / Fintype.card R + tauNB (Fintype.card R) ε) +
        (Fintype.card R - 2) * negPLogP (1 / Fintype.card R) +
        negPLogP (1 / Fintype.card R - tauNB (Fintype.card R) ε) ≤ S (M * Mᴴ) ∧
    log2 (Fintype.card R) - Fintype.card R * tauNB (Fintype.card R) ε ^ 2 /
        ((1 - (Fintype.card R : ℝ) ^ 2 * tauNB (Fintype.card R) ε ^ 2) * Real.log 2) ≤
      negPLogP (1 / Fintype.card R + tauNB (Fintype.card R) ε) +
        (Fintype.card R - 2) * negPLogP (1 / Fintype.card R) +
        negPLogP (1 / Fintype.card R - tauNB (Fintype.card R) ε) := by
  have hR0 : 0 < Fintype.card R := by omega
  obtain ⟨h1, h2, h3⟩ := thm4_purif hR (refMarg_uniform hP hωR) hε0 hdε
    (by rw [frob_Bmat_eq hR0 hP]; exact hΦ)
  exact ⟨h1, h2, h3⟩

/-- **Theorem 4, entanglement-of-purification form.**  For a state `ω` (i.e. one admitting a
purification) with `ω_R = I/d` and Bell overlap at least `1 - ε`, `dε ≤ 1/64`:
`E_p(ω) ≥ H(1/d + τ, 1/d, …, 1/d, 1/d - τ) ≥ log₂ d - dτ²/((1 - d²τ²) ln 2)`. -/
theorem thm4_Ep (hR : 2 ≤ Fintype.card R) {ω : Matrix (R × R) (R × R) ℂ}
    (hωR : ∀ a a', ∑ b, ω (a, b) (a', b) = if a = a' then ((1 / Fintype.card R : ℝ) : ℂ) else 0)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hdε : (Fintype.card R : ℝ) * ε ≤ 1 / 64) (hΦ : 1 - ε ≤ bellOv ω)
    (hstate : ∃ (X Y : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Fintype Y)
      (_ : DecidableEq Y) (M : Matrix (R × X) (R × Y) ℂ), IsPurif ω M) :
    negPLogP (1 / Fintype.card R + tauNB (Fintype.card R) ε) +
        (Fintype.card R - 2) * negPLogP (1 / Fintype.card R) +
        negPLogP (1 / Fintype.card R - tauNB (Fintype.card R) ε) ≤ Ep ω ∧
    log2 (Fintype.card R) - Fintype.card R * tauNB (Fintype.card R) ε ^ 2 /
        ((1 - (Fintype.card R : ℝ) ^ 2 * tauNB (Fintype.card R) ε ^ 2) * Real.log 2) ≤
      negPLogP (1 / Fintype.card R + tauNB (Fintype.card R) ε) +
        (Fintype.card R - 2) * negPLogP (1 / Fintype.card R) +
        negPLogP (1 / Fintype.card R - tauNB (Fintype.card R) ε) := by
  obtain ⟨X₀, Y₀, i1, i2, i3, i4, M₀, hP₀⟩ := hstate
  refine ⟨?_, (thm4 hR hωR hε0 hdε hΦ hP₀).2.2⟩
  apply le_csInf
  · exact ⟨_, X₀, Y₀, i1, i2, i3, i4, M₀, hP₀, rfl⟩
  · rintro r ⟨X, Y, _, _, _, _, M, hM, rfl⟩
    exact (thm4 hR hωR hε0 hdε hΦ hM).2.1

end Thm4

section Thm5

variable {k : ℕ}

/-- The Kraus vector `ψ(f, g, j) = √w(f) K_j(g, f)` of a `k`-copy channel. -/
def psiK (w : (Fin k → Fin 2) → ℝ) (N : KChan (Fin k → Fin 2) (Fin k → Fin 2)) :
    (Fin k → Fin 2) × (Fin k → Fin 2) × Fin N.n → ℂ :=
  fun x => (Real.sqrt (w x.1) : ℂ) * N.K x.2.2 x.2.1 x.1

theorem omega_psiK (w : (Fin k → Fin 2) → ℝ) (N : KChan (Fin k → Fin 2) (Fin k → Fin 2))
    (f g f' g' : Fin k → Fin 2) :
    omega w N (f, g) (f', g') = ∑ j, psiK w N (f, g, j) * star (psiK w N (f', g', j)) := rfl

theorem nsq_psiK {w : (Fin k → Fin 2) → ℝ} (hw0 : ∀ f, 0 ≤ w f) (hw : ∑ f, w f = 1)
    (N : KChan (Fin k → Fin 2) (Fin k → Fin 2)) : nsq (psiK w N) = 1 := by
  have h : (nsq (psiK w N) : ℂ) = 1 := by
    rw [← ip_self, ip_apply]
    simp only [Fintype.sum_prod_type, psiK]
    have e : ∀ f, ∑ g, ∑ j, star ((Real.sqrt (w f) : ℂ) * N.K j g f) *
        ((Real.sqrt (w f) : ℂ) * N.K j g f) = (w f : ℂ) := by
      intro f
      have hk := kraus_diag_sum N f
      have hs : star (Real.sqrt (w f) : ℂ) * (Real.sqrt (w f) : ℂ) = (w f : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (hw0 f)]
      rw [Finset.sum_comm]
      calc ∑ j, ∑ g, star ((Real.sqrt (w f) : ℂ) * N.K j g f) * ((Real.sqrt (w f) : ℂ) * N.K j g f)
          = (star (Real.sqrt (w f) : ℂ) * (Real.sqrt (w f) : ℂ)) *
              ∑ j, ∑ g, N.K j g f * star (N.K j g f) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [star_mul']; ring
        _ = (w f : ℂ) := by rw [hs, hk, mul_one]
    simp only [e]
    rw [← Complex.ofReal_sum, hw, Complex.ofReal_one]
  exact_mod_cast h

/-- Per-copy fidelities are the Bell-projector overlaps of the Kraus vector. -/
theorem copyFid_psiK (N : KChan (Fin k → Fin 2) (Fin k → Fin 2)) (i : Fin k) :
    copyFid (qw (1 / 2)) (omega (prodW (qw (1 / 2)) k) N) i =
      (ip (pc i (psiK (prodW (qw (1 / 2)) k) N)) (psiK (prodW (qw (1 / 2)) k) N)).re := by
  set ψ := psiK (prodW (qw (1 / 2)) k) N
  have hh := uh_mul
  unfold copyFid
  congr 1
  rw [ip_apply]
  simp only [Fintype.sum_prod_type, omega_psiK]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  have key : ∀ a b : ℂ, uh * (a * b) * uh = b / star (2 : ℂ) * a := by
    intro a b
    rw [show star (2 : ℂ) = 2 from by simp]
    linear_combination (a * b) * hh
  by_cases h : f i = g i
  · simp only [psi_half, h, eq_self_iff_true, if_true, pc, star_uh]
    simp only [star_div₀, star_sum, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => key _ _
  · simp only [psi_half]
    simp [h, pc]

theorem ip_pB_psi {R J : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J] (ψ : R × R × J → ℂ) :
    ip (pB ψ) ψ = (∑ j, star (∑ c, ψ (c, c, j)) * ∑ c, ψ (c, c, j)) / (Fintype.card R : ℂ) := by
  rw [ip_apply]
  simp only [Fintype.sum_prod_type]
  have hg : ∀ f : R, ∑ g : R, ∑ j : J, star (pB ψ (f, g, j)) * ψ (f, g, j) =
      ∑ j, star (pB ψ (f, f, j)) * ψ (f, f, j) := by
    intro f
    rw [Finset.sum_eq_single f]
    · intro g _ hgf
      apply Finset.sum_eq_zero; intro j _
      simp [pB, Ne.symm hgf]
    · intro h; exact absurd (Finset.mem_univ f) h
  simp only [hg]
  have e : ∀ f j, pB ψ (f, f, j) = (∑ c : R, ψ (c, c, j)) / (Fintype.card R : ℂ) :=
    fun f j => if_pos rfl
  simp only [e, star_div₀]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  have : star (Fintype.card R : ℂ) = (Fintype.card R : ℂ) := by simp
  rw [this]; ring

theorem bellOv_psiK (N : KChan (Fin k → Fin 2) (Fin k → Fin 2)) (w : (Fin k → Fin 2) → ℝ) :
    bellOv (omega w N) = (ip (pB (psiK w N)) (psiK w N)).re := by
  unfold bellOv
  rw [ip_pB_psi]
  simp only [omega_psiK]
  have e : ∑ a, ∑ a', ∑ j, psiK w N (a, a, j) * star (psiK w N (a', a', j)) =
      ∑ j, (∑ c, psiK w N (c, c, j)) * star (∑ c, psiK w N (c, c, j)) := by
    calc ∑ a, ∑ a', ∑ j, psiK w N (a, a, j) * star (psiK w N (a', a', j))
        = ∑ a, ∑ j, ∑ a', psiK w N (a, a, j) * star (psiK w N (a', a', j)) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ j, ∑ a, ∑ a', psiK w N (a, a, j) * star (psiK w N (a', a', j)) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun j _ => by rw [star_sum, Finset.sum_mul_sum]
  rw [e]
  have hc : ((Fintype.card (Fin k → Fin 2) : ℝ) : ℂ) = (Fintype.card (Fin k → Fin 2) : ℂ) := by
    norm_cast
  rw [← hc, Complex.div_ofReal_re]
  congr 1
  rw [Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

theorem prodW_half_const (f : Fin k → Fin 2) :
    prodW (qw (1 / 2)) k f = 1 / (Fintype.card (Fin k → Fin 2) : ℝ) := by
  have h : ∀ a : Fin 2, qw (1 / 2) a = 1 / 2 := by intro a; fin_cases a <;> simp [qw] <;> norm_num
  rw [show (Fintype.card (Fin k → Fin 2) : ℝ) = 2 ^ k by simp [Fintype.card_fun]]
  simp only [prodW, h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [_root_.one_div_pow]

/-- The union bound applied to a `k`-copy channel: the Bell overlap is at least `1 - k·d̄`. -/
theorem bellOv_ge (hk : 0 < k) (N : KChan (Fin k → Fin 2) (Fin k → Fin 2)) :
    1 - k * avgDist (qw (1 / 2)) k N ≤ bellOv (omega (prodW (qw (1 / 2)) k) N) := by
  have hw0 : ∀ f, 0 ≤ prodW (qw (1 / 2)) k f :=
    prodW_nonneg (qw_nonneg (by norm_num) (by norm_num)) k
  have hw : ∑ f, prodW (qw (1 / 2)) k f = 1 := sum_prodW (sum_qw' _) k
  have hn := nsq_psiK hw0 hw N
  have hU := union_bound k (Fin N.n) (psiK (prodW (qw (1 / 2)) k) N)
  rw [nsq_sub_pB _ Fintype.card_pos, hn] at hU
  have hcf : ∀ i, (ip (pc i (psiK (prodW (qw (1 / 2)) k) N)) (psiK (prodW (qw (1 / 2)) k) N)).re =
      copyFid (qw (1 / 2)) (omega (prodW (qw (1 / 2)) k) N) i := fun i => (copyFid_psiK N i).symm
  simp only [hcf] at hU
  rw [bellOv_psiK]
  have : (k : ℝ) * avgDist (qw (1 / 2)) k N =
      ∑ i, (1 - copyFid (qw (1 / 2)) (omega (prodW (qw (1 / 2)) k) N) i) := by
    unfold avgDist
    have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [← mul_assoc, mul_one_div_cancel this, one_mul]
  linarith

/-- The identity channel on `k` qubits. -/
def idChan (k : ℕ) : KChan (Fin k → Fin 2) (Fin k → Fin 2) where
  n := 1
  K _ := 1
  tp := by simp

theorem pc_psiK_id (i : Fin k) :
    pc i (psiK (prodW (qw (1 / 2)) k) (idChan k)) = psiK (prodW (qw (1 / 2)) k) (idChan k) := by
  funext x
  obtain ⟨f, g, j⟩ := x
  have hw := prodW_half_const (k := k)
  simp only [pc, psiK, idChan, Matrix.one_apply, hw]
  by_cases hgf : g = f
  · subst hgf
    simp only [eq_self_iff_true, if_true, ite_true, Fin.sum_univ_two, mul_one]
    ring
  · by_cases hi : f i = g i
    · have hne : ∀ c, Function.update g i c ≠ Function.update f i c := by
        intro c hc; apply hgf; funext m
        by_cases hm : m = i
        · subst hm; exact hi.symm
        · have := congrFun hc m
          rwa [Function.update_of_ne hm, Function.update_of_ne hm] at this
      simp [hi, hne, hgf]
    · simp [hi, hgf]

theorem avgDist_idChan : avgDist (qw (1 / 2)) k (idChan k) = 0 := by
  have hw0 : ∀ f, 0 ≤ prodW (qw (1 / 2)) k f :=
    prodW_nonneg (qw_nonneg (by norm_num) (by norm_num)) k
  have hw : ∑ f, prodW (qw (1 / 2)) k f = 1 := sum_prodW (sum_qw' _) k
  have h1 : ∀ i, copyFid (qw (1 / 2)) (omega (prodW (qw (1 / 2)) k) (idChan k)) i = 1 := by
    intro i
    rw [copyFid_psiK, pc_psiK_id, ip_self, Complex.ofReal_re, nsq_psiK hw0 hw]
  unfold avgDist
  simp only [h1, sub_self, Finset.sum_const_zero, mul_zero]

theorem log2_pow2 (k : ℕ) : log2 (Fintype.card (Fin k → Fin 2) : ℝ) = k := by
  rw [log2, show (Fintype.card (Fin k → Fin 2) : ℝ) = 2 ^ k by simp [Fintype.card_fun],
    Real.log_pow]
  field_simp

/-- The `k`-letter lower bound: every feasible `k`-copy channel has
`E_p(ω) ≥ k(1 - 64D/(255 ln 2))` when `k 2^k D ≤ 1/64`. -/
theorem Ep_lower_k (hk : 1 ≤ k) {D : ℝ} (hD0 : 0 ≤ D) (hD : (k : ℝ) * 2 ^ k * D ≤ 1 / 64)
    (N : KChan (Fin k → Fin 2) (Fin k → Fin 2)) (hN : avgDist (qw (1 / 2)) k N ≤ D) :
    k * (1 - 64 / (255 * Real.log 2) * D) ≤ Ep (omega (prodW (qw (1 / 2)) k) N) := by
  have hcard : (Fintype.card (Fin k → Fin 2) : ℝ) = 2 ^ k := by simp [Fintype.card_fun]
  have hR2 : (2 : ℝ) ≤ Fintype.card (Fin k → Fin 2) := by
    rw [hcard]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hR : 2 ≤ Fintype.card (Fin k → Fin 2) := by exact_mod_cast hR2
  have hε0 : 0 ≤ (k : ℝ) * D := by positivity
  have hdε : (Fintype.card (Fin k → Fin 2) : ℝ) * ((k : ℝ) * D) ≤ 1 / 64 := by
    rw [hcard]
    calc (2 : ℝ) ^ k * (k * D) = k * 2 ^ k * D := by ring
      _ ≤ 1 / 64 := hD
  have hΦ : 1 - (k : ℝ) * D ≤ bellOv (omega (prodW (qw (1 / 2)) k) N) := by
    have h1 := bellOv_ge (by omega) N
    have h2 : (k : ℝ) * avgDist (qw (1 / 2)) k N ≤ k * D :=
      mul_le_mul_of_nonneg_left hN (by positivity)
    linarith
  have hd : (0 : ℝ) < Fintype.card (Fin k → Fin 2) := by linarith
  obtain ⟨ht0, ht4, hdt⟩ := tauNB_bounds hd hε0 hdε
  have hl := log_two_pos'
  apply le_Ep
  intro X Y _ _ _ _ M hP
  have hM : RefMarg M (fun _ => 1 / (Fintype.card (Fin k → Fin 2) : ℝ)) := by
    have h := refMarg_of_isPurif (prodW_nonneg (qw_nonneg (by norm_num) (by norm_num)) k) hP
    have hfun : prodW (qw (1 / 2)) k = fun _ => 1 / (Fintype.card (Fin k → Fin 2) : ℝ) :=
      funext prodW_half_const
    rwa [hfun] at h
  have hC : 1 - (k : ℝ) * D ≤ frob (Bmat M) := by
    rw [frob_Bmat_eq (by omega) hP]; exact hΦ
  obtain ⟨-, h2, h3⟩ := thm4_purif hR hM hε0 hdε hC
  have h4 := h3.trans h2
  rw [log2_pow2] at h4
  set d := (Fintype.card (Fin k → Fin 2) : ℝ)
  set τ := tauNB d ((k : ℝ) * D)
  have hdτ0 : 0 ≤ d * τ := by positivity
  have hdτ2 : d ^ 2 * τ ^ 2 ≤ 1 / 256 := by
    have := mul_le_mul hdt hdt hdτ0 (by norm_num)
    nlinarith
  have hden : 255 / 256 ≤ 1 - d ^ 2 * τ ^ 2 := by linarith
  have hτ2 : d * τ ^ 2 ≤ k * D / 4 := by
    have h5 : d * τ ^ 2 ≤ d * (4 * ((k : ℝ) * D)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht4 2) hd.le
    have h6 : d * (4 * ((k : ℝ) * D)) ^ 2 = 16 * (k * D) * (d * (k * D)) := by ring
    have h7 : 16 * ((k : ℝ) * D) * (d * (k * D)) ≤ 16 * (k * D) * (1 / 64) :=
      mul_le_mul_of_nonneg_left hdε (by positivity)
    linarith
  have hfrac : d * τ ^ 2 / ((1 - d ^ 2 * τ ^ 2) * Real.log 2) ≤
      (k * D / 4) / ((255 / 256) * Real.log 2) := by
    apply div_le_div₀ (by positivity) hτ2 (by positivity)
    exact mul_le_mul_of_nonneg_right hden hl.le
  have e : (k * D / 4) / ((255 / 256) * Real.log 2) = k * (64 / (255 * Real.log 2) * D) := by
    field_simp; ring
  rw [e] at hfrac
  have e2 : (k : ℝ) * (1 - 64 / (255 * Real.log 2) * D) =
      k - k * (64 / (255 * Real.log 2) * D) := by ring
  rw [e2]
  linarith

/-- `R_Q(1/2, D) ≤ 1 - 4D/3` on `[0, 3/4]`, from the cited coding theorem and convexity. -/
theorem RQ_half_le (hDHW : DHWAchievability) (hConv : RQConvexity) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : D ≤ 3 / 4) : RQ (qw (1 / 2)) D ≤ 1 - 4 / 3 * D := by
  have hw0 := qw_nonneg (p := 1 / 2) (by norm_num) (by norm_num)
  have hR := fun D (h0 : 0 ≤ D) (h1 : D < 1) => hDHW (Fin 2) (qw (1 / 2)) hw0 (sum_qw' _) 1
    le_rfl D h0 h1
  have hE : ∀ D, 0 ≤ D → D < 1 → RQ (qw (1 / 2)) D ≤ dampingCurve (1 / 2) D := by
    intro D h0 h1
    have := hR D h0 h1
    simp only [Nat.cast_one, div_one] at this
    exact this.trans (E1_le_dampingCurve (le_refl _) (by norm_num) h0)
  have h0 : RQ (qw (1 / 2)) 0 ≤ 1 := by
    have := hE 0 le_rfl (by norm_num)
    rw [dampingCurve, if_pos (by norm_num), dampingPopulation_zero (by norm_num)] at this
    have hb : binaryEntropy (1 - 1 / 2) = 1 := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, binaryEntropy,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, negPLogP_half]; norm_num
    linarith
  have h34 : RQ (qw (1 / 2)) (3 / 4) ≤ 0 := by
    have := hE (3 / 4) (by norm_num) (by norm_num)
    rwa [dampingCurve_of_ge (by norm_num) (by norm_num)] at this
  have hc := (hConv (Fin 2) (qw (1 / 2)) hw0 (sum_qw' _)).2
    (Set.mem_Ici.mpr le_rfl) (show (3 / 4 : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr (by norm_num))
    (show (0 : ℝ) ≤ 1 - 4 / 3 * D by linarith) (show (0 : ℝ) ≤ 4 / 3 * D by linarith)
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add] at hc
  rw [show 4 / 3 * D * (3 / 4) = D by ring] at hc
  have e1 := mul_le_mul_of_nonneg_left h0 (show (0 : ℝ) ≤ 1 - 4 / 3 * D by linarith)
  have e2 := mul_le_mul_of_nonneg_left h34 (show (0 : ℝ) ≤ 4 / 3 * D by linarith)
  linarith

/-- **Theorem 5.** For every `K ≥ 1` and `0 < D ≤ 1/(64 K 2^K)`:
`R_Q(1/2, D) ≤ 1 - 4D/3 < 1 - 64D/(255 ln 2) ≤ E_k(1/2, D)/k` for all `1 ≤ k ≤ K`
(given the cited coding theorem and time-sharing convexity). -/
theorem thm5 (hDHW : DHWAchievability) (hConv : RQConvexity) {K : ℕ} (hK : 1 ≤ K) {D : ℝ}
    (hD0 : 0 < D) (hD : D ≤ 1 / (64 * K * 2 ^ K)) :
    RQ (qw (1 / 2)) D ≤ 1 - 4 / 3 * D ∧
      1 - 4 / 3 * D < 1 - 64 / (255 * Real.log 2) * D ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ K → 1 - 64 / (255 * Real.log 2) * D ≤ Eq (1 / 2) k D / k := by
  have hl := log_two_certificate.1
  have hK0 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hpos : (0 : ℝ) < 64 * K * 2 ^ K := by positivity
  have hKD : (K : ℝ) * 2 ^ K * D ≤ 1 / 64 := by
    rw [le_div_iff₀ hpos] at hD
    have e : (K : ℝ) * 2 ^ K * D = D * (64 * K * 2 ^ K) / 64 := by ring
    rw [e]; linarith
  have hD34 : D ≤ 3 / 4 := by
    have : (1 : ℝ) ≤ K * 2 ^ K := by
      have : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
      nlinarith
    nlinarith
  refine ⟨RQ_half_le hDHW hConv hD0.le hD34, ?_, ?_⟩
  · have hlp : (0 : ℝ) < Real.log 2 := by linarith
    have : 64 / (255 * Real.log 2) < 4 / 3 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    nlinarith
  · intro k hk hkK
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hkD : (k : ℝ) * 2 ^ k * D ≤ 1 / 64 := by
      have h1 : (k : ℝ) ≤ K := by exact_mod_cast hkK
      have h2 : (2 : ℝ) ^ k ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hkK
      have : (k : ℝ) * 2 ^ k ≤ K * 2 ^ K := mul_le_mul h1 h2 (by positivity) (by positivity)
      nlinarith
    have hE : (k : ℝ) * (1 - 64 / (255 * Real.log 2) * D) ≤ Eq (1 / 2) k D := by
      unfold Eq
      apply le_Ek
      · exact ⟨idChan k, by rw [avgDist_idChan]; exact hD0.le⟩
      · intro N hN
        exact Ep_lower_k hk hD0.le hkD N hN
    rw [le_div_iff₀ hk0, show (1 - 64 / (255 * Real.log 2) * D) * (k : ℝ) =
      k * (1 - 64 / (255 * Real.log 2) * D) by ring]
    exact hE

/-- **Theorem 5, final clause.** No fixed blocklength `K ≥ 1` has
`R_Q(1/2, D) = E_K(1/2, D)/K` for all `D ∈ (0, 3/4)`. -/
theorem thm5_no_fixed_K (hDHW : DHWAchievability) (hConv : RQConvexity) {K : ℕ} (hK : 1 ≤ K) :
    ∃ D ∈ Set.Ioo (0 : ℝ) (3 / 4), RQ (qw (1 / 2)) D < Eq (1 / 2) K D / K := by
  have hpos : (0 : ℝ) < 64 * K * 2 ^ K := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    positivity
  have hge : (64 : ℝ) ≤ 64 * K * 2 ^ K := by
    have h1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have h2 : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
    nlinarith
  refine ⟨1 / (64 * K * 2 ^ K), ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_lt_iff₀ hpos]; linarith
  · obtain ⟨h1, h2, h3⟩ := thm5 hDHW hConv hK (D := 1 / (64 * K * 2 ^ K)) (by positivity) le_rfl
    linarith [h3 K hK le_rfl]

end Thm5

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
