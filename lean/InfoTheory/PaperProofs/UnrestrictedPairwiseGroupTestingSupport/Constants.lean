import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.Marks

/-!
# The constants of the paper and the scalar hypotheses of Lemma 1

`q = 1-p`, `u = q/(1+q)`, `c = (2-q²)/(1+q)`, `K = (1-c)/(1+q)`, `B = c - h₂(p) + t q`,
`D = L₁(u) + (1-u) B`, `J = B - t - g'(u)`, `A = q²(D - 2t - g'(q²))`,
`x = q²(N-D)/(N-Dq²)`, `v = u + (q-u) D/N`.
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Real

noncomputable section

def qq (p : ℝ) : ℝ := 1 - p
def uu (p : ℝ) : ℝ := (1 - p) / (1 + (1 - p))
def cc (p : ℝ) : ℝ := (2 - (1 - p) ^ 2) / (1 + (1 - p))
/-- `W = 1 - c` (called `H` in the certificate script). -/
def Wc (p : ℝ) : ℝ := 1 - cc p
def KK (p : ℝ) : ℝ := Wc p / (1 + (1 - p))
def Bc (p t : ℝ) : ℝ := cc p - h2 p + t * (1 - p)
def Dc (p t : ℝ) : ℝ := Lk 1 t (uu p) + (1 - uu p) * Bc p t
def Jc (p t : ℝ) : ℝ := Bc p t - t - g' (uu p)
def Ac (p t : ℝ) : ℝ := (1 - p) ^ 2 * (Dc p t - 2 * t - g' ((1 - p) ^ 2))
def xc (p t N : ℝ) : ℝ := (1 - p) ^ 2 * (N - Dc p t) / (N - Dc p t * (1 - p) ^ 2)
def vc (p t N : ℝ) : ℝ := uu p + ((1 - p) - uu p) * Dc p t / N

/-- The mark weights `(B, D, M, N)`. -/
def wts (p t M N : ℝ) : Wts := ⟨Bc p t, Dc p t, M, N⟩

/-- Retention constant `Q = .72` of the tail estimate. -/
def Qc : ℝ := 72 / 100

end

/-- Scalar inequalities used by Lemma 1 (all are among, or are implied by, the certified list of
Lemma 3, together with elementary facts about Table IV). -/
structure L1Hyp (p t M N ρ z : ℝ) : Prop where
  p_pos : 0 < p
  p_lt : p < 1
  q_sq_le : (1 - p) ^ 2 ≤ 1 / 2
  q_le_Q : 1 - p ≤ Qc
  t_nonneg : 0 ≤ t
  M_le : M ≤ 46 / 100
  N_le : N ≤ 46 / 100
  rho_pos : 0 < ρ
  rho_lt : ρ < 1
  z_pos : 0 < z
  z_lt : z < 1
  /- certified signs -/
  B_tq : 0 < Bc p t - t * (1 - p)
  D_pos : 0 < Dc p t
  M_B : 0 < M - Bc p t
  N_D : 0 < N - Dc p t
  single_slope : 0 < M - (1 - p) * (g' ρ + t)
  J_pos : 0 < Jc p t
  pairJ1 : 0 < N - ((1 - p) - uu p) * Jc p t - p * M
  pairJ2 : 0 < N + uu p * Jc p t - M
  A1 : 0 < Ac p t + 2 * uu p * M
  A2 : 0 < Ac p t + M - N
  corner_slope1 : 0 < -g' z - 2 * t
  corner_slope2 : 0 < g' z + 2 * t + N / (1 - p) ^ 2 - Dc p t
  corner_val : 0 < ell z (xc p t N) + 2 * t * xc p t N - Bc p t
  single_intercept : 0 ≤ ell ρ (1 - p) + t * (1 - p) - Bc p t
  D_B : 0 < Dc p t - Bc p t
  D_small : 0 < 7 / 100 - Dc p t
  drop1_slope : 0 < -(g' ((1 - p) * vc p t N) + 2 * t)
  drop1_val : 0 < g ((1 - p) * vc p t N) + 2 * t * ((1 - p) * vc p t N) - 2 * Dc p t
  drop2_slope : 0 < -(g' ((1 - p) ^ 2 * vc p t N) + 3 * t)
  drop2_val : 0 < g ((1 - p) ^ 2 * vc p t N) + 3 * t * ((1 - p) ^ 2 * vc p t N) - 3 * Dc p t
  drop3_slope : 0 < -(g' ((1 - p) ^ 3) + 3 * t)
  drop3_val : 0 < g ((1 - p) ^ 3) + 3 * t * (1 - p) ^ 3 - 3 * Bc p t
  drop4_slope : 0 < -(g' ((1 - p) ^ 4) + 4 * t)
  drop4_val : 0 < g ((1 - p) ^ 4) + 4 * t * (1 - p) ^ 4 - 4 * Dc p t
  large : ∀ k : ℕ, 5 ≤ k → k ≤ 10 → (k : ℝ) * Dc p t ≤ g ((1 - p) ^ k)
  tail : 11 * (7 / 100 * Qc ^ 11 + 46 / 100 * Qc ^ 10) ≤ g (Qc ^ 11)

namespace L1Hyp

variable {p t M N ρ z : ℝ} (h : L1Hyp p t M N ρ z)
include h

lemma q_pos : 0 < 1 - p := by linarith [h.p_lt]
lemma q_lt : 1 - p < 1 := by linarith [h.p_pos]
lemma B_pos : 0 < Bc p t := by nlinarith [h.B_tq, h.t_nonneg, h.q_pos]
lemma good : (wts p t M N).Good :=
  ⟨h.B_pos, by have := h.D_B; simp [wts]; linarith, by have := h.M_B; simp [wts]; linarith,
    by have := h.N_D; simp [wts]; linarith⟩
lemma u_pos : 0 < uu p := by unfold uu; have := h.q_pos; positivity
lemma u_lt_q : uu p < 1 - p := by
  unfold uu; have := h.q_pos; have := h.p_pos
  rw [div_lt_iff₀ (by linarith)]; nlinarith
lemma N_pos : 0 < N := by linarith [h.N_D, h.D_pos]
lemma M_pos : 0 < M := by linarith [h.M_B, h.B_pos]

end L1Hyp

end InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting
