import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

/-- A q-ary entropy profile with the affine contribution of a fixed jet allocation. -/
noncomputable def affineMargin (q : ℕ) (c s x : ℝ) := Real.qaryEntropy q x + c + s * x

theorem affineMargin_nonneg_of_endpoints {q : ℕ} {c s lo hi x : ℝ}
    (hlo : lo ∈ Icc (0 : ℝ) 1) (hhi : hi ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc lo hi)
    (h₀ : 0 < affineMargin q c s lo) (h₁ : 0 < affineMargin q c s hi) :
    0 < affineMargin q c s x := by
  have haff : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun z => c + s * z) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x _ y _ a b _ _ hab
    simp only [smul_eq_mul]
    apply le_of_eq
    calc
      a * (c + s * x) + b * (c + s * y) = c * (a + b) + s * (a * x + b * y) := by ring
      _ = _ := by rw [hab, mul_one]
  have hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) (affineMargin q c s) := by
    have he : affineMargin q c s = Real.qaryEntropy q + fun x => c + s * x := by
      funext x
      simp only [affineMargin, Pi.add_apply, add_assoc]
    rw [he]
    exact (Real.strictConcaveOn_qaryEntropy (q := q)).concaveOn.add haff
  exact (lt_min h₀ h₁).trans_le (hf.min_le_of_mem_Icc hlo hhi hx)

/-- The feasible dimension range and drift remain strict throughout a
certified interval of relative distances in Theorem 1(a). -/
theorem admissibleDrift_of_endpoints {q : ℕ} (hq : 2 ≤ q)
    {L h e₀ e₁ lo hi d : ℝ} (hL : 0 < L)
    (hlo : lo ∈ Ioo 0 (1 - 1 / (q : ℝ))) (hhi : hi ∈ Ioo 0 (1 - 1 / (q : ℝ)))
    (hd : d ∈ Icc lo hi) :
    let a₀ (x : ℝ) := (13 / 6 : ℝ) - (Real.qaryEntropy q x + h) / L
    let E (x : ℝ) := e₀ + e₁ * x
    a₀ hi > 1 / 3 → a₀ lo < 2 → a₀ lo < E lo → a₀ hi < E hi →
    a₀ d ∈ Ioo (1 / 3) 2 ∧ a₀ d < E d := by
  dsimp only
  intro ha₁ ha₂ hE₀ hE₁
  let A (x : ℝ) := (13 / 6 : ℝ) - (Real.qaryEntropy q x + h) / L
  let E (x : ℝ) := e₀ + e₁ * x
  change 1 / 3 < A hi at ha₁
  change A lo < 2 at ha₂
  change A lo < E lo at hE₀
  change A hi < E hi at hE₁
  change A d ∈ Ioo (1 / 3) 2 ∧ A d < E d
  have hd' : d ∈ Icc 0 (1 - 1 / (q : ℝ)) := ⟨hlo.1.le.trans hd.1, hd.2.trans hhi.2.le⟩
  have hm := (Real.qaryEntropy_strictMonoOn hq).monotoneOn
  have ha₀d : A d ≤ A lo := by
    have he := hm ⟨hlo.1.le, hlo.2.le⟩ hd' hd.1
    have he' : Real.qaryEntropy q lo + h ≤ Real.qaryEntropy q d + h := by linarith only [he]
    dsimp [A]
    exact sub_le_sub_left (div_le_div_of_nonneg_right he' hL.le) _
  have had₁ : A hi ≤ A d := by
    have he := hm hd' ⟨hhi.1.le, hhi.2.le⟩ hd.2
    have he' : Real.qaryEntropy q d + h ≤ Real.qaryEntropy q hi + h := by linarith only [he]
    dsimp [A]
    exact sub_le_sub_left (div_le_div_of_nonneg_right he' hL.le) _
  have htop : 1 - 1 / (q : ℝ) ≤ 1 := by
    have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    linarith [one_div_pos.mpr hq']
  have heq (x : ℝ) : L * (E x - A x) =
      affineMargin q (h + L * (e₀ - 13 / 6)) (L * e₁) x := by
    dsimp [A, E, affineMargin]
    field_simp [hL.ne']
    <;> ring
  have hpos : 0 < L * (E d - A d) := by
    rw [heq d]
    apply affineMargin_nonneg_of_endpoints ⟨hlo.1.le, hlo.2.le.trans htop⟩
      ⟨hhi.1.le, hhi.2.le.trans htop⟩ hd
    · rw [← heq lo]
      exact mul_pos hL (sub_pos.mpr hE₀)
    · rw [← heq hi]
      exact mul_pos hL (sub_pos.mpr hE₁)
  exact ⟨⟨ha₁.trans_le had₁, ha₀d.trans_lt ha₂⟩,
    sub_pos.mp (pos_of_mul_pos_right hpos hL.le)⟩

private theorem entropyDeriv_hasDerivAt (q : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (Real.qaryEntropy q)) (-1 / (x * (1 - x))) x := by
  have hx₀ : x ≠ 0 := hx.1.ne'
  have hx₁ : x ≠ 1 := hx.2.ne
  have hx₂ : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hlog := (((hasDerivAt_id x).const_sub 1).log hx₂).const_add
    (Real.log ((q : ℝ) - 1))
  have hd := hlog.sub ((hasDerivAt_id x).log hx₀)
  have hd' : HasDerivAt (fun y : ℝ =>
      Real.log ((q : ℝ) - 1) + Real.log (1 - y) - Real.log y)
      (-1 / (x * (1 - x))) x := by
    convert hd using 1
    · rfl
    · simp only [id_eq]
      field_simp [hx₀, hx₂]
      <;> ring
  apply hd'.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx₀, eventually_ne_nhds hx₁] with y hy₀ hy₁
  exact Real.deriv_qaryEntropy hy₀ hy₁

private theorem adjustedMargin_deriv (q : ℕ) (c s : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y => affineMargin q c s y + 2 * y ^ 2)
      (deriv (Real.qaryEntropy q) x + s + 4 * x) x := by
  have ha := ((Real.differentiableAt_qaryEntropy (q := q) hx.1.ne' hx.2.ne).hasDerivAt.const_add c).add
    ((hasDerivAt_id x).const_mul s)
  have hb := (hasDerivAt_pow 2 x).const_mul (2 : ℝ)
  convert ha.add hb using 1
  · funext y
    simp only [Pi.add_apply, id_eq, affineMargin]
    ring
  · norm_num
    <;> ring

private theorem adjustedMargin_second (q : ℕ) (c s : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (fun y => affineMargin q c s y + 2 * y ^ 2))
      (-1 / (x * (1 - x)) + 4) x := by
  have ha := (entropyDeriv_hasDerivAt q hx).add_const s
  have hb := (hasDerivAt_id x).const_mul (4 : ℝ)
  have hh : HasDerivAt (fun y => deriv (Real.qaryEntropy q) y + s + 4 * y)
      (-1 / (x * (1 - x)) + 4) x := by
    simpa only [Pi.add_def, id_eq, mul_one] using ha.add hb
  apply hh.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact (adjustedMargin_deriv q c s hy).deriv

/-- The global quadratic tangent bound used to turn the finite sign
certificates in Theorem 2 into bounds at every relative distance. -/
theorem affineMargin_global_upper {q : ℕ} (c s : ℝ) {x d : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hd : d ∈ Ioo (0 : ℝ) 1) :
    affineMargin q c s x ≤
      affineMargin q c s d + (deriv (Real.qaryEntropy q) d + s) ^ 2 / 8 := by
  let A (y : ℝ) := affineMargin q c s y + 2 * y ^ 2
  have hc : ConcaveOn ℝ (Ioo (0 : ℝ) 1) A := by
    apply concaveOn_of_deriv2_nonpos' (convex_Ioo 0 1)
    · exact fun y hy => (adjustedMargin_deriv q c s hy).differentiableAt.differentiableWithinAt
    · exact fun y hy => (adjustedMargin_second q c s hy).differentiableAt.differentiableWithinAt
    · intro y hy
      change deriv (deriv A) y ≤ 0
      rw [(adjustedMargin_second q c s hy).deriv]
      have hypos : 0 < y * (1 - y) := mul_pos hy.1 (sub_pos.mpr hy.2)
      have hbound : y * (1 - y) ≤ 1 / 4 := by nlinarith [sq_nonneg (y - 1/2)]
      have hh : (-1 : ℝ) / (y * (1 - y)) ≤ -4 := (div_le_iff₀ hypos).mpr (by linarith)
      linarith
  have ht : HasDerivAt A (deriv (Real.qaryEntropy q) d + s + 4 * d) d :=
    adjustedMargin_deriv q c s hd
  have htan : A x ≤ A d + (deriv (Real.qaryEntropy q) d + s + 4 * d) * (x - d) := by
    rcases lt_trichotomy x d with h | rfl | h
    · have hs := hc.le_slope_of_hasDerivAt hx hd h ht
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
      nlinarith only [hs]
    · simp
    · have hs := hc.slope_le_of_hasDerivAt hd hx h ht
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
      linarith
  dsimp [A] at htan
  nlinarith only [htan, sq_nonneg (2*(x-d) - (deriv (Real.qaryEntropy q) d + s)/2)]

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
