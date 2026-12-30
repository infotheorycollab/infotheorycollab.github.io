import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiWardenCharacteristic

/-! Theorem 1, Step 3. Gaussian approximation of the characteristic
function of the actual centered warden statistic in each fixed direction. -/

open InfoTheory Finset Real Filter
open scoped InnerProductSpace Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {Z I : Type*} [Fintype Z] {n : ℕ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Characteristic function centered at the expectation under P. -/
def multiWardenChar (P : ProbDist Z) (G : Z → H) (t : H) : ℂ :=
  let m := ∑ a, P.pmf a • G a
  ∑ z, (P.pmf z : ℂ) * Complex.exp ((⟪t,G z - m⟫_ℝ : ℂ) * Complex.I)

theorem multiWardenScore_char (R : Fin n → ProbDist Z) (G : Z → H) (t : H)
    (hn : 0 < n) {B : ℝ} (h0 : 0 ≤ B) (hb : B ≤ √(n:ℝ))
    (hB : ∀ i z, |⟪t,G z - ∑ a, (R i).pmf a • G a⟫_ℝ| ≤ B) :
    let P := trueWordLaw R
    let S : (Fin n → Z) → H := multiWardenScore G
    let V := multiWardenCov P S t t
    ‖multiWardenChar P S t - Complex.exp ((-(V/2) : ℝ) : ℂ)‖ ≤ 2 * B^3 / √(n:ℝ) := by
  intro P S V
  let μ := fun i => ∑ z, (R i).pmf z • G z
  let f := fun i z => ⟪t,G z - μ i⟫_ℝ / √(n:ℝ)
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hp
  have hf (i z) : |f i z| ≤ B / √(n:ℝ) := by
    unfold f
    rw [abs_div,abs_of_pos hs]
    exact div_le_div_of_nonneg_right (hB i z) hs.le
  have hm (i) : ∑ z, (R i).pmf z * f i z = 0 := by
    simp only [f, ← mul_div_assoc, ← sum_div, ← real_inner_smul_right, ← inner_sum,
      smul_sub, sum_sub_distrib, ← sum_smul, ProbDist.sum_one, one_smul, μ,
      sub_self, inner_zero_right, zero_div]
  have hmean : (∑ x, P.pmf x • S x) = (√(n:ℝ))⁻¹ • ∑ i, μ i :=
    (multiWardenScore_moments R G hn (B := ∑ a, ‖G a‖^2)
      (fun z => single_le_sum (f := fun a => ‖G a‖^2)
        (fun _ _ => sq_nonneg _) (mem_univ z))).1
  have he (x : Fin n → Z) :
      ⟪t,S x - ∑ y, P.pmf y • S y⟫_ℝ = ∑ i, f i (x i) := by
    rw [hmean]
    unfold S multiWardenScore f
    rw [← smul_sub,← sum_sub_distrib,real_inner_smul_right,inner_sum,
      ← sum_div,div_eq_inv_mul]
  have hv : V = ∑ i, ∑ z, (R i).pmf z * (f i z)^2 := by
    unfold V P S
    rw [multiWardenScore_cov _ _ hn]
    simp only [f,div_pow,Real.sq_sqrt hp.le,← mul_div_assoc,← sum_div,
      multiWardenCov,μ]
    simp only [sq]
  have h := multiWardenProduct_char R f (div_nonneg h0 hs.le)
    ((div_le_one hs).mpr hb) hf hm
  unfold multiWardenChar
  simp only [he,hv]
  refine h.trans_eq ?_
  conv_lhs => lhs; rw [← Real.sq_sqrt hp.le]
  field_simp <;> ring

private theorem wardenCovScale (P : ProbDist Z) (G : Z → H) (t : H)
    {a : ℝ} (ha : 0 < a) :
    multiWardenCov P G t t = a^2 * multiWardenCov P G (a⁻¹ • t) (a⁻¹ • t) := by
  simp only [multiWardenCov,real_inner_smul_left,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  field_simp <;> ring

/-- Uniform convergence at any fixed frequency, on words with at most
K√n active positions. The target exponent on the centered subspace is
−‖t‖²/2 by multiWardenEval_cov. -/
theorem multiWarden_char_uniform [DecidableEq Z] [Fintype I]
    (P : Option I → ProbDist Z) (t : EuclideanSpace ℝ Z) (K : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    let Q := P none
    let G := multiWardenEval Q
    let V := multiWardenCov Q G t t
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → Option I,
      ((univ.filter fun j => (x j).isSome).card:ℝ) ≤ K * √(n:ℝ) →
      ‖multiWardenChar (trueWordLaw (P ∘ x)) (multiWardenScore G) t -
        Complex.exp ((-(V/2) : ℝ) : ℂ)‖ < ε := by
  intro Q G V
  let g := fun y : ℝ => Complex.exp ((-(y/2) : ℝ) : ℂ)
  have hg : ContinuousAt g V := by unfold g; fun_prop
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hg _ (half_pos hε)
  obtain ⟨C,hC,hcov⟩ := multiWarden_covariance P
  let a := ‖t‖ + 1
  let u := a⁻¹ • t
  have ha : 0 < a := by unfold a; positivity
  have hu : ‖u‖ ≤ 1 := by
    rw [show u = a⁻¹ • t from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),
      ← div_eq_inv_mul,div_le_one ha]
    unfold a
    linarith
  let L := fun i z => |⟪t,G z - ∑ b, (P i).pmf b • G b⟫_ℝ|
  let B := ∑ i, ∑ z, L i z
  have hl (i) : 0 ≤ ∑ z, L i z := sum_nonneg fun _ _ => abs_nonneg _
  have h0 : 0 ≤ B := sum_nonneg fun i _ => hl i
  have hB (i z) : L i z ≤ B :=
    (single_le_sum (f := L i) (fun _ _ => abs_nonneg _) (mem_univ z)).trans
      (single_le_sum (f := fun j => ∑ b, L j b) (fun j _ => hl j) (mem_univ i))
  have hs : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := (tendsto_const_nhds (x := 2 * B^3)).div_atTop hs
  have h2 := (tendsto_const_nhds (x := a^2 * C * K)).div_atTop hs
  filter_upwards [eventually_gt_atTop (0:ℕ),hs.eventually (eventually_ge_atTop B),
    h1.eventually (gt_mem_nhds (half_pos hε)),h2.eventually (gt_mem_nhds hδ)]
      with n hn hb he hf
  intro x hx
  let R := trueWordLaw (P ∘ x)
  let S : (Fin n → Z) → EuclideanSpace ℝ Z := multiWardenScore G
  let W := multiWardenCov R S t t
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hw : dist W V < δ := by
    rw [Real.dist_eq]
    unfold W V
    rw [wardenCovScale R S t ha,wardenCovScale Q G t ha,← mul_sub,abs_mul,
      abs_of_nonneg (sq_nonneg a)]
    refine lt_of_le_of_lt ?_ hf
    refine (mul_le_mul_of_nonneg_left (hcov n hn x u u hu hu) (sq_nonneg a)).trans ?_
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx hC) hp.le) (sq_nonneg a)).trans_eq ?_
    conv_lhs => rhs; rhs; rw [← Real.sq_sqrt hp.le]
    have hs' := Real.sqrt_pos.mpr hp
    field_simp <;> ring
  have hw' : ‖g W - g V‖ < ε/2 := by
    rw [← dist_eq_norm]
    exact hd hw
  have hh : ‖multiWardenChar R S t - g W‖ < ε/2 :=
    lt_of_le_of_lt (multiWardenScore_char (P ∘ x) G t hn h0 hb
      (fun i z => hB (x i) z)) he
  exact (norm_sub_le_norm_sub_add_norm_sub _ (g W) _).trans_lt
    ((add_lt_add hh hw').trans_eq (add_halves ε))

end

open Lean in
run_cmd do
  for decl in [``multiWardenScore_char, ``wardenCovScale, ``multiWarden_char_uniform] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
