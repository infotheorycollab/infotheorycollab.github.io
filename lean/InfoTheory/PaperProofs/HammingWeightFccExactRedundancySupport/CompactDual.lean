module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Tents
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Compactness for the dual Fourier transforms via the first moment -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Complex Real Set
open scoped Topology FourierTransform NNReal
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line
variable {f F : ℝ → ℝ}

theorem Pair.cosine (hf : Pair f F) (u : ℝ) :
    F u = ∫ x, Real.cos (-2*π*x*u) * f x := by
  have h := congrArg re (congrFun hf.ft u)
  have hi : Integrable (fun x : ℝ => cexp (↑(-2 * π * x * u) * I) • cm f x) := by
    apply (cInt hf.int).bdd_mul (c := 1) (by fun_prop)
    exact ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le
  rw [Real.fourier_real_eq_integral_exp_smul] at h
  change RCLike.re (_ : ℂ) = F u at h
  rw [← integral_re hi] at h
  simpa only [RCLike.re_to_complex,cm,smul_eq_mul,Complex.mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,Complex.exp_ofReal_mul_I_re] using h.symm

theorem cos_int (hf : Integrable f) (u : ℝ) :
    Integrable (fun x => Real.cos (-2*π*x*u)*f x) :=
  hf.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun x => Real.abs_cos_le_one _)

theorem Dual.lip (hf : Dual f F) (u v : ℝ) :
    dist (F u) (F v) ≤ 2*π*moment f * dist u v := by
  rw [Real.dist_eq,hf.cosine u,hf.cosine v,
    ← integral_sub (cos_int hf.int _) (cos_int hf.int _)]
  calc
    _ ≤ ∫ x, |Real.cos (-2*π*x*u)*f x - Real.cos (-2*π*x*v)*f x| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ x, (2*π*dist u v) * (|x| * f x) := by
      refine integral_mono ((cos_int hf.int u).sub (cos_int hf.int v)).abs
        (hf.finite.const_mul _) ?_
      intro x
      dsimp
      rw [← sub_mul,abs_mul,abs_of_nonneg (hf.pos x)]
      apply (mul_le_mul_of_nonneg_right (Real.abs_cos_sub_cos_le _ _) (hf.pos x)).trans
      rw [← mul_sub,abs_mul,abs_mul,abs_mul,abs_of_pos Real.pi_pos,Real.dist_eq]
      norm_num
      exact le_of_eq (by ring)
    _ = _ := by rw [integral_const_mul,moment]; ring

theorem Dual.range (hf : Dual f F) (x : ℝ) : F x ∈ Icc 0 1 := by
  have h := hf.bound x
  simpa only [mem_Icc,Real.norm_eq_abs,abs_of_nonneg (hf.pos _),abs_of_nonneg (hf.freq _),
    hf.mass, hf.freq x, true_and] using h

theorem compact_lip {k : ℝ} (hk : 0 < k) : IsCompact {f : C(ℝ,ℝ) |
    (∀ x, f x ∈ Icc 0 1) ∧ ∀ x y, dist (f x) (f y) ≤ k*dist x y} := by
  let S := {f : C(ℝ,ℝ) | (∀ x, f x ∈ Icc 0 1) ∧ ∀ x y, dist (f x) (f y) ≤ k*dist x y}
  apply ArzelaAscoli.isCompact_of_equicontinuous S
  · have he : ContinuousMap.toFun '' S =
        ((univ : Set ℝ).pi (fun _ => Icc 0 (1:ℝ))) ∩
          ⋂ x, ⋂ y, {f : ℝ → ℝ | dist (f x) (f y) ≤ k*dist x y} := by
      ext f
      simp only [mem_inter_iff,Set.mem_pi,mem_univ,forall_const,mem_iInter,mem_ofPred_eq]
      constructor
      · rintro ⟨g,hg,rfl⟩
        exact hg
      · intro h
        have hl : LipschitzWith ⟨k,hk.le⟩ f := LipschitzWith.of_dist_le_mul h.2
        exact ⟨⟨f,hl.continuous⟩,h,rfl⟩
    rw [he]
    apply (isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ((continuous_apply x).dist (continuous_apply y)) continuous_const
  · intro x U hU
    obtain ⟨ε,hε,he⟩ := Metric.mem_uniformity_dist.mp hU
    filter_upwards [Metric.ball_mem_nhds x (div_pos hε hk)] with y hy
    intro i
    apply he
    apply (i.property.2 x y).trans_lt
    rw [mul_comm,dist_comm]
    exact (lt_div_iff₀ hk).mp hy

structure Minimizing (u U : ℕ → ℝ → ℝ) (F : ℝ → ℝ) (a : ℝ) : Prop where
  valid : ∀ n, Dual (u n) (U n)
  cont : Continuous F
  value : Tendsto (fun n => cost (u n)) atTop (𝓝 (sInf {d | dual d}))
  zero : Tendsto (fun n => u n 0) atTop (𝓝 a)
  point : ∀ x, Tendsto (fun n => U n x) atTop (𝓝 (F x))

theorem minimizing : ∃ u U F a, Minimizing u U F a := by
  obtain ⟨b,hb,ht,hmem⟩ := exists_seq_tendsto_sInf dual_ne dual_lower
  change ∀ n, ∃ f F, Dual f F ∧ cost f = b n at hmem
  choose u U hu he using hmem
  have h (n : ℕ) : 0 < u n 0 ∧ u n 0 ≤ b 0 ∧ moment (u n) ≤ b 0 := by
    have hh := he n
    unfold cost at hh
    exact ⟨(hu n).pos_zero,by linarith [(hu n).pos_zero,(hu n).pos_moment,hb (Nat.zero_le n)],
      by linarith [(hu n).pos_zero,(hu n).pos_moment,hb (Nat.zero_le n)]⟩
  have h0 := (h 0).1.trans_le (h 0).2.1
  have hc := (compact_lip (show 0 < 2*π*b 0 by positivity)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := b 0))
  let v : ℕ → C(ℝ,ℝ) × ℝ := fun n => (⟨U n,(hu n).trans_cont⟩, u n 0)
  have hv (n : ℕ) : v n ∈ {f : C(ℝ,ℝ) |
      (∀ x, f x ∈ Icc 0 1) ∧ ∀ x y, dist (f x) (f y) ≤ 2*π*b 0*dist x y} ×ˢ Icc 0 (b 0) :=
      ⟨⟨(hu n).range,fun x y => ((hu n).lip x y).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h n).2.2
          (by positivity)) dist_nonneg)⟩,(h n).1.le,(h n).2.1⟩
  obtain ⟨p,_,ψ,hψ,hlim⟩ := hc.tendsto_subseq hv
  refine ⟨u ∘ ψ,U ∘ ψ,p.1,p.2,fun n => hu _,p.1.continuous,?_,hlim.snd_nhds,?_⟩
  · simpa only [Function.comp_def,he] using ht.comp hψ.tendsto_atTop
  · intro x
    exact (continuous_eval_const x).continuousAt.tendsto.comp hlim.fst_nhds

theorem fatou {u : ℕ → ℝ → ℝ} {c : ℝ}
    (hp : ∀ n x, 0 ≤ u n x) (hi : ∀ n, Integrable (u n))
    (ht : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (hh : ∀ᶠ n in atTop, (∫ x, u n x) ≤ c) :
    Integrable f ∧ (∫ x, f x) ≤ c := by
  obtain ⟨n,hn⟩ := hh.exists
  have hc : 0 ≤ c := (integral_nonneg (hp n)).trans hn
  have hb : liminf (fun n => ∫⁻ x, ‖u n x‖ₑ) atTop ≤ ENNReal.ofReal c := by
    apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    filter_upwards [hh] with n hn
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi n)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hp n _)] using hn
  have he := ae_of_all volume ht
  have hf : Integrable f := integrable_of_tendsto he (fun n => (hi n).1)
    (hb.trans_lt ENNReal.ofReal_lt_top).ne
  have h := (lintegral_eNorm_le_liminf_of_tendsto he
    (fun n => (hi n).1.aemeasurable.eNorm)).trans hb
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hf,ENNReal.ofReal_le_ofReal_iff hc] at h
  exact ⟨hf, (le_trans (le_norm_self _) (norm_integral_le_integral_norm f)).trans h⟩
