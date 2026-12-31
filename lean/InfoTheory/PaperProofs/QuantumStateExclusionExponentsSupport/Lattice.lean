module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Binomial

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Finset Real Filter Topology

def lattice (δ u : ℝ) := (√(π/2))⁻¹ * ∑' k : ℤ, kernelG (u + 2*k*δ)

theorem lattice_pos {δ : ℝ} (hδ : δ ≠ 0) (u : ℝ) : 0 < lattice δ u :=
  mul_pos (by positivity) ((kernelG_summable hδ u).tsum_pos (fun _ => kernelG_nonneg _) 0
    (by unfold kernelG; positivity))

theorem walk_odd {δ : ℝ} (hδ : δ ≠ 0) :
    Tendsto (fun m : ℕ => √(2*m+1) * walk δ kernelG (2*m+1)) atTop (𝓝 (lattice δ δ)) := by
  have h (u : ℝ) : Tendsto (fun m : ℕ => √(2*m+1) *
      walk δ (fun x => kernelG (u+x)) (2*m)) atTop (𝓝 (lattice δ u)) :=
    even_walk_limit δ _ (kernelG_summable hδ u)
  have he : lattice δ (-δ) = lattice δ δ := by
    unfold lattice
    congr 1
    rw [← (Equiv.addRight (1:ℤ)).tsum_eq (fun k : ℤ => kernelG (-δ + 2*k*δ))]
    apply tsum_congr
    intro k
    simp only [Equiv.coe_addRight]
    push_cast
    ring_nf
  have hk := ((h δ).add (h (-δ))).div_const 2
  rw [he, add_self_div_two] at hk
  exact hk.congr fun m => by rw [walk_step, ← mul_add, mul_div_assoc]

theorem walk_even {δ : ℝ} (hδ : δ ≠ 0) :
    Tendsto (fun m : ℕ => √(2*m) * walk δ kernelG (2*m)) atTop (𝓝 (lattice δ 0)) := by
  have h : Tendsto (fun m : ℕ => √(2*m+1) *
      walk δ kernelG (2*m)) atTop (𝓝 (lattice δ 0)) := by
    simpa only [zero_add, lattice] using
      (even_walk_limit δ (fun x => kernelG (0+x)) (kernelG_summable hδ 0))
  have ht : Tendsto (fun m : ℕ => 2*(m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun m => le_add_of_nonneg_right zero_le_one)
      ((tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ)<2)).mpr tendsto_natCast_atTop_atTop)
  have hh := ((tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop ht)).sqrt.mul h
  rw [sub_zero, sqrt_one, one_mul] at hh
  refine hh.congr fun m => ?_
  rw [← mul_assoc, ← sqrt_mul (by rw [sub_nonneg, div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]),
    sub_mul, div_mul_cancel₀ _ (by positivity), one_mul, add_sub_cancel_right]

theorem parity_bounds {f : ℕ → ℝ} {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (he : Tendsto (fun m => f (2*m)) atTop (𝓝 c))
    (ho : Tendsto (fun m => f (2*m+1)) atTop (𝓝 d)) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ᶠ n in atTop, f n ∈ Set.Icc l u := by
  let l := min c d / 2
  let u := max c d + 1
  have hl : 0 < min c d := lt_min hc hd
  refine ⟨l, u, by unfold l; positivity, by unfold u; positivity, ?_⟩
  have h₁ : Set.Icc l u ∈ 𝓝 c := Icc_mem_nhds
    ((half_lt_self hl).trans_le (min_le_left _ _)) ((le_max_left _ _).trans_lt (lt_add_one _))
  have h₂ : Set.Icc l u ∈ 𝓝 d := Icc_mem_nhds
    ((half_lt_self hl).trans_le (min_le_right _ _)) ((le_max_right _ _).trans_lt (lt_add_one _))
  obtain ⟨m, hm⟩ := eventually_atTop.1 ((he.eventually h₁).and (ho.eventually h₂))
  filter_upwards [eventually_ge_atTop (2*m)] with n hn
  obtain ⟨h₃,h₄⟩ := hm (n/2) (by omega)
  rcases show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega with h|h
  · exact h ▸ h₃
  · exact h ▸ h₄

def rescaled (E : ℝ) (f : ℕ → ℝ) (n : ℕ) := √(n:ℝ) * (exp (n*E) * f n)

theorem walk_bounds {E : ℝ} {f : ℕ → ℝ} {δ : ℝ} (hδ : δ ≠ 0)
    (h : ∀ n : ℕ, exp (n*E)*f n = walk δ kernelG n) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ᶠ n in atTop, rescaled E f n ∈ Set.Icc l u := by
  apply parity_bounds (f := rescaled E f) (lattice_pos hδ 0) (lattice_pos hδ δ)
  · simp only [rescaled,h]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using walk_even hδ
  · simp only [rescaled,h]
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      using walk_odd hδ

theorem second_order_transfer {E : ℝ} {f g : ℕ → ℝ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hb : ∀ n, c*f n ≤ g n ∧ g n ≤ C*f n)
    (hf : ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ᶠ n in atTop, rescaled E f n ∈ Set.Icc l u) :
    ∃ b : ℝ, ∀ᶠ n in atTop, |-log (g n) - (n * E + log n / 2)| ≤ b := by
  obtain ⟨l, u, hl, hu, hh⟩ := hf
  refine ⟨max (-log (c*l)) (log (C*u)), ?_⟩
  filter_upwards [hh, eventually_gt_atTop 0] with n hn h₀
  have hn' : 0 < (n:ℝ) := by positivity
  have hg : 0 < g n := by
    apply lt_of_lt_of_le _ (hb n).1
    apply mul_pos hc
    have hr := hl.trans_le hn.1
    unfold rescaled at hr
    exact pos_of_mul_pos_right (pos_of_mul_pos_right hr (by positivity)) (by positivity)
  have hlo : c*l ≤ rescaled E g n := by
    apply (mul_le_mul_of_nonneg_left hn.1 hc.le).trans
    unfold rescaled
    rw [mul_left_comm c, mul_left_comm c]
    gcongr
    exact (hb n).1
  have hup : rescaled E g n ≤ C*u := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hn.2 hC.le)
    unfold rescaled
    rw [mul_left_comm C, mul_left_comm C]
    gcongr
    exact (hb n).2
  have ht : 0 < c*l := by positivity
  have hd := log_le_log ht hlo
  have hu' := log_le_log (ht.trans_le hlo) hup
  have he : log (rescaled E g n) = log n / 2 + (n*E + log (g n)) := by
    rw [rescaled, log_mul (by positivity) (by positivity), log_sqrt hn'.le,
      log_mul (by positivity) hg.ne', log_exp]
  apply abs_le.mpr
  constructor <;> linarith [le_max_left (-log (c*l)) (log (C*u)), le_max_right (-log (c*l)) (log (C*u))]

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J : Type} [Fintype J] [DecidableEq J]
variable {A : Op J} {a : J → ℂ}

theorem second_order (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef) (hle : A ≤ 1)
    (h : quad A a • perp a ≤ sandwich (perp a) A) (hnc : ¬Commute (ket a) A)
    {w : ℝ} {p : Bool → ℝ} (hw : w ∈ Set.Ioc (0:ℝ) 1)
    (hp : ∀ x, p x ∈ Set.Ioc (0:ℝ) 1) :
    let ρ := pair A (sandwich (reflection a) A)
    let E := exponentInf (harmonic a ρ)
    (∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ᶠ n in atTop, rescaled E (harmonic a ρ) n ∈ Set.Icc l u) ∧
    (∃ b : ℝ, ∀ᶠ n in atTop, |-log (optimal a ρ w p n) - (n * E + log n / 2)| ≤ b) := by
  let ρ := pair A (sandwich (reflection a) A)
  have hb := reflection_pd ha hA
  have hρ : ∀ x, (ρ x).PosDef := by rintro (_|_) <;> assumption
  obtain ⟨δ,hδ,_,hr⟩ := reflection_walk ha hA hle hnc
  have hi := walk_bounds hδ.ne' hr
  let c := min w (min (p true) (p false))
  have hc : 0 < c := lt_min hw.1 (lt_min (hp true).1 (hp false).1)
  have hc' (x : Bool) : c ≤ p x := by
    cases x
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
  have hdown (n : ℕ) : c * (2/3) * harmonic a ρ n ≤ optimal a ρ w p n := by
    obtain ⟨M, hm, he, _⟩ := optimal_attained a ρ w p n
    obtain ⟨_, _, _, hk⟩ := optimal_attained a ρ 1 (fun _ => 1) n
    rw [mul_assoc, ← he]
    exact (mul_le_mul_of_nonneg_left ((reflection_sandwich ha hA hle h n).1.trans
      (hk M hm)) hc.le).trans (prior_compare hm _ (fun x => tensor_psd (hρ x).posSemidef)
        (min_le_left _ _) hc')
  have hup (n : ℕ) : optimal a ρ w p n ≤ 2 * harmonic a ρ n :=
    (optimal_le_unweighted ρ a (fun x => (hρ x).posSemidef) hw.2 (fun x => (hp x).2) n).trans
      (reflection_sandwich ha hA hle h n).2
  exact ⟨hi, second_order_transfer (show 0 < c*(2/3) by positivity) (by norm_num : (0:ℝ) < 2)
    (fun n => ⟨hdown n, hup n⟩) hi⟩

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
