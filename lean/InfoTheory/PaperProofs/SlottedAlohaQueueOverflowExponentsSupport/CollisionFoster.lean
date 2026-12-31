import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.CollisionTail

/-! A two-term Lyapunov function. At one boundary the coefficient
absorbs an expansive term. At the other boundary it is dominated
outside a finite set by the term with strictly larger first base. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc
open Real Set Filter Topology Drift
variable {a b p q r s x y z c d : ℝ} {S Ω : Type*}

lemma absorption (hx : 1 < x) (hz : 1 ≤ z) (hzx : z ≤ x) (h : 0 < d)
    (k : ℝ) (he : z = x → k ≤ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, k*z^n ≤ d*x^n + B := by
  have hx₀ := zero_lt_one.trans hx
  have hz₀ := zero_lt_one.trans_le hz
  rcases hzx.eq_or_lt with hzx|hzx
  · refine ⟨0,le_rfl,fun n => ?_⟩
    rw [add_zero]
    exact (mul_nonpos_of_nonpos_of_nonneg (he hzx) (pow_pos hz₀ n).le).trans (by positivity)
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hz₀.le hx₀.le) ((div_lt_one hx₀).mpr hzx)).const_mul k
  rw [mul_zero] at hh
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hh.eventually (gt_mem_nhds h))
  refine ⟨|k| *z^N,by positivity,fun n => ?_⟩
  rcases le_total N n with hn|hn
  · have h' := hN n hn
    rw [div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos hx₀ n)] at h'
    exact h'.le.trans (le_add_of_nonneg_right (by positivity))
  exact (mul_le_mul (le_abs_self k) (pow_le_pow_right₀ hz hn) (pow_pos hz₀ n).le
    (abs_nonneg _)).trans (le_add_of_nonneg_left (by positivity))

structure Moments (P : (S → ℝ) → S → ℝ) (Q R : S → ℕ) (a b p q : ℝ) : Prop where
  arrivals : a ∈ Ioo (0:ℝ) 1 ∧ b ∈ Ioo (0:ℝ) 1
  control : p ∈ Ioc (0:ℝ) 1 ∧ q ∈ Ioc (0:ℝ) 1
  row_mgf : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → ∀ u,
    P (v Q R x y) u = v Q R x y u * face a b p q x y (Q u) (R u)
  add : ∀ (f g : S → ℝ) (k : ℝ) u, P (fun s => f s + k*g s) u = P f u + k*P g u

namespace Moments
variable {P : (S → ℝ) → S → ℝ} {Q R : S → ℕ} (L : Moments P Q R a b p q)
include L

lemma vp (hx : 1 ≤ x) (hy : 1 ≤ y) (u : S) : 0 < v Q R x y u :=
  mul_pos (pow_pos (zero_lt_one.trans_le hx) _) (pow_pos (zero_lt_one.trans_le hy) _)

def Good (P : (S → ℝ) → S → ℝ) (Q : S → ℕ) (x : ℝ) :=
  ∃ V ρ B, ((∀ u, 0 ≤ V u) ∧ 0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ B ∧ ∀ u, P V u ≤ ρ*V u+B) ∧ ∀ u, x^(Q u) ≤ V u

lemma pair (hx : 1 < x) (hy : 1 ≤ y) (hz : z ∈ Icc 1 x)
    (hf : J a b p 0 x y < 1) (hi : J a b (p*(1-q)) (q*(1-p)) x y < 1)
    (hi' : J a b (p*(1-q)) (q*(1-p)) z y < 1) (hf' : J a b 0 q z y < 1) :
    Good P Q x := by
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between (max_lt zero_lt_one
    (max_lt hf (max_lt hi (max_lt hi' hf'))))
  simp only [max_lt_iff] at hρ
  obtain ⟨hρ₀,h₁,h₂,h₃,h₄⟩ := hρ
  let k := |J a b 0 q x y|/(ρ-J a b 0 q z y)
  have hk : 0 ≤ k := div_nonneg (abs_nonneg _) (sub_nonneg.mpr h₄.le)
  have hb : J a b 0 q x y ≤ k*(ρ-J a b 0 q z y) := by
    unfold k
    rw [div_mul_cancel₀ _ (sub_pos.mpr h₄).ne']
    exact le_abs_self _
  obtain ⟨B,hB,hb'⟩ := absorption hx hz.1 hz.2 (sub_pos.mpr h₁)
    (k*(J a b p 0 z y-ρ)) (by
      rintro rfl
      exact mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr h₁.le))
  let A := |J a b 0 0 x y+k*J a b 0 0 z y|
  have hA : 0 ≤ A := abs_nonneg _
  let V := fun u => v Q R x y u + k*v Q R z y u
  have hV (u : S) : x^(Q u) ≤ V u := (le_mul_of_one_le_right
    (pow_pos (zero_lt_one.trans hx) _).le (one_le_pow₀ hy (n:=R u))).trans
      (le_add_of_nonneg_right (mul_nonneg hk (L.vp hz.1 hy u).le))
  refine ⟨V,ρ,B+A,⟨fun u => (pow_pos (zero_lt_one.trans hx) _).le.trans (hV u),
    hρ₀.le,hρ',add_nonneg hB hA,fun u => ?_⟩,hV⟩
  have hm : P V u = P (v Q R x y) u + k*P (v Q R z y) u := L.add _ _ _ _
  rw [hm,L.row_mgf x y hx.le hy,L.row_mgf z y hz.1 hy]
  have h₅ := L.vp hx.le hy u
  have h₆ := mul_nonneg hk (L.vp hz.1 hy u).le
  unfold V face
  by_cases hu : Q u = 0
  · by_cases hr : R u = 0
    · simp only [v,hu,hr,ite_true,pow_zero,mul_one]
      linarith only [le_abs_self (J a b 0 0 x y+k*J a b 0 0 z y),hB,hρ₀,mul_nonneg hρ₀.le hk,
        show A = |J a b 0 0 x y+k*J a b 0 0 z y| from rfl]
    simp only [v,hu,hr,ite_true,ite_false,pow_zero,one_mul]
    have hp := pow_pos (zero_lt_one.trans_le hy) (R u)
    linarith only [mul_le_mul_of_nonneg_right hb hp.le,mul_pos hρ₀ hp,hB,hA]
  by_cases hr : R u = 0
  · simp only [v,hu,hr,ite_true,ite_false,pow_zero,mul_one]
    linarith only [hb' (Q u),hA]
  simp only [hu,hr,ite_false]
  linarith only [mul_le_mul_of_nonneg_left h₂.le h₅.le,
    mul_le_mul_of_nonneg_left h₃.le h₆,hB,hA]


lemma solo (hx : 1 < x) (hi : J a b (p*(1-q)) (q*(1-p)) x 1 < 1) :
    Good P Q x := by
  let ρ := max 0 (J a b (p*(1-q)) (q*(1-p)) x 1)
  have hρ : ρ < 1 := max_lt zero_lt_one hi
  have hρ₀ : 0 ≤ ρ := le_max_left _ _
  have hρ' : J a b (p*(1-q)) (q*(1-p)) x 1 ≤ ρ := le_max_right _ _
  have hm := zero_lt_one.trans (M_gt hx L.arrivals.1.1)
  refine ⟨v Q R x 1,ρ,M x a,⟨fun u => (L.vp hx.le le_rfl u).le,hρ₀,hρ,hm.le,fun u =>
    ?_⟩,fun u => by simp [v]⟩
  rw [L.row_mgf x 1 hx.le le_rfl]
  by_cases hu : Q u = 0
  · simp [face,v,hu,J,σ,M]
    exact hρ₀
  have h : face a b p q x 1 (Q u) (R u) ≤ ρ := by
    unfold face; rw [ite_eq_right hu]
    split
    · apply le_trans _ hρ'
      simp only [J,show σ 1 = 0 by simp [σ],mul_zero,sub_zero,show M 1 b = 1 by simp [M],mul_one]
      apply mul_le_mul_of_nonneg_left _ hm.le
      exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right L.control.1.1.le (sub_le_self _ L.control.2.1.le)) (tilt hx).1.le)
    exact hρ'
  exact (mul_le_mul_of_nonneg_left h (L.vp hx.le le_rfl u).le).trans
    ((mul_comm _ _).le.trans (le_add_of_nonneg_right hm.le))

lemma good (hx : 1 < x) (ht : T a b p q x) {t : ℝ} (ht' : t ∈ Ioo (0:ℝ) 1) :
    Good P Q (x^t) := by
  obtain ⟨y,hy,hf,hi⟩ := ht
  have hp : p ∈ Icc (0:ℝ) 1 := ⟨L.control.1.1.le,L.control.1.2⟩
  have hq : q ∈ Icc (0:ℝ) 1 := ⟨L.control.2.1.le,L.control.2.2⟩
  obtain ⟨hr,hs,hrs⟩ := probs hp hq
  have hi' := shrink L.arrivals.1 L.arrivals.2 hr hs hrs hx hy ht' hi
  have hf' := shrink L.arrivals.1 L.arrivals.2 hp.1 le_rfl (by simpa using hp.2) hx hy ht' hf
  have hx' := Real.one_lt_rpow hx ht'.1
  rcases lt_or_ge (J a b (p*(1-q)) (q*(1-p)) (x^t) 1) 1 with h|h
  · exact L.solo hx' h
  have hy' := Real.one_le_rpow hy ht'.1.le
  obtain ⟨z,hz,hz₁,hz₂⟩ := companion L.arrivals.1.1 L.arrivals.2.1 hp hq hx' hy' h hi'
  exact L.pair hx' hy' hz hf' hi' hz₁ hz₂

end Moments

namespace Rows
variable {P : Stationary S Ω} {Q R : S → ℕ} (L : Rows P Q R a b p q) [Fintype Ω]
include L

theorem good (hx : 1 < x) (ht : T a b p q x) {t : ℝ} (ht' : t ∈ Ioo (0:ℝ) 1) :
    ∃ V ρ B, P.DriftBound V ρ B ∧ ∀ u, (x^t)^(Q u) ≤ V u := by
  have h : Moments P.mean Q R a b p q := by
    refine ⟨L.arrivals,L.control,L.row_mgf,?_⟩
    intro f g k u
    simp only [Stationary.mean,tsum_fintype,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨V,ρ,B,⟨hv,hρ,hρ',hB,hd⟩,hh⟩ := h.good hx ht ht'
  exact ⟨V,ρ,B,⟨hv,hρ,hρ',hB,fun u => ⟨(hasSum_fintype _).summable,hd u⟩⟩,hh⟩

end Rows
end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc
end
