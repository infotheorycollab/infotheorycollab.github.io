import InfoTheory.PaperProofs.KornerMartonModuloSumSupport.AhDichotomy

/-!
# Upper bound on the harmful terms, and the abstract no-gain theorem

`I(U;Z) ≤ 4 |G| χ²(X;Z) η` (nats), where `η` bounds the pairwise row distances of the kernel.
-/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known

namespace InfoTheory.PaperProofs.KornerMartonModuloSum

variable {G U V : Type*} [Fintype G] [Fintype U] [Fintype V] [AddCommGroup G]

/-- Law of `Z = X + Y`. -/
noncomputable def zLaw (p : ProbDist (G × G)) : ProbDist G := p.map (fun t => t.1 + t.2)

/-- `χ²(X;Z) = ∑ (P(x,z) - P(x)P(z))² / (P(x)P(z))`. -/
noncomputable def chiXZ (p : ProbDist (G × G)) : ℝ :=
  ∑ x, ∑ z, (p.pmf (x, x + z) - p.fst.pmf x * (zLaw p).pmf z) ^ 2 /
    (p.fst.pmf x * (zLaw p).pmf z)

lemma zLaw_pmf (h2 : ∀ x : G, x + x = 0) (p : ProbDist (G × G)) (z : G) :
    (zLaw p).pmf z = ∑ x, p.pmf (x, x + z) := by
  have hxz : ∀ x y : G, x + (x + y) = y := fun x y => by rw [← add_assoc, h2, zero_add]
  refine map_pmf_of_expect (q := fun z => ∑ x, p.pmf (x, x + z)) (fun φ => ?_) z
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  let e : G ≃ G := ⟨fun y => x + y, fun y => x + y, fun y => hxz x y, fun y => hxz x y⟩
  exact Fintype.sum_equiv e _ _ fun y => by simp [e, hxz]

lemma lawUZ_pmf (h2 : ∀ x : G, x + x = 0) (p : ProbDist (G × G)) (L : G → ProbDist U)
    (M : G → ProbDist V) (u : U) (z : G) :
    (lawUZ p L M).pmf (u, z) = ∑ x, p.pmf (x, x + z) * (L x).pmf u := by
  have h : lawUZ p L M = (lawA p L M).map (fun a => (a.2.1, a.2.2.2)) := by
    unfold lawUZ lawA; rw [map_comp_eq]; rfl
  rw [h]
  refine map_pmf_of_expect (q := fun w : U × G => ∑ x, p.pmf (x, x + w.2) * (L x).pmf w.1)
    (fun φ => ?_) (u, z)
  simp_rw [lawA_pmf h2, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset G)) (t := (Finset.univ : Finset G))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have : ∀ v, p.pmf (x, x + z) * (M (x + z)).pmf v * (L x).pmf u * φ (u, z)
      = (M (x + z)).pmf v * (p.pmf (x, x + z) * (L x).pmf u * φ (u, z)) := fun v => by ring
  simp_rw [this]
  rw [← Finset.sum_mul, (M _).sum_one, one_mul]

/-- **Leakage bound.** -/
theorem leak_le (h2 : ∀ x : G, x + x = 0) (p : ProbDist (G × G)) (hp : ∀ t, 0 < p.pmf t)
    (L : G → ProbDist U) (M : G → ProbDist V) {η : ℝ}
    (hη : ∀ x x', hell (L x).pmf (L x').pmf ≤ η) :
    Real.log 2 * mutualInfo (lawUZ p L M) ≤ chiXZ p * (4 * Fintype.card G * η) := by
  classical
  rw [mutualInfo_eq_klDivergence]
  refine (klDivergence_le_chi _ _ (absCont_prod_marginals _)).trans ?_
  set w := p.fst with hw
  set r := zLaw p with hr
  have hw0 : ∀ x, 0 < w.pmf x := fun x => by
    simp only [hw, ProbDist.fst]
    exact Finset.sum_pos (fun y _ => hp _) ⟨x, Finset.mem_univ x⟩
  have hr0 : ∀ z, 0 < r.pmf z := fun z => by
    rw [hr, zLaw_pmf h2]
    exact Finset.sum_pos (fun y _ => hp _) ⟨z, Finset.mem_univ z⟩
  set Q : U → ℝ := fun u => ∑ x, w.pmf x * (L x).pmf u with hQ
  have hQ0 : ∀ u, 0 ≤ Q u := fun u => Finset.sum_nonneg fun x _ =>
    mul_nonneg (hw0 x).le ((L x).nonneg u)
  have hsumz : ∀ x, ∑ z, p.pmf (x, x + z) = w.pmf x := by
    intro x
    simp only [hw, ProbDist.fst]
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun z => rfl
  have hfst : ∀ u, (lawUZ p L M).fst.pmf u = Q u := by
    intro u
    simp only [ProbDist.fst, lawUZ_pmf h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, hsumz]
  have hsnd : ∀ z, (lawUZ p L M).snd.pmf z = r.pmf z := by
    intro z
    simp only [ProbDist.snd, lawUZ_pmf h2]
    rw [Finset.sum_comm, hr, zLaw_pmf h2]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, (L x).sum_one, mul_one]
  set d : G → G → ℝ := fun x z => p.pmf (x, x + z) - w.pmf x * r.pmf z with hd
  have hd0 : ∀ z, ∑ x, d x z = 0 := by
    intro z
    simp only [hd]
    rw [Finset.sum_sub_distrib, ← zLaw_pmf h2, ← Finset.sum_mul, w.sum_one, one_mul, hr, sub_self]
  -- termwise bound
  have hterm : ∀ u z, ((lawUZ p L M).pmf (u, z) -
      ((lawUZ p L M).fst.prod (lawUZ p L M).snd).pmf (u, z)) ^ 2 /
      ((lawUZ p L M).fst.prod (lawUZ p L M).snd).pmf (u, z) ≤
      (∑ x, d x z ^ 2 / (w.pmf x * r.pmf z)) *
        ∑ x, 4 * (√((L x).pmf u) - √(Q u)) ^ 2 := by
    intro u z
    have hrhs : 0 ≤ (∑ x, d x z ^ 2 / (w.pmf x * r.pmf z)) *
        ∑ x, 4 * (√((L x).pmf u) - √(Q u)) ^ 2 :=
      mul_nonneg (Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _)
        (mul_pos (hw0 x) (hr0 z)).le) (Finset.sum_nonneg fun x _ => by positivity)
    have e0 : ((lawUZ p L M).fst.prod (lawUZ p L M).snd).pmf (u, z) = Q u * r.pmf z := by
      simp only [ProbDist.prod, hfst, hsnd]
    rw [e0]
    rcases (hQ0 u).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, div_zero]; rw [← h0] at hrhs; exact hrhs
    have hdiff : (lawUZ p L M).pmf (u, z) - Q u * r.pmf z =
        ∑ x, d x z / √(w.pmf x * r.pmf z) * (√(w.pmf x * r.pmf z) * ((L x).pmf u - Q u)) := by
      have h1 : ∀ x, d x z / √(w.pmf x * r.pmf z) * (√(w.pmf x * r.pmf z) * ((L x).pmf u - Q u))
          = p.pmf (x, x + z) * (L x).pmf u - r.pmf z * (w.pmf x * (L x).pmf u) - d x z * Q u := by
        intro x
        have : √(w.pmf x * r.pmf z) ≠ 0 := (Real.sqrt_pos.2 (mul_pos (hw0 x) (hr0 z))).ne'
        rw [← mul_assoc, div_mul_cancel₀ _ this]
        simp only [hd]; ring
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hd0, zero_mul,
        sub_zero, ← Finset.mul_sum, lawUZ_pmf h2]
      simp only [hQ]; ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun x => d x z / √(w.pmf x * r.pmf z)) (fun x => √(w.pmf x * r.pmf z) * ((L x).pmf u - Q u))
    rw [← hdiff] at hcs
    have e1 : ∑ x, (d x z / √(w.pmf x * r.pmf z)) ^ 2 = ∑ x, d x z ^ 2 / (w.pmf x * r.pmf z) :=
      Finset.sum_congr rfl fun x _ => by
        rw [div_pow, Real.sq_sqrt (mul_pos (hw0 x) (hr0 z)).le]
    rw [e1] at hcs
    have hC0 : 0 ≤ ∑ x, d x z ^ 2 / (w.pmf x * r.pmf z) := Finset.sum_nonneg fun x _ =>
      div_nonneg (sq_nonneg _) (mul_pos (hw0 x) (hr0 z)).le
    have h3 : ∑ x, (√(w.pmf x * r.pmf z) * ((L x).pmf u - Q u)) ^ 2 ≤
        (∑ x, 4 * (√((L x).pmf u) - √(Q u)) ^ 2) * (Q u * r.pmf z) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [mul_pow, Real.sq_sqrt (mul_pos (hw0 x) (hr0 z)).le]
      have hL := (L x).nonneg u
      have h4 : w.pmf x * (L x).pmf u ≤ Q u :=
        Finset.single_le_sum (f := fun x => w.pmf x * (L x).pmf u)
          (fun x _ => mul_nonneg (hw0 x).le ((L x).nonneg u)) (Finset.mem_univ x)
      have h5 : w.pmf x ≤ 1 := by
        rw [← w.sum_one]; exact Finset.single_le_sum (fun x _ => (hw0 x).le) (Finset.mem_univ x)
      set s := √((L x).pmf u)
      set t := √(Q u)
      have hs2 : s ^ 2 = (L x).pmf u := Real.sq_sqrt hL
      have ht2 : t ^ 2 = Q u := Real.sq_sqrt h0.le
      rw [← hs2, ← ht2] at h4 ⊢
      have h6 : w.pmf x * (s + t) ^ 2 ≤ 4 * t ^ 2 := by
        have h7 : (s + t) ^ 2 ≤ 2 * s ^ 2 + 2 * t ^ 2 := by nlinarith [sq_nonneg (s - t)]
        have h8 := mul_le_mul_of_nonneg_left h7 (hw0 x).le
        have h9 := mul_le_mul_of_nonneg_right h5 (sq_nonneg t)
        nlinarith
      have h10 := mul_le_mul_of_nonneg_right h6 (mul_nonneg (hr0 z).le (sq_nonneg (s - t)))
      calc w.pmf x * r.pmf z * (s ^ 2 - t ^ 2) ^ 2
          = w.pmf x * (s + t) ^ 2 * (r.pmf z * (s - t) ^ 2) := by ring
        _ ≤ 4 * t ^ 2 * (r.pmf z * (s - t) ^ 2) := h10
        _ = _ := by ring
    rw [div_le_iff₀ (mul_pos h0 (hr0 z)), mul_assoc]
    exact hcs.trans (mul_le_mul_of_nonneg_left h3 hC0)
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun z _ => hterm u z).trans ?_
  have e2 : ∑ u, ∑ z, (∑ x, d x z ^ 2 / (w.pmf x * r.pmf z)) *
      ∑ x, 4 * (√((L x).pmf u) - √(Q u)) ^ 2 = chiXZ p * ∑ x, 4 * hell (L x).pmf Q := by
    simp_rw [← Finset.sum_mul]
    rw [← Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]; rfl
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum]; rfl
  rw [e2]
  have hchi : 0 ≤ chiXZ p := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ =>
    div_nonneg (sq_nonneg _) (mul_pos (hw0 x) (hr0 z)).le
  refine mul_le_mul_of_nonneg_left ?_ hchi
  calc ∑ x, 4 * hell (L x).pmf Q ≤ ∑ _x : G, 4 * η := by
        refine Finset.sum_le_sum fun x _ => ?_
        have := hell_mix_le w.pmf (fun i => (hw0 i).le) w.sum_one (L x).pmf (fun i => (L i).pmf)
          (L x).nonneg (fun i => (L i).nonneg) (fun i => hη x i)
        linarith
    _ = 4 * Fintype.card G * η := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

lemma zLaw_pswap (p : ProbDist (G × G)) : zLaw (pswap p) = zLaw p := by
  refine map_eq_of_expect fun φ => ?_
  unfold zLaw
  rw [map_expect]
  exact Fintype.sum_equiv (Equiv.prodComm G G) _ _ fun t => by
    simp only [pswap, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, add_comm]; rfl

lemma prod_fst' {α β : Type*} [Fintype α] [Fintype β] (A : ProbDist α) (B : ProbDist β) :
    (A.prod B).fst = A := probDist_ext fun b => by
  simp only [ProbDist.fst, ProbDist.prod]; rw [← Finset.mul_sum, B.sum_one, mul_one]

lemma prod_snd' {α β : Type*} [Fintype α] [Fintype β] (A : ProbDist α) (B : ProbDist β) :
    (A.prod B).snd = B := probDist_ext fun b => by
  simp only [ProbDist.snd, ProbDist.prod]; rw [← Finset.sum_mul, A.sum_one, one_mul]

/-- The excess over `2 H(Z)` vanishes when both kernels ignore their inputs. -/
theorem excess_eq_zero_of_const (p : ProbDist (G × G))
    (L : G → ProbDist U) (M : G → ProbDist V) (hL : ∀ x x', L x = L x') (hM : ∀ x x', M x = M x') :
    ahObj (· + ·) p L M = 2 * shannonEntropy (zLaw p) := by
  classical
  -- replace the kernels by the constant ones and use the product structure
  have hp1 : ∀ t : G × G, (L t.1).prod (M t.2) = (L 0).prod (M 0) := fun t => by
    rw [hL t.1 0, hM t.2 0]
  have hc : coreJoint p L M = p.prod ((L 0).prod (M 0)) := by
    refine probDist_ext fun a => ?_
    simp only [coreJoint, kprod, hp1]; rfl
  have hm : (coreJoint p L M).map (fun t => (t.1.1 + t.1.2, t.2)) =
      (zLaw p).prod ((L 0).prod (M 0)) := by
    rw [hc]
    refine map_eq_of_expect fun φ => ?_
    rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    have h1 : ∀ z, ∑ w, ((zLaw p).prod ((L 0).prod (M 0))).pmf (z, w) * φ (z, w) =
        (zLaw p).pmf z * ∑ w, ((L 0).prod (M 0)).pmf w * φ (z, w) := fun z => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by simp only [ProbDist.prod]; ring
    simp_rw [h1]
    unfold zLaw
    rw [map_expect]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by simp only [ProbDist.prod]; ring
  unfold ahObj condEntropy mutualInfo
  rw [hm, hc, prod_snd', prod_fst', prod_snd', shannonEntropy_prod p, shannonEntropy_prod (zLaw p)]
  ring

/-- **Abstract no-gain theorem.** If the two leakage coefficients are small compared with the
smallest cell and the character covariance, no stochastic descriptions beat `2 H(Z)`, and only
constant kernels attain it. -/
theorem no_gain_abstract (h2 : ∀ x : G, x + x = 0) (p : ProbDist (G × G)) {l κ : ℝ} (hl : 0 < l)
    (hp : ∀ t, l ≤ p.pmf t) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hsep : SepChar p κ)
    (hsmall : chiXZ p + chiXZ (pswap p) < l * κ ^ 2 / (2 ^ 17 * (Fintype.card G : ℝ) ^ 3))
    (L : G → ProbDist U) (M : G → ProbDist V) :
    2 * shannonEntropy (zLaw p) ≤ ahObj (· + ·) p L M ∧
      (ahObj (· + ·) p L M = 2 * shannonEntropy (zLaw p) ↔
        (∀ x x', L x = L x') ∧ ∀ x x', M x = M x') := by
  classical
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos_iff.2 ⟨(0 : G)⟩
  have hxz : ∀ x y : G, x + (x + y) = y := fun x y => by rw [← add_assoc, h2, zero_add]
  let F : G × G → ℝ := fun t => max (hell (L t.1).pmf (L t.2).pmf) (hell (M t.1).pmf (M t.2).pmf)
  obtain ⟨t0, -, ht0⟩ := Finset.exists_max_image Finset.univ F ⟨(0, 0), Finset.mem_univ _⟩
  set η := F t0 with hηdef
  have hLη : ∀ x x', hell (L x).pmf (L x').pmf ≤ η := fun x x' =>
    (le_max_left _ _).trans (ht0 (x, x') (Finset.mem_univ _))
  have hMη : ∀ x x', hell (M x).pmf (M x').pmf ≤ η := fun x x' =>
    (le_max_right _ _).trans (ht0 (x, x') (Finset.mem_univ _))
  have hη0 : 0 ≤ η := (hell_nonneg _ _).trans (hLη 0 0)
  rcases hη0.eq_or_lt with h0 | h0
  · have hL : ∀ x x', L x = L x' := fun x x' => probDist_ext fun u => congrFun
      (eq_of_hell_eq_zero _ _ (L x).nonneg (L x').nonneg
        (le_antisymm ((hLη x x').trans h0.symm.le) (hell_nonneg _ _))) u
    have hM : ∀ x x', M x = M x' := fun x x' => probDist_ext fun u => congrFun
      (eq_of_hell_eq_zero _ _ (M x).nonneg (M x').nonneg
        (le_antisymm ((hMη x x').trans h0.symm.le) (hell_nonneg _ _))) u
    have h := excess_eq_zero_of_const p L M hL hM
    exact ⟨h.ge, fun _ => ⟨hL, hM⟩, fun _ => h⟩
  · have hatt : (∃ x s, hell (L x).pmf (L (x + s)).pmf = η) ∨
        ∃ x s, hell (M x).pmf (M (x + s)).pmf = η := by
      rcases max_choice (hell (L t0.1).pmf (L t0.2).pmf) (hell (M t0.1).pmf (M t0.2).pmf) with h | h
      · exact Or.inl ⟨t0.1, t0.1 + t0.2, by rw [hxz, hηdef]; exact h.symm⟩
      · exact Or.inr ⟨t0.1, t0.1 + t0.2, by rw [hxz, hηdef]; exact h.symm⟩
    have hlow := useful_lower h2 p hl hp hκ hκ1 hsep L M h0 hatt
    have hl1 := leak_le h2 p (fun t => hl.trans_le (hp t)) L M hLη
    have hl3 := leak_le h2 (pswap p) (fun t => hl.trans_le (hp _)) M L hMη
    have hdec := ahObj_excess h2 p L M
    have hstrict : (chiXZ p + chiXZ (pswap p)) * (4 * Fintype.card G * η) <
        l * κ ^ 2 / (2 ^ 15 * (Fintype.card G : ℝ) ^ 2) * η := by
      have h3 := mul_lt_mul_of_pos_right hsmall (show 0 < 4 * (Fintype.card G : ℝ) * η by positivity)
      refine h3.trans_le (le_of_eq ?_)
      field_simp; norm_num
    have hpos : 0 < Real.log 2 * (ahObj (· + ·) p L M - 2 * shannonEntropy (zLaw p)) := by
      unfold zLaw
      rw [hdec]
      nlinarith
    have hpos' := (mul_pos_iff_of_pos_left log_two_pos).1 hpos
    refine ⟨by linarith, fun h => absurd h (by linarith), fun h => ?_⟩
    exact excess_eq_zero_of_const p L M h.1 h.2

end InfoTheory.PaperProofs.KornerMartonModuloSum
