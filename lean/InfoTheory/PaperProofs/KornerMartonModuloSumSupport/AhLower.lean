import InfoTheory.PaperProofs.KornerMartonModuloSumSupport.AhDecomposition

/-!
# Lower bounds on the three useful terms of the excess

* `cmi_lower` : if two source words are confusable at one encoder and distinguished at the other,
  the conditional information `I(X;U|VZ)` is positive, quantitatively;
* `cov_sq_le` : `I(U;V)` dominates squared covariances of test functions;
* `exists_decoder` : if `L` separates the two level sets of a sign function `χ`, then `χ(X)` can be
  read off `U`.
-/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known

namespace InfoTheory.PaperProofs.KornerMartonModuloSum

variable {G U V : Type*} [Fintype G] [Fintype U] [Fintype V] [AddCommGroup G]

lemma lawA_pmf (h2 : ∀ x : G, x + x = 0) (p : ProbDist (G × G)) (L : G → ProbDist U)
    (M : G → ProbDist V) (a : G × U × (V × G)) :
    (lawA p L M).pmf a =
      p.pmf (a.1, a.1 + a.2.2.2) * (M (a.1 + a.2.2.2)).pmf a.2.2.1 * (L a.1).pmf a.2.1 := by
  have hxz : ∀ x y : G, x + (x + y) = y := fun x y => by rw [← add_assoc, h2, zero_add]
  let e : ((G × G) × (U × V)) ≃ (G × U × (V × G)) :=
    { toFun := fun t => (t.1.1, t.2.1, (t.2.2, t.1.1 + t.1.2))
      invFun := fun a => ((a.1, a.1 + a.2.2.2), (a.2.1, a.2.2.1))
      left_inv := fun t => by simp [hxz]
      right_inv := fun a => by simp [hxz] }
  unfold lawA
  refine map_pmf_of_expect (P := coreJoint p L M)
    (f := fun t : (G × G) × (U × V) => (t.1.1, t.2.1, (t.2.2, t.1.1 + t.1.2)))
    (q := fun a : G × U × (V × G) => p.pmf (a.1, a.1 + a.2.2.2) *
    (M (a.1 + a.2.2.2)).pmf a.2.2.1 * (L a.1).pmf a.2.1) (fun φ => ?_) a
  refine Fintype.sum_equiv e _ _ fun t => ?_
  simp only [coreJoint, kprod, ProbDist.prod, e, Equiv.coe_fn_mk, hxz]
  ring

omit [AddCommGroup G] in
lemma hell_scaled (c : ℝ) (hc : 0 ≤ c) (l r : U → ℝ) :
    ∑ u, (√(c * l u) - √(c * r u)) ^ 2 = c * hell l r := by
  unfold hell
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Real.sqrt_mul hc, Real.sqrt_mul hc, ← mul_sub, mul_pow, Real.sq_sqrt hc]

omit [AddCommGroup G] in
/-- If `P(x, u, c) = q(x, c) L(x, u)`, then `I(X; U | C)` (nats) dominates the Hellinger spread of
the rows of `L` weighted by the smaller of two input masses. -/
lemma condMutualInfo_lower {C : Type*} [Fintype C] (P : ProbDist (G × U × C)) (q : G → C → ℝ)
    (hq : ∀ x c, 0 ≤ q x c) (L : G → ProbDist U)
    (hP : ∀ x u c, P.pmf (x, u, c) = q x c * (L x).pmf u) (S : Finset C) (x x' : G)
    (hx : x ≠ x') :
    ∑ c ∈ S, min (q x c) (q x' c) / 2 * hell (L x).pmf (L x').pmf ≤
      Real.log 2 * condMutualInfo P := by
  classical
  rw [condMutualInfo_eq_klDivergence]
  refine le_trans ?_ (hell_le_klDivergence _ _ (absCont_condIndepDist P))
  set r : C → U → ℝ := fun c u => (P.map (fun t => (t.2.1, t.2.2))).pmf (u, c) /
    (P.map (fun t => t.2.2)).pmf c with hr
  have hxz : ∀ x c, (P.map (fun t => (t.1, t.2.2))).pmf (x, c) = q x c := by
    intro x c
    rw [map_xz_pmf]
    simp_rw [hP]
    rw [← Finset.mul_sum, (L x).sum_one, mul_one]
  have hQ : ∀ x u c, (condIndepDist P).pmf (x, u, c) = q x c * r c u := by
    intro x u c
    unfold condIndepDist
    dsimp only
    rw [hxz]
    split_ifs with h0
    · simp [hr, h0]
    · simp only [hr]; ring
  have hsum : hell P.pmf (condIndepDist P).pmf = ∑ c, ∑ x, q x c * hell (L x).pmf (r c) := by
    unfold hell
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := (Finset.univ : Finset C))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp_rw [hP, hQ]
    exact hell_scaled _ (hq x c) _ _
  rw [hsum]
  have hnn : ∀ c, 0 ≤ ∑ x, q x c * hell (L x).pmf (r c) := fun c =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hq x c) (hell_nonneg _ _)
  refine le_trans (Finset.sum_le_sum fun c _ => ?_)
    (Finset.sum_le_univ_sum_of_nonneg (s := S) hnn)
  have h2 : q x c * hell (L x).pmf (r c) + q x' c * hell (L x').pmf (r c) ≤
      ∑ x, q x c * hell (L x).pmf (r c) := by
    rw [← Finset.sum_pair (f := fun x => q x c * hell (L x).pmf (r c)) hx]
    exact Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hq x c) (hell_nonneg _ _)
  refine le_trans ?_ h2
  have ht := hell_triangle (L x).pmf (r c) (L x').pmf
  rw [hell_comm (r c)] at ht
  have hm : 0 ≤ min (q x c) (q x' c) := le_min (hq x c) (hq x' c)
  have h3 := mul_le_mul_of_nonneg_right (min_le_left (q x c) (q x' c))
    (hell_nonneg (L x).pmf (r c))
  have h4 := mul_le_mul_of_nonneg_right (min_le_right (q x c) (q x' c))
    (hell_nonneg (L x').pmf (r c))
  nlinarith [mul_le_mul_of_nonneg_left ht hm]

/-- Quantitative positivity of `I(X; U | V Z)`: `U` distinguishes `x` from `x + s` while `V`
confuses `y` with `y + s`. -/
theorem cmi_lower (h2 : ∀ x : G, x + x = 0) (p : ProbDist (G × G)) {l : ℝ} (hl : 0 ≤ l)
    (hp : ∀ t, l ≤ p.pmf t) (L : G → ProbDist U) (M : G → ProbDist V) (x s y : G) :
    l / 4 * hell (L x).pmf (L (x + s)).pmf * bhat (M y).pmf (M (y + s)).pmf ^ 2 ≤
      Real.log 2 * condMutualInfo (lawA p L M) := by
  classical
  by_cases hs : s = 0
  · subst hs
    simp only [add_zero, hell_self, mul_zero, zero_mul]
    exact mul_nonneg log_two_pos.le (condMutualInfo_nonneg _)
  have hxs : x ≠ x + s := fun h => hs (by simpa using h.symm)
  have hxz : ∀ x y : G, x + (x + y) = y := fun x y => by rw [← add_assoc, h2, zero_add]
  have h := condMutualInfo_lower (lawA p L M)
    (fun x c => p.pmf (x, x + c.2) * (M (x + c.2)).pmf c.1)
    (fun x c => mul_nonneg (p.nonneg _) ((M _).nonneg _)) L
    (fun x u c => lawA_pmf h2 p L M (x, u, c)) (Finset.univ ×ˢ {x + y}) x (x + s) hxs
  refine le_trans ?_ h
  rw [Finset.sum_product]
  simp only [Finset.sum_singleton]
  have e1 : x + s + (x + y) = y + s := by
    rw [add_right_comm, hxz]
  rw [hxz, e1, ← Finset.sum_mul, ← Finset.sum_div]
  have hB := bhat_sq_le (M y).pmf (M (y + s)).pmf (M y).nonneg (M (y + s)).nonneg
    (M y).sum_one (M (y + s)).sum_one
  have h5 : l * ∑ v, min ((M y).pmf v) ((M (y + s)).pmf v) ≤
      ∑ v, min (p.pmf (x, y) * (M y).pmf v) (p.pmf (x + s, y + s) * (M (y + s)).pmf v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => le_min ?_ ?_
    · exact mul_le_mul (hp _) (min_le_left _ _) (le_min ((M _).nonneg _) ((M _).nonneg _))
        (p.nonneg _)
    · exact mul_le_mul (hp _) (min_le_right _ _) (le_min ((M _).nonneg _) ((M _).nonneg _))
        (p.nonneg _)
  have hH := hell_nonneg (L x).pmf (L (x + s)).pmf
  have h6 := mul_le_mul_of_nonneg_left hB hl
  nlinarith [mul_le_mul_of_nonneg_right h5 hH, mul_le_mul_of_nonneg_right h6 hH]

omit [AddCommGroup G] in
lemma core_expect (p : ProbDist (G × G)) (L : G → ProbDist U) (M : G → ProbDist V)
    (f : U → ℝ) (g : V → ℝ) :
    ∑ t, (coreJoint p L M).pmf t * (f t.2.1 * g t.2.2) =
      ∑ t, p.pmf t * ((∑ u, (L t.1).pmf u * f u) * ∑ v, (M t.2).pmf v * g v) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_mul_sum, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [coreJoint, kprod, ProbDist.prod]; ring

omit [AddCommGroup G] in
/-- `Cov(f(U), g(V))² ≤ 4 I(U;V)` in nats, for `|f|, |g| ≤ 1`. -/
theorem cov_sq_le (p : ProbDist (G × G)) (L : G → ProbDist U) (M : G → ProbDist V)
    (f : U → ℝ) (g : V → ℝ) (hf : ∀ u, |f u| ≤ 1) (hg : ∀ v, |g v| ≤ 1) :
    (∑ t, p.pmf t * ((∑ u, (L t.1).pmf u * f u) * ∑ v, (M t.2).pmf v * g v) -
      (∑ t, p.pmf t * ∑ u, (L t.1).pmf u * f u) * ∑ t, p.pmf t * ∑ v, (M t.2).pmf v * g v) ^ 2 ≤
      4 * (Real.log 2 * mutualInfo (lawUV p L M)) := by
  rw [mutualInfo_eq_klDivergence]
  have h := test_sq_le_klDivergence (lawUV p L M) _ (absCont_prod_marginals _)
    (fun w => f w.1 * g w.2) (fun w => by
      rw [abs_mul]
      nlinarith [hf w.1, hg w.2, abs_nonneg (f w.1), abs_nonneg (g w.2)])
  refine le_trans (le_of_eq ?_) h
  congr 1
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  have e1 : ∑ w, (lawUV p L M).pmf w * (f w.1 * g w.2) =
      ∑ t, p.pmf t * ((∑ u, (L t.1).pmf u * f u) * ∑ v, (M t.2).pmf v * g v) := by
    unfold lawUV
    rw [map_expect]; exact core_expect p L M f g
  have e2 : ∑ w, ((lawUV p L M).fst.prod (lawUV p L M).snd).pmf w * (f w.1 * g w.2) =
      (∑ u, (lawUV p L M).fst.pmf u * f u) * ∑ v, (lawUV p L M).snd.pmf v * g v := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [ProbDist.prod]; ring
  have e3 : ∑ u, (lawUV p L M).fst.pmf u * f u = ∑ t, p.pmf t * ∑ u, (L t.1).pmf u * f u := by
    rw [fst_eq_map, map_expect]
    unfold lawUV
    rw [map_expect _ _ (fun w : U × V => f w.1)]
    have := core_expect p L M f (fun _ => 1)
    simp only [mul_one, (M _).sum_one] at this
    exact this
  have e4 : ∑ v, (lawUV p L M).snd.pmf v * g v = ∑ t, p.pmf t * ∑ v, (M t.2).pmf v * g v := by
    rw [snd_eq_map, map_expect]
    unfold lawUV
    rw [map_expect _ _ (fun w : U × V => g w.2)]
    have := core_expect p L M (fun _ => 1) g
    simp only [mul_one, one_mul, (L _).sum_one] at this
    exact this
  rw [e1, e2, e3, e4]

lemma sqrt_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    √(∑ i ∈ s, a i) ≤ ∑ i ∈ s, √(a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have h0 : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg fun j _ => ha j
    have h1 : √(a i + ∑ j ∈ s, a j) ≤ √(a i) + √(∑ j ∈ s, a j) := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt (ha i), Real.sq_sqrt h0,
        mul_nonneg (Real.sqrt_nonneg (a i)) (Real.sqrt_nonneg (∑ j ∈ s, a j))]
    linarith

omit [AddCommGroup G] in
/-- If the rows of `L` on the two level sets of the sign function `χ` have Bhattacharyya
coefficient at most `β`, some `f(U) ∈ [-1,1]` reproduces `χ(X)` with mean error at most `2 β |G|`. -/
theorem exists_decoder (w : ProbDist G) (L : G → ProbDist U) (χ : G → ℝ)
    (hχ : ∀ x, χ x = 1 ∨ χ x = -1) {β : ℝ} (hβ : 0 ≤ β)
    (hsep : ∀ x x', χ x ≠ χ x' → bhat (L x).pmf (L x').pmf ≤ β) :
    ∃ f : U → ℝ, (∀ u, |f u| ≤ 1) ∧
      ∑ x, w.pmf x * |∑ u, (L x).pmf u * f u - χ x| ≤ 2 * β * Fintype.card G := by
  classical
  set A : U → ℝ := fun u => ∑ x ∈ Finset.univ.filter (fun x => χ x = 1), w.pmf x * (L x).pmf u
  set B : U → ℝ := fun u => ∑ x ∈ Finset.univ.filter (fun x => ¬ χ x = 1), w.pmf x * (L x).pmf u
  have hnn : ∀ x u, 0 ≤ w.pmf x * (L x).pmf u := fun x u => mul_nonneg (w.nonneg _) ((L _).nonneg _)
  have hA0 : ∀ u, 0 ≤ A u := fun u => Finset.sum_nonneg fun x _ => hnn x u
  have hB0 : ∀ u, 0 ≤ B u := fun u => Finset.sum_nonneg fun x _ => hnn x u
  set f : U → ℝ := fun u => if B u ≤ A u then 1 else -1 with hf
  refine ⟨f, fun u => ?_, ?_⟩
  · simp only [hf]; split_ifs <;> simp
  have hm1 : ∀ x, ¬ χ x = 1 → χ x = -1 := fun x hx => (hχ x).resolve_left hx
  -- pointwise error in `x`
  have h1 : ∀ x, |∑ u, (L x).pmf u * f u - χ x| ≤ ∑ u, (L x).pmf u * |f u - χ x| := by
    intro x
    have : ∑ u, (L x).pmf u * f u - χ x = ∑ u, (L x).pmf u * (f u - χ x) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (L x).sum_one, one_mul]
    rw [this]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    rw [abs_mul, abs_of_nonneg ((L x).nonneg u)]
  -- pointwise error in `u`
  have h2 : ∀ u, ∑ x, w.pmf x * (L x).pmf u * |f u - χ x| ≤ 2 * (√(A u) * √(B u)) := by
    intro u
    have hs : ∑ x, w.pmf x * (L x).pmf u * |f u - χ x| = A u * |f u - 1| + B u * |f u + 1| := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => χ x = 1)]
      simp only [A, B, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
      · exact Finset.sum_congr rfl fun x hx => by
          rw [hm1 x (Finset.mem_filter.1 hx).2, sub_neg_eq_add]
    rw [hs]
    have hA2 := Real.mul_self_sqrt (hA0 u)
    have hB2 := Real.mul_self_sqrt (hB0 u)
    simp only [hf]
    split_ifs with h
    · have := Real.sqrt_le_sqrt h
      norm_num
      nlinarith [Real.sqrt_nonneg (B u)]
    · have := Real.sqrt_le_sqrt (not_le.1 h).le
      norm_num
      nlinarith [Real.sqrt_nonneg (A u)]
  have h3 : ∀ u, √(A u) * √(B u) ≤ ∑ x ∈ Finset.univ.filter (fun x => χ x = 1),
      ∑ x' ∈ Finset.univ.filter (fun x => ¬ χ x = 1),
        (√(w.pmf x) * √(w.pmf x')) * (√((L x).pmf u) * √((L x').pmf u)) := by
    intro u
    refine (mul_le_mul (sqrt_sum_le _ _ fun x => hnn x u) (sqrt_sum_le _ _ fun x => hnn x u)
      (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)).trans (le_of_eq ?_)
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [Real.sqrt_mul (w.nonneg _), Real.sqrt_mul (w.nonneg _)]; ring
  have hcard : ∑ x : G, ∑ x' : G, (w.pmf x + w.pmf x') / 2 = Fintype.card G := by
    simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.sum_div, w.sum_one]; ring
  calc ∑ x, w.pmf x * |∑ u, (L x).pmf u * f u - χ x|
      ≤ ∑ x, w.pmf x * ∑ u, (L x).pmf u * |f u - χ x| :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h1 x) (w.nonneg x)
    _ = ∑ u, ∑ x, w.pmf x * (L x).pmf u * |f u - χ x| := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum, mul_assoc]
    _ ≤ ∑ u, 2 * ∑ x ∈ Finset.univ.filter (fun x => χ x = 1),
          ∑ x' ∈ Finset.univ.filter (fun x => ¬ χ x = 1),
          (√(w.pmf x) * √(w.pmf x')) * (√((L x).pmf u) * √((L x').pmf u)) :=
        Finset.sum_le_sum fun u _ => (h2 u).trans (by linarith [h3 u])
    _ = 2 * ∑ x ∈ Finset.univ.filter (fun x => χ x = 1),
          ∑ x' ∈ Finset.univ.filter (fun x => ¬ χ x = 1),
          (√(w.pmf x) * √(w.pmf x')) * bhat (L x).pmf (L x').pmf := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [bhat, Finset.mul_sum]
    _ ≤ 2 * ∑ x ∈ Finset.univ.filter (fun x => χ x = 1),
          ∑ x' ∈ Finset.univ.filter (fun x => ¬ χ x = 1), β * ((w.pmf x + w.pmf x') / 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx =>
          Finset.sum_le_sum fun x' hx' => ?_) (by norm_num)
        have hne : χ x ≠ χ x' := by
          rw [(Finset.mem_filter.1 hx).2]; exact fun h => (Finset.mem_filter.1 hx').2 h.symm
        have hb := hsep x x' hne
        have hw : √(w.pmf x) * √(w.pmf x') ≤ (w.pmf x + w.pmf x') / 2 := by
          nlinarith [sq_nonneg (√(w.pmf x) - √(w.pmf x')), Real.sq_sqrt (w.nonneg x),
            Real.sq_sqrt (w.nonneg x')]
        have h0 : 0 ≤ √(w.pmf x) * √(w.pmf x') :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        calc _ ≤ √(w.pmf x) * √(w.pmf x') * β := mul_le_mul_of_nonneg_left hb h0
          _ ≤ (w.pmf x + w.pmf x') / 2 * β := mul_le_mul_of_nonneg_right hw hβ
          _ = _ := mul_comm _ _
    _ ≤ 2 * ∑ x, ∑ x', β * ((w.pmf x + w.pmf x') / 2) := by
        have hnn' : ∀ x x', 0 ≤ β * ((w.pmf x + w.pmf x') / 2) := fun x x' =>
          mul_nonneg hβ (by linarith [w.nonneg x, w.nonneg x'])
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine (Finset.sum_le_univ_sum_of_nonneg fun x => Finset.sum_nonneg fun x' _ =>
          hnn' x x').trans ?_
        exact Finset.sum_le_sum fun x _ => Finset.sum_le_univ_sum_of_nonneg fun x' => hnn' x x'
    _ = 2 * β * Fintype.card G := by
        simp_rw [← Finset.mul_sum]; rw [hcard]; ring

end InfoTheory.PaperProofs.KornerMartonModuloSum
