import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.Model
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Uniform edge density, cliques, and the coordinate `L²` marginal bound
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityRandomGraphs

open InfoTheory InfoTheory.Known

section pairsIn
variable {V : Type*} [DecidableEq V]

/-- Unordered pairs of distinct vertices of `S`. -/
def pairsIn (S : Finset V) : Finset (Sym2 V) := S.offDiag.image fun a => s(a.1, a.2)

lemma mem_pairsIn {S : Finset V} {u v : V} : s(u, v) ∈ pairsIn S ↔ u ∈ S ∧ v ∈ S ∧ u ≠ v := by
  simp only [pairsIn, Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb, hab⟩, h⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hab⟩
    · exact ⟨hb, ha, hab.symm⟩
  · rintro ⟨hu, hv, h⟩
    exact ⟨u, v, ⟨hu, hv, h⟩, rfl⟩

lemma card_offDiag_filter (S : Finset V) (Q : Sym2 V → Prop) [DecidablePred Q] :
    (S.offDiag.filter fun a => Q s(a.1, a.2)).card = 2 * ((pairsIn S).filter Q).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun a : V × V => s(a.1, a.2))
    (t := (pairsIn S).filter Q)]
  · rw [Finset.sum_const_nat (m := 2), mul_comm]
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨huv, hq⟩ := Finset.mem_filter.1 he
      obtain ⟨hu, hv, hne⟩ := mem_pairsIn.1 huv
      have : ((S.offDiag.filter fun a => Q s(a.1, a.2)).filter
          fun a : V × V => s(a.1, a.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨-, h⟩; exact Sym2.eq_iff.1 h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨hu, hv, hne⟩, hq⟩, rfl⟩
          · exact ⟨⟨⟨hv, hu, hne.symm⟩, by rwa [Sym2.eq_swap]⟩, Sym2.eq_swap⟩
      rw [this, Finset.card_pair]
      intro h
      exact hne (Prod.ext_iff.1 h).1
  · intro a ha
    obtain ⟨ha, hq⟩ := Finset.mem_filter.1 ha
    rw [Finset.mem_offDiag] at ha
    exact Finset.mem_filter.2 ⟨mem_pairsIn.2 ha, hq⟩

lemma card_pairsIn (S : Finset V) : ((pairsIn S).card : ℝ) = S.card * (S.card - 1) / 2 := by
  have h := card_offDiag_filter S (fun _ => True)
  simp only [Finset.filter_true] at h
  rw [Finset.offDiag_card] at h
  have h3 : ((S.card * S.card - S.card : ℕ) : ℝ) = 2 * ((pairsIn S).card : ℝ) := by
    exact_mod_cast h
  rw [Nat.cast_sub (Nat.le_mul_self _)] at h3
  push_cast at h3; linarith

lemma pairsIn_subset_pairs [Fintype V] (S : Finset V) : pairsIn S ⊆ pairs V := by
  intro e he
  induction e using Sym2.ind with
  | _ u v => simpa [pairs] using (mem_pairsIn.1 he).2.2

/-- Number of edges of `G` inside `S`. -/
noncomputable def edgesIn (G : SimpleGraph V) (S : Finset V) : ℕ := by
  classical exact ((pairsIn S).filter fun e => e ∈ G.edgeSet).card

lemma edgesIn_graphOf (X : Finset (Sym2 V)) (S : Finset V) :
    edgesIn (graphOf X) S = (pairsIn S ∩ X).card := by
  classical
  unfold edgesIn
  congr 1
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_edgeSet, graphOf_adj]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, (mem_pairsIn.1 h.1).2.2⟩⟩

end pairsIn

/-- Every vertex set with at least `A log₂ n` vertices spans at least `(p/2) C(t,2)` edges. -/
def DensEvent (p A : ℝ) (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), A * lg n ≤ S.card →
    p / 2 * (S.card.choose 2 : ℝ) ≤ edgesIn G S

/-- Lower tail of a binomial variable at half its mean. -/
lemma Pr_lower_tail {ι : Type*} [DecidableEq ι] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {g F : Finset ι} (hF : F ⊆ g) :
    Pr p g (fun X => ((F ∩ X).card : ℝ) < p * F.card / 2) ≤ Real.exp (-(p * F.card / 8)) := by
  have hE := Ex_prod_ite (p := p) hF (1 / 2) 1
  have hstep : Pr p g (fun X => ((F ∩ X).card : ℝ) < p * F.card / 2) ≤
      Ex p g (fun X => (2 : ℝ) ^ (p * F.card / 2) * ∏ e ∈ F, if e ∈ X then (1 / 2 : ℝ) else 1) := by
    refine Ex_mono h0 h1 fun X _ => ?_
    rw [prod_ite_eq_pow]
    by_cases hX : ((F ∩ X).card : ℝ) < p * F.card / 2
    · rw [ind_true hX, one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
        ← Real.rpow_add (by norm_num)]
      exact Real.one_le_rpow (by norm_num) (by linarith)
    · rw [ind_false hX]; positivity
  refine hstep.trans ?_
  rw [Ex_const_mul, hE]
  have h2 : p * (1 / 2) + (1 - p) * 1 ≤ Real.exp (-(p / 2)) := by
    have := Real.add_one_le_exp (-(p / 2)); linarith
  have h3 : (p * (1 / 2) + (1 - p) * 1) ^ F.card ≤ Real.exp (-(p / 2)) ^ F.card :=
    pow_le_pow_left₀ (by linarith) h2 _
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
  rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hl : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
  have hpos : 0 ≤ p * F.card := by positivity
  nlinarith

/-- **Lemma 2(1).** -/
theorem dens_whp (p : unitInterval) (hp0 : (0 : ℝ) < p) {A : ℝ} (hA : 64 / (p : ℝ) ≤ A) :
    Whp p (fun n G => DensEvent p A n G) := by
  have hr : Filter.Tendsto (fun n : ℕ => Real.exp (Real.exp (-lg n)) - 1) Filter.atTop
      (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => Real.exp (-lg n)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_lg
    simpa using ((Real.continuous_exp.tendsto 0).comp h1).sub_const 1
  refine whp_of_le _ hr ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hL := one_le_lg hn
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hA64 : 64 ≤ A := by
    refine le_trans ?_ hA
    rw [le_div_iff₀ hp0]; linarith
  set x := Real.exp (-(2 * lg n)) with hx
  set T := (Finset.univ : Finset (Finset (Fin n))).filter fun S => A * lg n ≤ S.card with hT
  have hterm : ∀ S ∈ T, GP (Fin n) p (fun G => (edgesIn G S : ℝ) < p / 2 * (S.card.choose 2 : ℝ))
      ≤ x ^ S.card := by
    intro S hS
    have hSA := (Finset.mem_filter.1 hS).2
    have ht64 : (64 : ℝ) ≤ S.card := by nlinarith
    rw [GP_eq]
    simp only [edgesIn_graphOf]
    have h1 := Pr_lower_tail (p := (p : ℝ)) p.2.1 p.2.2 (pairsIn_subset_pairs S)
    have hc := card_pairsIn S
    rw [show (fun X => ((pairsIn S ∩ X).card : ℝ) < p / 2 * (S.card.choose 2 : ℝ)) =
      fun X => ((pairsIn S ∩ X).card : ℝ) < p * (pairsIn S).card / 2 by
        funext X; rw [hc, Nat.cast_choose_two]; congr 1; ring]
    refine h1.trans ?_
    rw [hx, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    rw [hc]
    have h2 : 64 * lg n ≤ p * S.card := by
      have : 64 / (p : ℝ) * lg n ≤ S.card := (mul_le_mul_of_nonneg_right hA (by linarith)).trans hSA
      rw [div_mul_eq_mul_div, div_le_iff₀ hp0] at this
      linarith
    have h3 : (S.card : ℝ) / 2 ≤ S.card - 1 := by linarith
    have h4 : 64 * lg n * (S.card / 2) ≤ p * S.card * (S.card - 1) :=
      mul_le_mul h2 h3 (by positivity) (by positivity)
    nlinarith
  calc GP (Fin n) p (fun G => ¬ DensEvent p A n G)
      ≤ GP (Fin n) p (fun G => ∃ S ∈ T, (edgesIn G S : ℝ) < p / 2 * (S.card.choose 2 : ℝ)) := by
        refine GP_mono p fun G hG => ?_
        unfold DensEvent at hG
        push Not at hG
        obtain ⟨S, hS, hlt⟩ := hG
        exact ⟨S, Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩, hlt⟩
    _ ≤ ∑ S ∈ T, x ^ S.card := (GP_exists_le p T _).trans (Finset.sum_le_sum hterm)
    _ ≤ (∑ S : Finset (Fin n), x ^ S.card) - 1 := by
        have hne : ∅ ∉ T := by
          intro h
          have := (Finset.mem_filter.1 h).2
          simp only [Finset.card_empty, Nat.cast_zero] at this
          nlinarith
        have h1 : ∑ S ∈ insert ∅ T, x ^ S.card ≤ ∑ S : Finset (Fin n), x ^ S.card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => pow_nonneg (Real.exp_nonneg _) _
        rw [Finset.sum_insert hne] at h1
        simp only [Finset.card_empty, pow_zero] at h1
        linarith
    _ = (x + 1) ^ n - 1 := by
        have h1 := Finset.sum_pow_mul_eq_add_pow x 1 (Finset.univ : Finset (Fin n))
        simp only [one_pow, mul_one, Finset.powerset_univ, Finset.card_univ,
          Fintype.card_fin] at h1
        rw [h1]
    _ ≤ Real.exp (Real.exp (-lg n)) - 1 := by
        have h1 : (x + 1) ^ n ≤ Real.exp x ^ n :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) n
        rw [← Real.exp_nat_mul] at h1
        have h2 : (n : ℝ) * x ≤ Real.exp (-lg n) := by
          rw [← exp_lg (by omega : 0 < n), hx, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          nlinarith [Real.log_two_lt_d9]
        linarith [Real.exp_le_exp.2 h2]

/-- **Lemma 2(2).** On the density event large sets contain large cliques. -/
theorem exists_clique {p A : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hA : 64 ≤ A) {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} (hG : DensEvent p A n G) (s : ℕ) (U : Finset (Fin n))
    (hU : A * lg n * (4 / p) ^ s ≤ U.card) :
    ∃ K ⊆ U, K.card = s + 1 ∧ G.IsClique (K : Set (Fin n)) := by
  classical
  have hL := one_le_lg hn
  have hAL : 64 ≤ A * lg n := by nlinarith
  have h4p : 1 ≤ 4 / p := by rw [le_div_iff₀ hp0]; linarith
  induction s generalizing U with
  | zero =>
    have hpos : (0 : ℝ) < U.card := by simp only [pow_zero, mul_one] at hU; linarith
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by exact_mod_cast hpos : 0 < U.card)
    exact ⟨{v}, by simpa using hv, by simp, by simp⟩
  | succ s ih =>
    have hpw : 1 ≤ (4 / p) ^ (s + 1) := one_le_pow₀ h4p
    have hUA : A * lg n ≤ U.card := by nlinarith
    have hU64 : (64 : ℝ) ≤ U.card := by linarith
    have he := hG U hUA
    rw [Nat.cast_choose_two] at he
    have hsum : (∑ v ∈ U, ((U.filter fun w => G.Adj v w).card : ℝ)) = 2 * edgesIn G U := by
      have h1 := card_offDiag_filter U (fun e => e ∈ G.edgeSet)
      have h2 : (U.offDiag.filter fun a => s(a.1, a.2) ∈ G.edgeSet) =
          (U ×ˢ U).filter fun a => G.Adj a.1 a.2 := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product,
          SimpleGraph.mem_edgeSet]
        exact ⟨fun h => ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩, fun h => ⟨⟨h.1.1, h.1.2, h.2.ne⟩, h.2⟩⟩
      rw [h2, Finset.card_filter, Finset.sum_product] at h1
      simp only [← Finset.card_filter] at h1
      unfold edgesIn
      exact_mod_cast h1
    obtain ⟨v, hv, hdeg⟩ : ∃ v ∈ U, p / 4 * U.card ≤ ((U.filter fun w => G.Adj v w).card : ℝ) := by
      by_contra! hcon
      have hne : U.Nonempty := Finset.card_pos.1 (by
        have : (0 : ℝ) < U.card := by linarith
        exact_mod_cast this)
      have h1 := Finset.sum_lt_sum_of_nonempty hne hcon
      rw [hsum, Finset.sum_const, nsmul_eq_mul] at h1
      nlinarith [mul_pos hp0 (by linarith : (0 : ℝ) < U.card)]
    obtain ⟨K, hK, hKc, hKcl⟩ := ih (U.filter fun w => G.Adj v w) (by
      refine le_trans ?_ hdeg
      have h1 := mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ p / 4)
      refine le_trans (le_of_eq ?_) h1
      rw [pow_succ]; field_simp)
    have hvK : v ∉ K := fun h => G.loopless.irrefl v (Finset.mem_filter.1 (hK h)).2
    refine ⟨insert v K, ?_, by rw [Finset.card_insert_of_notMem hvK, hKc], ?_⟩
    · exact Finset.insert_subset hv (hK.trans (Finset.filter_subset _ _))
    · rw [Finset.coe_insert, SimpleGraph.isClique_insert]
      exact ⟨hKcl, fun w hw _ => (Finset.mem_filter.1 (hK hw)).2⟩

/-- The bound `B_j = (D L)^j j! q^{j(j+1)/4}`, with `q = 1/p`. -/
noncomputable def Bd (p D : ℝ) (n j : ℕ) : ℝ :=
  (D * lg n) ^ j * j.factorial * p⁻¹ ^ (((j : ℝ) * (j + 1)) / 4)

/-- `g = D L k q^{k/2}`. -/
noncomputable def gB (p D : ℝ) (n k : ℕ) : ℝ := D * lg n * k * p⁻¹ ^ ((k : ℝ) / 2)

lemma Bd_zero (p D : ℝ) (n : ℕ) : Bd p D n 0 = 1 := by simp [Bd]

lemma Bd_pos {p D : ℝ} (hp : 0 < p) (hD : 0 < D) {n : ℕ} (hL : 1 ≤ lg n) (j : ℕ) :
    0 < Bd p D n j := by
  unfold Bd; have : 0 < lg n := by linarith
  positivity

lemma gB_pos {p D : ℝ} (hp : 0 < p) (hD : 0 < D) {n k : ℕ} (hL : 1 ≤ lg n) (hk : 1 ≤ k) :
    0 < gB p D n k := by
  unfold gB; have : 0 < lg n := by linarith
  have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

lemma Bd_eq_gB_mul {p : ℝ} (hp : 0 < p) (D : ℝ) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Bd p D n k = gB p D n k * Bd p D n (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  unfold Bd gB
  rw [Nat.add_sub_cancel, Nat.factorial_succ, pow_succ,
    show ((((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1)) / 4) =
      ((j + 1 : ℕ) : ℝ) / 2 + ((j : ℝ) * (j + 1)) / 4 by push_cast; ring,
    Real.rpow_add (inv_pos.2 hp)]
  push_cast; ring

/-- Number of codewords with letter `v` in coordinate `i`. -/
def cnt {n k : ℕ} (C : Finset (Fin k → Fin n)) (i : Fin k) (v : Fin n) : ℕ :=
  (C.filter fun x => x i = v).card

lemma sum_cnt {n k : ℕ} (C : Finset (Fin k → Fin n)) (i : Fin k) :
    ∑ v, cnt C i v = C.card := by
  unfold cnt
  exact (Finset.card_eq_sum_card_fiberwise fun x _ => Finset.mem_univ (x i)).symm

lemma sum_cnt_clique {n k : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin k → Fin n)}
    (hC : IsIndepSet (strongPower G k) C) (i : Fin k) {K : Finset (Fin n)}
    (hK : G.IsClique (K : Set (Fin n))) :
    ∑ v ∈ K, cnt C i v ≤ indepNumber (strongPower G (k - 1)) := by
  have h1 : ∑ v ∈ K, cnt C i v = (C.filter fun x => x i ∈ K).card := by
    unfold cnt
    rw [Finset.card_eq_sum_card_fiberwise (s := C.filter fun x => x i ∈ K)
      (f := fun x : Fin k → Fin n => x i) (t := K)
      (fun x hx => (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2)]
    refine Finset.sum_congr rfl fun v hv => ?_
    congr 1
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2 ▸ hv⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [h1]
  have := card_le_of_compat (C := C.filter fun x => x i ∈ K)
    (fun x hx y hy => hC x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1) {i} (by
      intro x hx y hy t ht
      rw [Finset.mem_singleton] at ht
      subst ht
      by_cases h : x t = y t
      · exact Or.inl h
      · exact Or.inr (hK (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2 h))
  have h : k - ({i} : Finset (Fin k)).card = k - 1 := by simp
  rwa [h] at this

/-- **Lemma 2(3).** Coordinate `L²` marginal bound. -/
theorem l2_mass {p A a D : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hA : 64 ≤ A) (ha : 0 < a)
    (haq : (4 / p) ^ a ≤ p⁻¹ ^ (1 / 4 : ℝ)) (hD : 1 ≤ D) {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} (hG : DensEvent p A n G) {k : ℕ} (hk : 1 ≤ k)
    (hW : (indepNumber (strongPower G (k - 1)) : ℝ) ≤ Bd p D n (k - 1))
    {C : Finset (Fin k → Fin n)} (hC : IsIndepSet (strongPower G k) C)
    (hM : Bd p D n k < C.card) (i : Fin k) :
    ∑ v, ((cnt C i v : ℝ) / C.card) ^ 2 ≤ (A / D + 1 / a) / (k * gB p D n k) := by
  classical
  have hL := one_le_lg hn
  have hD0 : 0 < D := by linarith
  have hg := gB_pos (k := k) hp0 hD0 hL hk
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set g := gB p D n k with hgdef
  have hM0 : (0 : ℝ) < C.card := (Bd_pos hp0 hD0 hL k).trans hM
  set w : Fin n → ℝ := fun v => (cnt C i v : ℝ) / C.card with hw
  have hw0 : ∀ v, 0 ≤ w v := fun v => by positivity
  have hw1 : ∑ v, w v = 1 := by
    rw [hw, ← Finset.sum_div, ← Nat.cast_sum, sum_cnt, div_self hM0.ne']
  have hcl : ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → ∑ v ∈ K, w v < 1 / g := by
    intro K hK
    rw [hw, ← Finset.sum_div, ← Nat.cast_sum, div_lt_div_iff₀ hM0 hg]
    have h1 : ((∑ v ∈ K, cnt C i v : ℕ) : ℝ) ≤ Bd p D n (k - 1) :=
      le_trans (by exact_mod_cast sum_cnt_clique hC i hK) hW
    have h2 := Bd_eq_gB_mul hp0 D n hk
    rw [h2] at hM
    nlinarith
  set s := ⌊a * k⌋₊ with hs
  have hs1 : a * k < (s : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs2 : (s : ℝ) ≤ a * k := Nat.floor_le (by positivity)
  set U := Finset.univ.filter fun v => 1 / ((s + 1) * g) < w v with hU
  have hUcard : (U.card : ℝ) ≤ A * lg n * p⁻¹ ^ ((k : ℝ) / 4) := by
    by_contra! hcon
    have h1 : (4 / p) ^ s ≤ p⁻¹ ^ ((k : ℝ) / 4) := by
      have h4 : 1 ≤ 4 / p := by rw [le_div_iff₀ hp0]; linarith
      calc (4 / p) ^ s = (4 / p) ^ (s : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (4 / p) ^ (a * k) := Real.rpow_le_rpow_of_exponent_le h4 hs2
        _ = ((4 / p) ^ a) ^ (k : ℝ) := Real.rpow_mul (by positivity) _ _
        _ ≤ (p⁻¹ ^ (1 / 4 : ℝ)) ^ (k : ℝ) :=
            Real.rpow_le_rpow (by positivity) haq (by positivity)
        _ = _ := by rw [← Real.rpow_mul (by positivity)]; congr 1; ring
    obtain ⟨K, hKU, hKc, hK⟩ := exists_clique hp0 hp1 hA hn hG s U (le_trans (by gcongr) hcon.le)
    have h2 := hcl K hK
    have h3 : ∑ _v ∈ K, 1 / (((s : ℝ) + 1) * g) ≤ ∑ v ∈ K, w v :=
      Finset.sum_le_sum fun v hv => (Finset.mem_filter.1 (hKU hv)).2.le
    rw [Finset.sum_const, hKc, nsmul_eq_mul] at h3
    have h4 : ((s + 1 : ℕ) : ℝ) * (1 / (((s : ℝ) + 1) * g)) = 1 / g := by
      push_cast; field_simp
    linarith
  have hlight : ∑ v ∈ Uᶜ, w v ^ 2 ≤ 1 / ((s + 1) * g) := by
    calc ∑ v ∈ Uᶜ, w v ^ 2 ≤ ∑ v ∈ Uᶜ, 1 / ((s + 1) * g) * w v := by
          refine Finset.sum_le_sum fun v hv => ?_
          have : w v ≤ 1 / ((s + 1) * g) := by
            rw [Finset.mem_compl, hU, Finset.mem_filter, not_and, not_lt] at hv
            exact hv (Finset.mem_univ v)
          rw [sq]; exact mul_le_mul_of_nonneg_right this (hw0 v)
      _ = 1 / ((s + 1) * g) * ∑ v ∈ Uᶜ, w v := (Finset.mul_sum _ _ _).symm
      _ ≤ 1 / ((s + 1) * g) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← hw1]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hw0 v
      _ = _ := mul_one _
  have hheavy : ∑ v ∈ U, w v ^ 2 ≤ U.card * (1 / g) ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun v _ => ?_
    have := hcl {v} (by simp)
    rw [Finset.sum_singleton] at this
    exact pow_le_pow_left₀ (hw0 v) this.le 2
  rw [← Finset.sum_add_sum_compl U]
  have hq4 : 1 ≤ p⁻¹ ^ ((k : ℝ) / 4) :=
    Real.one_le_rpow (one_le_inv_iff₀.2 ⟨hp0, hp1⟩) (by positivity)
  have hgq : g = D * lg n * k * (p⁻¹ ^ ((k : ℝ) / 4) * p⁻¹ ^ ((k : ℝ) / 4)) := by
    rw [hgdef, gB, ← Real.rpow_add (inv_pos.2 hp0)]; congr 2; ring
  have hfin1 : (U.card : ℝ) * (1 / g) ^ 2 ≤ A / D / (k * g) := by
    refine (mul_le_mul_of_nonneg_right hUcard (by positivity)).trans ?_
    rw [div_div, one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    set Q := p⁻¹ ^ ((k : ℝ) / 4)
    have hQ0 : 0 < Q := by linarith
    have h1 : A * lg n * Q * (D * (k * g)) = A * g * (D * lg n * k * Q) := by ring
    have h2 : D * lg n * k * Q ≤ g := by
      rw [hgq]
      have : D * lg n * k * Q * 1 ≤ D * lg n * k * Q * Q :=
        mul_le_mul_of_nonneg_left hq4 (by positivity)
      linarith [this, show D * lg n * k * Q * Q = D * lg n * k * (Q * Q) by ring]
    rw [h1]
    calc A * g * (D * lg n * k * Q) ≤ A * g * g := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = A * g ^ 2 := by ring
  have hfin2 : 1 / (((s : ℝ) + 1) * g) ≤ 1 / a / (k * g) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [add_div]
  linarith

end InfoTheory.PaperProofs.ShannonCapacityRandomGraphs
