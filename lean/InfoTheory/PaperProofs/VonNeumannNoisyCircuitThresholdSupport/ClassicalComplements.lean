import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.InfoCore
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.Barriers
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.LinearResponse
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.SubpolySharing
import Mathlib.Analysis.Convex.Combination

/-!
# Complements to Lemma 2, Lemma 3 and Proposition 3

* Lemma 2 in divergence form, and the exact contraction coefficient of `BSC(d)`.
* Lemma 3: the garblings of `BSC(a)` form the convex hull of four vertices.
* Proposition 3 stated for the i.i.d. laws of every bias and for the actual noisy majority gate.
-/

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

open InfoTheory InfoTheory.PaperProofs.NoisyCircuitLinearResponse

/-! ## Lemma 2: divergence form -/

/-- `T` contracts Kullback--Leibler divergence by the factor `c`.  The KL contraction coefficient
of `T` is the least such `c`. -/
def KlContracts {U Y : Type*} [Fintype U] [Fintype Y] (T : Channel U Y) (c : ℝ) : Prop :=
  ∀ P Q : ProbDist U, AbsCont P Q →
    klNats (applyChannel T P) (applyChannel T Q) ≤ c * klNats P Q

lemma globalMi_fin_one {U Y : Type} [Fintype U] [Fintype Y] (T : Channel (Fin 1 → U) Y) {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ (X : Type) [Fintype X] (P : ProbDist (X × (Fin 1 → U))),
      miNats (jointWithChannel P T) ≤ c * miNats P) :
    GlobalMiIneq T {Finset.univ} (fun _ => c) := by
  intro X _ P
  rw [Finset.sum_singleton]
  refine (h X P).trans (mul_le_mul_of_nonneg_left ?_ hc)
  have h1 := miRV_mono P (fun xu => xu.1) (Z := fun xu => xu.2)
    (Z' := fun xu => restrictTuple (Finset.univ : Finset (Fin 1)) xu.2) (fun ω ω' hh => by
      funext j; exact congrFun hh ⟨j, Finset.mem_univ j⟩)
  unfold miRV at h1
  have h2 : P.map (fun ω => (ω.1, ω.2)) = P := by
    classical
    apply probDist_ext; intro a; rw [map_pmf]; simp
  rw [h2] at h1
  exact h1

/-- **Lemma 2, divergence form**: a binary-output channel whose success probabilities lie in
`[a, b]` contracts KL divergence by `η_bin(a, b)`. -/
theorem binary_output_klContracts {U : Type} [Fintype U] (L : Channel U Bool) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hL : ∀ u, a ≤ (L u).pmf true ∧ (L u).pmf true ≤ b) : KlContracts L (etaBin a b) := by
  classical
  intro P Q hac
  let e : U ≃ (Fin 1 → U) := (Equiv.funUnique (Fin 1) U).symm
  let L' : Channel (Fin 1 → U) Bool := fun f => L (f 0)
  have hη : 0 ≤ etaBin a b := sq_nonneg _
  have hloc := local_fisher_of_global_mi L' {Finset.univ} (fun _ => etaBin a b)
    (globalMi_fin_one L' hη (fun X _ R => binary_output_kl_sdpi L' ha0 hab hb1 (fun f => hL (f 0)) R))
  have hmapE : ∀ (R : ProbDist U) (f : Fin 1 → U), (R.map e).pmf f = R.pmf (f 0) := by
    intro R f
    rw [map_pmf, Finset.sum_eq_single (f 0)]
    · rw [if_pos]; exact e.apply_symm_apply f
    · intro u _ hu
      rw [if_neg]; intro h; apply hu; rw [← h]; rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  have hk := global_kl_of_local_fisher L' {Finset.univ} (fun _ => etaBin a b) (fun _ _ => hη) hloc
    (P.map e) (Q.map e) (fun f hf => by rw [hmapE] at hf ⊢; exact hac _ hf)
  rw [Finset.sum_singleton] at hk
  have hap : ∀ R : ProbDist U, applyChannel L' (R.map e) = applyChannel L R := by
    intro R; apply probDist_ext; intro y
    simp only [applyChannel]
    rw [← e.sum_comp]
    apply Finset.sum_congr rfl; intro u _
    rw [hmapE]; rfl
  let r : U ≃ ((j : (Finset.univ : Finset (Fin 1))) → U) :=
    { toFun := fun u _ => u
      invFun := fun g => g ⟨0, Finset.mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun g => by
        funext j; obtain ⟨j, hj⟩ := j; have : j = 0 := Subsingleton.elim _ _; subst this; rfl }
  have hmr : ∀ (R : ProbDist U) (u : U),
      ((R.map e).map (restrictTuple (U := fun _ => U) Finset.univ)).pmf (r u) = R.pmf u := by
    intro R u
    rw [map_map, map_pmf, Finset.sum_eq_single u]
    · rw [if_pos]; rfl
    · intro w _ hw
      rw [if_neg]; intro h; apply hw
      exact congrFun h ⟨0, Finset.mem_univ _⟩
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hap, hap] at hk
  refine hk.trans (le_of_eq ?_)
  congr 1
  rw [klNats_eq_sum, klNats_eq_sum, ← r.sum_comp]
  apply Finset.sum_congr rfl; intro u _
  rw [hmr, hmr]

/-- **Lemma 2, exact BSC coefficient**: `(1 - 2d)^2` is the least constant by which `BSC(d)`
contracts KL divergence, i.e. `η_KL(BSC(d)) = (1 - 2d)^2`, for every `d ∈ [0, 1/2]`. -/
theorem bsc_klContracts_isLeast {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    IsLeast {c : ℝ | KlContracts (bscChannel d hd0 (by linarith)) c} ((1 - 2 * d) ^ 2) := by
  have hpt : (bscChannel d hd0 (by linarith) true).pmf true = 1 - d := by
    simp [bscChannel, ProbDist.bernoulli]
  have hpf : (bscChannel d hd0 (by linarith) false).pmf true = d := by
    simp [bscChannel, ProbDist.bernoulli]
  constructor
  · have h := binary_output_klContracts (bscChannel d hd0 (by linarith)) hd0
      (by linarith : d ≤ 1 - d) (by linarith) (fun u => by
        cases u
        · rw [hpf]; exact ⟨le_rfl, by linarith⟩
        · rw [hpt]; exact ⟨by linarith, le_rfl⟩)
    have he : etaBin d (1 - d) = (1 - 2 * d) ^ 2 := by
      unfold etaBin
      rw [show (1 - d) * (1 - d) = (1 - d) ^ 2 by ring, show d * (1 - (1 - d)) = d ^ 2 by ring,
        Real.sqrt_sq (by linarith), Real.sqrt_sq hd0]
      ring
    rw [he] at h
    exact h
  · intro c hc
    let T : Channel (Fin 1 → Bool) Bool := fun f => bscChannel d hd0 (by linarith) (f 0)
    let α : Finset (Fin 1) → ℝ := fun A => if A = Finset.univ then c else 0
    have hmi : ∀ (X : Type) [Fintype X] (P : ProbDist (X × (Fin 1 → Bool))),
        miNats (jointWithChannel P T) ≤ ∑ A : Finset (Fin 1), α A *
          miNats (ProbDist.map (fun xu => (xu.1, restrictTuple A xu.2)) P) := by
      classical
      intro X _ P
      have hrhs : ∑ A : Finset (Fin 1), α A *
          miNats (ProbDist.map (fun xu => (xu.1, restrictTuple A xu.2)) P) =
          c * miNats (ProbDist.map (fun xu => (xu.1, restrictTuple Finset.univ xu.2)) P) := by
        rw [Finset.sum_eq_single Finset.univ]
        · simp [α]
        · intro A _ hA; simp only [α, if_neg hA, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hrhs]
      -- pass to the single coordinate
      let R : ProbDist (X × Bool) := P.map (fun xu => (xu.1, xu.2 0))
      have hR1 : miNats (ProbDist.map (fun xu => (xu.1, restrictTuple Finset.univ xu.2)) P) =
          miNats R :=
        miRV_congr P (fun xu => xu.1)
          (Z := fun xu => restrictTuple (U := fun _ => Bool) (Finset.univ : Finset (Fin 1)) xu.2)
          (Z' := fun xu => xu.2 0) (fun ω ω' => by
            constructor
            · intro h; funext j; obtain ⟨j, hj⟩ := j
              have : j = 0 := Subsingleton.elim _ _; subst this; exact h
            · intro h; exact congrFun h ⟨0, Finset.mem_univ _⟩)
      have hR2 : jointWithChannel P T = jointWithChannel R (bscChannel d hd0 (by linarith)) := by
        apply probDist_ext; rintro ⟨x, y⟩
        simp only [jointWithChannel, R]
        let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
        rw [← e.sum_comp]
        apply Finset.sum_congr rfl; intro b _
        rw [map_pmf, Fintype.sum_prod_type, Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single (e b)]
          · rw [if_pos (show ((x, e b).1, (x, e b).2 0) = (x, b) from rfl)]; rfl
          · intro f _ hf; rw [if_neg]; intro h; apply hf
            have h2 : f 0 = b := congrArg Prod.snd h
            funext j; have : j = 0 := Subsingleton.elim _ _; subst this; exact h2
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x' _ hx; apply Finset.sum_eq_zero; intro f _
          rw [if_neg]; intro h; exact hx (congrArg Prod.fst h)
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hR1, hR2, miNats_eq_sum_klNats, miNats_eq_sum_klNats, Finset.mul_sum]
      apply Finset.sum_le_sum; intro x _
      rw [jointWithChannel_fst, jointWithChannel_snd, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (R.fst.nonneg x)
      rw [condDist_jointWithChannel]
      exact hc _ _ (absCont_condDist_snd _ _)
    have hlb := two_point_coord_lower_bound T α hmi 0 (fun _ => true) (fun _ => false)
      (by simp) (fun i hi => absurd (Subsingleton.elim i 0) hi) (by
        change (bscChannel d hd0 _ true).pmf true + (bscChannel d hd0 _ false).pmf true = 1
        rw [hpt, hpf]; ring)
    have hl : ((T fun _ => true).pmf true - (T fun _ => false).pmf true) ^ 2 = (1 - 2 * d) ^ 2 := by
      change ((bscChannel d hd0 _ true).pmf true - (bscChannel d hd0 _ false).pmf true) ^ 2 = _
      rw [hpt, hpf]; ring
    rw [hl] at hlb
    refine hlb.trans (le_of_eq ?_)
    rw [Finset.sum_eq_single Finset.univ]
    · simp [α]
    · intro A _ hA; simp only [α, if_neg hA, ite_self]
    · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Lemma 3: the quadrilateral as a convex hull -/

/-- **Lemma 3, hull form**: `(p₀, p₁)` is a garbling of `BSC(a)` iff it lies in the convex hull of
`(0,0), (1,1), (a,1-a), (1-a,a)`. -/
theorem isGarblingOfBsc_iff_mem_convexHull (a p₀ p₁ : ℝ) :
    IsGarblingOfBsc a p₀ p₁ ↔
      (p₀, p₁) ∈ convexHull ℝ ({(0, 0), (1, 1), (a, 1 - a), (1 - a, a)} : Set (ℝ × ℝ)) := by
  constructor
  · rintro ⟨q₀, q₁, h1, h2, h3, h4, rfl, rfl⟩
    have hc := convex_convexHull ℝ ({(0, 0), (1, 1), (a, 1 - a), (1 - a, a)} : Set (ℝ × ℝ))
    have m1 : ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ ({(0, 0), (1, 1), (a, 1 - a), (1 - a, a)} : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    have m2 : ((1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ ({(0, 0), (1, 1), (a, 1 - a), (1 - a, a)} : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    have m3 : (a, 1 - a) ∈ convexHull ℝ ({(0, 0), (1, 1), (a, 1 - a), (1 - a, a)} : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    have m4 : (1 - a, a) ∈ convexHull ℝ ({(0, 0), (1, 1), (a, 1 - a), (1 - a, a)} : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    have k1 := hc m1 m3 (by linarith : 0 ≤ 1 - q₁) h3 (by ring)
    have k2 := hc m4 m2 (by linarith : 0 ≤ 1 - q₁) h3 (by ring)
    have k3 := hc k1 k2 (by linarith : 0 ≤ 1 - q₀) h1 (by ring)
    convert k3 using 1
    ext <;> simp <;> ring
  · intro h
    have hsub : convexHull ℝ ({(0, 0), (1, 1), (a, 1 - a), (1 - a, a)} : Set (ℝ × ℝ)) ⊆
        {p : ℝ × ℝ | IsGarblingOfBsc a p.1 p.2} := by
      apply convexHull_min
      · intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact ⟨0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp, by simp⟩
        · exact ⟨1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp, by simp⟩
        · exact ⟨0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp, by simp⟩
        · exact ⟨1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp, by simp⟩
      · rintro ⟨x₀, x₁⟩ ⟨q₀, q₁, h1, h2, h3, h4, hx0, hx1⟩ ⟨y₀, y₁⟩
          ⟨r₀, r₁, g1, g2, g3, g4, hy0, hy1⟩ s t hs ht hst
        dsimp only at hx0 hx1 hy0 hy1
        refine ⟨s * q₀ + t * r₀, s * q₁ + t * r₁, by positivity, ?_, by positivity, ?_, ?_, ?_⟩
        · nlinarith
        · nlinarith
        · simp [hx0, hy0]; ring
        · simp [hx1, hy1]; ring
    exact hsub h

/-! ## Proposition 3 for the i.i.d. laws and the actual gate -/

/-- The product law `μ_t^{⊗n}` of i.i.d. spins of mean `t` (`true` is the spin `+1`). -/
noncomputable def biasWeight {n : ℕ} (t : ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i, if x i then (1 + t) / 2 else (1 - t) / 2

lemma biasWeight_eq_pow {n : ℕ} (t : ℝ) (x : Fin n → Bool) :
    biasWeight t x = ((1 + t) / 2) ^ (Finset.univ.filter (fun i => x i)).card *
      ((1 - t) / 2) ^ (n - (Finset.univ.filter (fun i => x i)).card) := by
  unfold biasWeight
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => x i = true)
  rw [Finset.card_univ, Fintype.card_fin] at h
  omega

/-- The slope at `t = 0` of the mean of `F` under `μ_t^{⊗n}` is the uniform correlation of `F`
with the spin sum. -/
theorem hasDerivAt_biasWeight_mean {n : ℕ} (F : (Fin n → Bool) → ℝ) :
    HasDerivAt (fun t => ∑ x, biasWeight t x * F x)
      ((1 / (2 : ℝ) ^ n) * ∑ x, F x * spinSum x) 0 := by
  have h1 : ∀ x : Fin n → Bool, HasDerivAt (fun t => biasWeight t x)
      ((1 / (2 : ℝ) ^ n) * spinSum x) 0 := by
    intro x
    have h2 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun t : ℝ => if x i then (1 + t) / 2 else (1 - t) / 2)
          (if x i then 1 / 2 else -(1 / 2)) 0 := by
      intro i _
      split_ifs
      · simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).div_const 2
      · have := ((hasDerivAt_id (0 : ℝ)).const_sub 1).div_const 2
        have h9 : -(1 / 2 : ℝ) = -1 / 2 := by norm_num
        rw [h9]; exact this
    have h3 := HasDerivAt.fun_finsetProd h2
    unfold biasWeight
    convert h3 using 1
    unfold spinSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    have h4 : ∏ j ∈ Finset.univ.erase i, (if x j then (1 + (0 : ℝ)) / 2 else (1 - 0) / 2) =
        (1 / 2) ^ (n - 1) := by
      rw [Finset.prod_congr rfl (fun j _ => show (if x j then (1 + (0 : ℝ)) / 2 else (1 - 0) / 2) = 1 / 2 by
        split_ifs <;> norm_num), Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    rw [h4, smul_eq_mul]
    have hn : n = (n - 1) + 1 := by have := i.2; omega
    have h5 : (1 / (2 : ℝ) ^ n) = (1 / 2) ^ (n - 1) * (1 / 2) := by
      conv_lhs => rw [hn]
      rw [pow_succ, one_div_pow]; field_simp
    rw [h5]; split_ifs <;> ring
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) (fun x _ => (h1 x).mul_const (F x))
  convert h2 using 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _; ring

lemma sum_bool3 (f : (Fin 3 → Bool) → ℝ) :
    ∑ u : Fin 3 → Bool, f u =
      f ![false, false, false] + f ![false, false, true] + f ![false, true, false] +
      f ![false, true, true] + f ![true, false, false] + f ![true, false, true] +
      f ![true, true, false] + f ![true, true, true] := by
  let e : Bool × Bool × Bool ≃ (Fin 3 → Bool) :=
    { toFun := fun t => ![t.1, t.2.1, t.2.2]
      invFun := fun u => (u 0, u 1, u 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun u => by ext i; fin_cases i <;> rfl }
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_mk]
  ring

/-- The output spin mean of a `δ`-noisy `MAJ_3` gate whose three parents also pass through
independent `BSC(δ)`, given parent bits `u`. -/
noncomputable def noisyMaj3Mean (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (u : Fin 3 → Bool) : ℝ :=
  2 * (effectiveGateChannel maj3Fn Finset.univ δ δ h0 h1 h0 h1 u).pmf true - 1

lemma noisyMaj3Mean_sixth (u : Fin 3 → Bool) :
    noisyMaj3Mean (1 / 6) (by norm_num) (by norm_num) u =
      ((2 / 3 : ℝ) / 2) * (2 / 3 * ((if u 0 then (1 : ℝ) else -1) + (if u 1 then 1 else -1) +
        (if u 2 then 1 else -1)) - (2 / 3) ^ 3 * ((if u 0 then (1 : ℝ) else -1) *
        (if u 1 then 1 else -1) * (if u 2 then 1 else -1))) := by
  unfold noisyMaj3Mean effectiveGateChannel ProbDist.bernoulli
  dsimp only
  rw [sum_bool3]
  simp only [Fin.prod_univ_three, Finset.mem_univ, ↓reduceIte, maj3Fn]
  rcases Bool.eq_false_or_eq_true (u 0) with h0 | h0 <;>
  rcases Bool.eq_false_or_eq_true (u 1) with h1 | h1 <;>
  rcases Bool.eq_false_or_eq_true (u 2) with h2 | h2 <;>
  simp [h0, h1, h2] <;> norm_num

/-- **Proposition 3 (pairwise-marginal obstruction at `δ = 1/6`).** There are three Boolean
functions `U_0, U_1, U_2` of ten bits such that, for i.i.d. inputs of every bias `t`, each pair
`(U_a, U_b)` has exactly the joint law of the corresponding pair of disjoint noiseless majorities,
while sending `(U_0, U_1, U_2)` through independent `BSC(1/6)` flips into a `1/6`-noisy majority
gate gives an output whose mean has derivative `325/324 > 1` at `t = 0`. -/
theorem pairwise_marginal_obstruction_law :
    ∃ U : Fin 3 → (Fin 10 → Bool) → Bool,
      (∀ t : ℝ, t ∈ Set.Icc (-1 : ℝ) 1 → ∀ a b : Fin 3, a ≠ b → ∀ ya yb : Bool,
        (∑ x : Fin 10 → Bool, if U a x = ya ∧ U b x = yb then biasWeight t x else 0) =
          ∑ x : Fin 10 → Bool,
            if baseMaj3Triple a x = ya ∧ baseMaj3Triple b x = yb then biasWeight t x else 0) ∧
      HasDerivAt (fun t => ∑ x : Fin 10 → Bool, biasWeight t x *
        noisyMaj3Mean (1 / 6) (by norm_num) (by norm_num) (fun a => U a x)) (325 / 324) 0 ∧
      (1 : ℝ) < 325 / 324 := by
  obtain ⟨hcount, hslope⟩ := pairwise_marginal_obstruction
  refine ⟨perturbedTriple, ?_, ?_, by norm_num⟩
  · intro t _ a b hab ya yb
    have key : ∀ (V : Fin 3 → (Fin 10 → Bool) → Bool),
        (∑ x : Fin 10 → Bool, if V a x = ya ∧ V b x = yb then biasWeight t x else 0) =
          ∑ w : Fin 11, ((Finset.univ.filter (fun x : Fin 10 → Bool =>
            hammingWt10 x = w.1 ∧ V a x = ya ∧ V b x = yb)).card : ℝ) *
            (((1 + t) / 2) ^ w.1 * ((1 - t) / 2) ^ (10 - w.1)) := by
      intro V
      have hw : ∀ x : Fin 10 → Bool, hammingWt10 x < 11 := fun x => by
        have := Finset.card_le_univ (Finset.univ.filter (fun i : Fin 10 => x i = true))
        rw [Fintype.card_fin] at this
        unfold hammingWt10; omega
      have h1 : ∀ x : Fin 10 → Bool, (if V a x = ya ∧ V b x = yb then biasWeight t x else 0) =
          ∑ w : Fin 11, if hammingWt10 x = w.1 ∧ V a x = ya ∧ V b x = yb then
            (((1 + t) / 2) ^ w.1 * ((1 - t) / 2) ^ (10 - w.1)) else 0 := by
        intro x
        rw [Finset.sum_eq_single ⟨hammingWt10 x, hw x⟩]
        · by_cases hV : V a x = ya ∧ V b x = yb
          · rw [if_pos hV, if_pos ⟨rfl, hV⟩, biasWeight_eq_pow]; rfl
          · rw [if_neg hV, if_neg (fun h => hV h.2)]
        · intro w _ hne
          rw [if_neg]; rintro ⟨h, _⟩; exact hne (Fin.ext h.symm)
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [key, key]
    apply Finset.sum_congr rfl; intro w _
    rw [hcount a b hab w ya yb]
  · have h := hasDerivAt_biasWeight_mean (n := 10) (fun x =>
      noisyMaj3Mean (1 / 6) (by norm_num) (by norm_num) (fun a => perturbedTriple a x))
    have h2 : (1 / (2 : ℝ) ^ 10) * ∑ x : Fin 10 → Bool,
        noisyMaj3Mean (1 / 6) (by norm_num) (by norm_num) (fun a => perturbedTriple a x) *
          spinSum x = 325 / 324 := by
      refine Eq.trans ?_ hslope
      refine congrArg (fun z => (1 / (2 : ℝ) ^ 10) * z) (Finset.sum_congr rfl (fun x _ => ?_))
      rw [noisyMaj3Mean_sixth]
    exact h2 ▸ h

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
