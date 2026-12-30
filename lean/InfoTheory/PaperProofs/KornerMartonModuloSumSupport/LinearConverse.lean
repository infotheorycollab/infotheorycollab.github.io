import InfoTheory.PaperProofs.KornerMartonModuloSumSupport.LinearContraction

/-!
# Linear encoders

For affine descriptions `U = A X^m + a`, `V = B Y^m + b` (different maps allowed), the excess of
the Ahlswede–Han sum rate over `2 H(Z)` is at least `(1 - 2τ)` times the redundancy
`rank D - H(D Z^m)`, `D x = (A x, B x)`. A block-code converse follows by Fano's inequality.
-/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known Real

namespace InfoTheory.PaperProofs.KornerMartonModuloSum

attribute [local instance] boolAddGroup

variable {W : Type*} [AddCommGroup W] [Fintype W] {m : ℕ}

noncomputable local instance (K : AddSubgroup (Fin m → Bool)) : Fintype K := Fintype.ofFinite _

/-- Mean of `Q` over the coset of the kernel. -/
noncomputable def cosetMean (K : AddSubgroup (Fin m → Bool)) (Q : (Fin m → Bool) → ℝ)
    (t : Fin m → Bool) : ℝ := (∑ k : K, Q (t + k)) / Nat.card K

lemma sgn_add (a b : Bool) : sgn (a + b) = sgn a * sgn b := sgn_xor a b

lemma sgn_sq (a : Bool) : sgn a * sgn a = 1 := by cases a <;> simp [sgn]

lemma noiseK_translate (c : Fin m → ℝ) (t t' k : Fin m → Bool) :
    noiseK c (t + k) (t' + k) = noiseK c t t' := by
  unfold noiseK
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, Pi.add_apply, sgn_add, sgn_add]
  have := sgn_sq (k i)
  congr 3
  calc _ = sgn (t i) * sgn (t' i) * (sgn (k i) * sgn (k i)) := by ring
    _ = _ := by rw [this, mul_one]

lemma cosetMean_noise (K : AddSubgroup (Fin m → Bool)) (c : Fin m → ℝ)
    (Q : (Fin m → Bool) → ℝ) : cosetMean K (noise c Q) = noise c (cosetMean K Q) := by
  funext t
  unfold cosetMean noise
  simp_rw [mul_div_assoc', Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm (s := (Finset.univ : Finset (Fin m → Bool)))]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  refine (Fintype.sum_equiv (Equiv.addRight (k : Fin m → Bool)) _ _ fun t' => ?_).symm
  simp only [Equiv.coe_addRight]
  rw [noiseK_translate]

section Lift

variable (D : (Fin m → Bool) →+ W) (q : ProbDist (Fin m → Bool))

lemma sum_ker_eq (t : Fin m → Bool) : ∑ k : D.ker, q.pmf (t + k) = (q.map D).pmf (D t) := by
  classical
  unfold ProbDist.map
  dsimp only
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ => t + (k : Fin m → Bool)) (fun k _ => ?_) (fun k _ k' _ h => ?_)
    (fun x hx => ?_) (fun k _ => rfl)
  · have := (AddMonoidHom.mem_ker).1 k.2
    simp [this]
  · exact Subtype.ext (add_left_cancel h)
  · have hx' : D x = D t := by simpa using hx
    refine ⟨⟨t + x, ?_⟩, Finset.mem_univ _, ?_⟩
    · rw [AddMonoidHom.mem_ker, map_add, hx', ← map_add, word_add_self, map_zero]
    · simp only; rw [← add_assoc, word_add_self, zero_add]

omit [Fintype W] in
lemma card_ker_pos : (0 : ℝ) < Nat.card D.ker := by exact_mod_cast Nat.card_pos

/-- The coset average of `q` as a probability law. -/
noncomputable def liftDist : ProbDist (Fin m → Bool) where
  pmf := cosetMean D.ker q.pmf
  nonneg := fun t => div_nonneg (Finset.sum_nonneg fun k _ => q.nonneg _) (card_ker_pos D).le
  sum_one := by
    unfold cosetMean
    rw [← Finset.sum_div, Finset.sum_comm]
    have : ∀ k : D.ker, ∑ t, q.pmf (t + k) = 1 := fun k => by
      rw [← q.sum_one]; exact Equiv.sum_comp (Equiv.addRight (k : Fin m → Bool)) q.pmf
    simp_rw [this]
    have h := (card_ker_pos D).ne'
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card,
      div_self h]

lemma liftDist_pmf (t : Fin m → Bool) :
    (liftDist D q).pmf t = (q.map D).pmf (D t) / Nat.card D.ker := by
  simp only [liftDist, cosetMean, sum_ker_eq]

/-- `H(coset average) = H(D T) + log₂ |ker D|`. -/
lemma entropy_liftDist : shannonEntropy (liftDist D q) =
    shannonEntropy (q.map D) + log2 (Nat.card D.ker) := by
  have hK := card_ker_pos D
  have hmap : (liftDist D q).map D = q.map D := by
    refine map_eq_of_expect fun φ => ?_
    rw [map_expect]
    simp only [liftDist, cosetMean, div_mul_eq_mul_div, Finset.sum_mul]
    rw [← Finset.sum_div, Finset.sum_comm]
    have : ∀ k : D.ker, ∑ t, q.pmf (t + k) * φ (D t) = ∑ t, q.pmf t * φ (D t) := fun k => by
      rw [← Equiv.sum_comp (Equiv.addRight (k : Fin m → Bool)) fun t => q.pmf t * φ (D t)]
      refine Finset.sum_congr rfl fun t _ => ?_
      have := (AddMonoidHom.mem_ker).1 k.2
      simp [this]
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
      mul_div_cancel_left₀ _ hK.ne']
  rw [shannonEntropy_eq_sum_negMulLog, shannonEntropy_eq_sum_negMulLog]
  have h1 : ∀ t, negMulLog ((liftDist D q).pmf t) = (liftDist D q).pmf t *
      (-log ((q.map D).pmf (D t)) + log (Nat.card D.ker)) := fun t => by
    rw [liftDist_pmf]
    rcases ((q.map D).nonneg (D t)).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [negMulLog, log_div h.ne' hK.ne']; ring
  simp_rw [h1]
  rw [← map_expect (liftDist D q) D (fun w => -log ((q.map D).pmf w) + log (Nat.card D.ker)), hmap]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, (q.map D).sum_one, one_mul, add_div]
  congr 2
  exact Finset.sum_congr rfl fun w _ => by unfold negMulLog; ring

lemma defect_eq (q : ProbDist (Fin m → Bool)) :
    defect q.pmf = log 2 * (m - shannonEntropy q) := by
  have := log_two_pos.ne'
  unfold defect
  rw [q.sum_one, shannonEntropy_eq_sum_negMulLog]; field_simp

/-- `log₂ |range D| = m - log₂ |ker D|`. -/
lemma log_card_range : log2 (Nat.card D.range) = m - log2 (Nat.card D.ker) := by
  have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup D.ker
  have h2 : Nat.card ((Fin m → Bool) ⧸ D.ker) = Nat.card D.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange D).toEquiv
  rw [h2] at h
  have h3 : Nat.card (Fin m → Bool) = 2 ^ m := by simp [Nat.card_eq_fintype_card]
  rw [h3] at h
  have h4 : ((2 : ℝ) ^ m) = Nat.card D.range * Nat.card D.ker := by exact_mod_cast h
  have hR : (0 : ℝ) < Nat.card D.range := by exact_mod_cast Nat.card_pos
  have h5 := congrArg Real.log h4
  rw [log_pow, log_mul hR.ne' (card_ker_pos D).ne'] at h5
  have := log_two_pos.ne'
  unfold log2
  field_simp; linarith

lemma entropy_map_le_rank : shannonEntropy (q.map D) ≤ log2 (Nat.card D.range) := by
  have h := shannonEntropy_le_log2_card (liftDist D q)
  rw [entropy_liftDist] at h
  have h1 : log2 (Fintype.card (Fin m → Bool) : ℝ) = m := by
    have := log_two_pos.ne'
    simp [log2, log_pow, this]
  rw [h1] at h; rw [log_card_range]; linarith

end Lift

/-! ### The backward kernel from `Z` to `X` -/

variable (P : ProbDist (Bool × Bool))

/-- `μ_z = E[(-1)^X | Z = z]`. -/
noncomputable def muCond (z : Bool) : ℝ := (muX P + muY P * sgn z) / (1 + rhoZ P * sgn z)

/-- `τ = (μ_X² + μ_Y² - 2 ρ μ_X μ_Y) / (ρ² (1 - ρ²))`. -/
noncomputable def tauP : ℝ :=
  (muX P ^ 2 + muY P ^ 2 - 2 * rhoZ P * muX P * muY P) / (rhoZ P ^ 2 * (1 - rhoZ P ^ 2))

lemma one_add_rho_pos (hz : |rhoZ P| < 1) (z : Bool) : 0 < 1 + rhoZ P * sgn z := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hz
  cases z <;> simp [sgn] <;> linarith

lemma muCond_abs_le (hz : |rhoZ P| < 1) (z : Bool) : |muCond P z| ≤ 1 := by
  have h := one_add_rho_pos P hz z
  have h1 := P.nonneg (false, z)
  have h2 := P.nonneg (true, xor true z)
  rw [pmf_fourier] at h1 h2
  unfold muCond
  rw [abs_div, abs_of_pos h, div_le_one h, abs_le]
  cases z <;> simp [sgn] at h1 h2 ⊢ <;> constructor <;> linarith

lemma pmf_backward (hz : |rhoZ P| < 1) (x z : Bool) :
    P.pmf (x, x + z) = (zLaw P).pmf z * ((1 + muCond P z * sgn x) / 2) := by
  have h := (one_add_rho_pos P hz z).ne'
  have e : (1 + rhoZ P * sgn z) * (muCond P z) = muX P + muY P * sgn z := by
    unfold muCond; field_simp
  have h' : x + z = xor x z := rfl
  have h2 : sgn x * sgn x = 1 := sgn_sq x
  rw [zLaw_bool_pmf, pmf_fourier, h', sgn_xor x (xor x z), sgn_xor x z]
  have e3 : sgn x * (sgn x * sgn z) = sgn z := by rw [← mul_assoc, h2, one_mul]
  rw [e3]
  linear_combination (-(sgn x) / 4) * e

/-- Law of `X^m` given `Z^m = z`. -/
noncomputable def backK (hz : |rhoZ P| < 1) (z : Fin m → Bool) : ProbDist (Fin m → Bool) where
  pmf := fun x => ∏ i, (1 + muCond P (z i) * sgn (x i)) / 2
  nonneg := fun x => Finset.prod_nonneg fun i _ => by
    obtain ⟨h1, h2⟩ := abs_le.1 (muCond_abs_le P hz (z i))
    cases x i <;> simp [sgn] <;> linarith
  sum_one := by
    rw [← Fintype.prod_sum (fun i b => (1 + muCond P (z i) * sgn b) / 2)]
    exact Finset.prod_eq_one fun i _ => by rw [Fintype.sum_bool]; simp [sgn]; ring

lemma backK_eq_noise (hρ : rhoZ P ≠ 0) (hz : |rhoZ P| < 1) (z : Fin m → Bool) :
    (backK P hz z).pmf = noise (fun i => muCond P (z i) / rhoZ P) (zLaw (wordLaw P m)).pmf := by
  funext x
  change ∏ i, (1 + muCond P (z i) * sgn (x i)) / 2 = _
  unfold noise noiseK
  simp_rw [wordLaw_zLaw, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => (1 + muCond P (z i) / rhoZ P * (sgn (x i) * sgn b)) / 2 *
    (zLaw P).pmf b)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, zLaw_bool_pmf, zLaw_bool_pmf]
  cases x i <;> simp [sgn] <;> field_simp <;> ring

/-- `(Z^m, X^m)` as a kernel composition. -/
lemma zx_law (hz : |rhoZ P| < 1) : (wordLaw P m).map (fun t => (t.1 + t.2, t.1)) =
    kprod (zLaw (wordLaw P m)) (backK P hz) := by
  refine map_eq_of_expect fun φ => ?_
  let e : ((Fin m → Bool) × (Fin m → Bool)) ≃ ((Fin m → Bool) × (Fin m → Bool)) :=
    { toFun := fun t => (t.1 + t.2, t.1)
      invFun := fun s => (s.2, s.2 + s.1)
      left_inv := fun t => by simp [← add_assoc, word_add_self]
      right_inv := fun s => by simp [← add_assoc, word_add_self] }
  refine Fintype.sum_equiv e _ _ fun t => ?_
  obtain ⟨x, y⟩ := t
  have h : (wordLaw P m).pmf (x, y) = (kprod (zLaw (wordLaw P m)) (backK P hz)).pmf (x + y, x) := by
    simp only [kprod, wordLaw_zLaw, wordLaw_pmf, backK, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pmf_backward P hz]
    congr 2
    rw [Pi.add_apply, ← add_assoc, bool_add_self, zero_add]
  simp only [e, Equiv.coe_fn_mk, h]

lemma tau_eq (hρ : rhoZ P ≠ 0) (hz : |rhoZ P| < 1) :
    ∑ b, (zLaw P).pmf b * (muCond P b / rhoZ P) ^ 2 = tauP P := by
  have h1 := one_add_rho_pos P hz false
  have h2 := one_add_rho_pos P hz true
  simp only [sgn] at h1 h2
  have h1' : 1 + rhoZ P ≠ 0 := by simp at h1; linarith
  have h2' : 1 - rhoZ P ≠ 0 := by simp at h2; linarith
  have h3 : 1 - rhoZ P ^ 2 ≠ 0 := by
    rw [show 1 - rhoZ P ^ 2 = (1 - rhoZ P) * (1 + rhoZ P) by ring]; exact mul_ne_zero h2' h1'
  rw [Fintype.sum_bool, zLaw_bool_pmf, zLaw_bool_pmf]
  unfold muCond tauP
  simp only [sgn, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg_one, ← sub_eq_add_neg]
  rw [show 1 - rhoZ P ^ 2 = (1 - rhoZ P) * (1 + rhoZ P) by ring]
  field_simp; ring

/-! ### Redundancy inequality -/

/-- `H(D X^m | Z^m)` recovers all but a fraction `τ` of the redundancy of `D Z^m`. -/
theorem redundancy_contract (hρ : rhoZ P ≠ 0) (hz : |rhoZ P| < 1)
    (hc : ∀ b, |muCond P b| ≤ |rhoZ P|) (D : (Fin m → Bool) →+ W) :
    log2 (Nat.card D.range) - (ent (wordLaw P m) (fun t => (t.1 + t.2, D t.1)) -
        ent (wordLaw P m) (fun t => t.1 + t.2)) ≤
      tauP P * (log2 (Nat.card D.range) - ent (wordLaw P m) (fun t => D (t.1 + t.2))) := by
  set p := wordLaw P m
  set q := zLaw p with hq
  have h1 : ent p (fun t => (t.1 + t.2, D t.1)) =
      shannonEntropy q + ∑ z, q.pmf z * shannonEntropy ((backK P hz z).map D) := by
    rw [← shannonEntropy_kprod q fun z => (backK P hz z).map D]
    have : (fun t : (Fin m → Bool) × (Fin m → Bool) => (t.1 + t.2, D t.1)) =
        (fun s : (Fin m → Bool) × (Fin m → Bool) => (s.1, D s.2)) ∘ fun t => (t.1 + t.2, t.1) := rfl
    rw [this, ← ent_map, zx_law P hz]
    unfold ent
    congr 1
    refine map_eq_of_expect fun φ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [kprod, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, map_expect _ _ (fun w => φ (z, w))]
  have h2 : ent p (fun t => t.1 + t.2) = shannonEntropy q := rfl
  have h3 : ent p (fun t => D (t.1 + t.2)) = shannonEntropy (q.map D) := by
    rw [hq]; unfold zLaw; rw [map_comp_eq]; rfl
  rw [h1, h2, h3]
  -- contraction applied to the coset average of the law of `Z^m`
  have hcon := defect_contract (zLaw P).pmf (fun b => muCond P b / rhoZ P) (zLaw P).nonneg
    (zLaw P).sum_one (fun b => by
      rw [abs_div, div_le_one (abs_pos.2 hρ)]; exact hc b)
    (liftDist D q).pmf (liftDist D q).nonneg (liftDist D q).sum_one
  rw [tau_eq P hρ hz, defect_eq, entropy_liftDist] at hcon
  have hz1 : ∀ z : Fin m → Bool, defect (noise (fun i => muCond P (z i) / rhoZ P)
      (liftDist D q).pmf) = log 2 * (m - (shannonEntropy ((backK P hz z).map D)
        + log2 (Nat.card D.ker))) := fun z => by
    have e : (liftDist D q).pmf = cosetMean D.ker q.pmf := rfl
    rw [e, ← cosetMean_noise, ← backK_eq_noise P hρ hz z]
    have e2 : cosetMean D.ker (backK P hz z).pmf = (liftDist D (backK P hz z)).pmf := rfl
    rw [e2, defect_eq, entropy_liftDist]
  simp_rw [hz1, ← wordLaw_zLaw] at hcon
  have h4 : ∑ z, q.pmf z * (log 2 * (m - (shannonEntropy ((backK P hz z).map D)
      + log2 (Nat.card D.ker)))) = log 2 * ((m - log2 (Nat.card D.ker)) -
        ∑ z, q.pmf z * shannonEntropy ((backK P hz z).map D)) := by
    have : ∀ z, q.pmf z * (log 2 * (m - (shannonEntropy ((backK P hz z).map D)
        + log2 (Nat.card D.ker)))) = q.pmf z * (log 2 * (m - log2 (Nat.card D.ker))) -
        log 2 * (q.pmf z * shannonEntropy ((backK P hz z).map D)) := fun z => by ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, q.sum_one, ← Finset.mul_sum]; ring
  rw [h4] at hcon
  rw [log_card_range]
  have := log_two_pos
  by_contra hcontra
  push Not at hcontra
  have := mul_lt_mul_of_pos_left hcontra log_two_pos
  nlinarith

/-! ### Deterministic descriptions -/

/-- Point mass. -/
noncomputable def pointLaw {α : Type*} [Fintype α] (a : α) : ProbDist α := by
  classical exact
  { pmf := fun b => if b = a then 1 else 0
    nonneg := fun b => by split_ifs <;> norm_num
    sum_one := by simp }

lemma coreJoint_point {G U V : Type*} [Fintype G] [Fintype U] [Fintype V] (p : ProbDist (G × G))
    (f : G → U) (g : G → V) :
    coreJoint p (fun x => pointLaw (f x)) (fun y => pointLaw (g y)) =
      p.map (fun t => (t, (f t.1, g t.2))) := by
  classical
  refine (map_eq_of_expect fun φ => ?_).symm
  rw [Fintype.sum_prod_type (f := fun a : (G × G) × (U × V) => _)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [coreJoint, kprod, ProbDist.prod, pointLaw]
  rw [Finset.sum_eq_single (f t.1), Finset.sum_eq_single (g t.2)]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- For deterministic descriptions the objective is `2 H(Z,U,V) - H(U,V)`. -/
lemma ahObj_point {G U V : Type*} [Fintype G] [Fintype U] [Fintype V] (op : G → G → G)
    (p : ProbDist (G × G)) (f : G → U) (g : G → V) :
    ahObj op p (fun x => pointLaw (f x)) (fun y => pointLaw (g y)) =
      2 * ent p (fun t => (op t.1 t.2, (f t.1, g t.2))) - ent p (fun t => (f t.1, g t.2)) := by
  unfold ahObj condEntropy
  rw [coreJoint_point, mutualInfo_map, map_comp_eq, snd_eq_map, map_comp_eq]
  have e : ent p (fun t => (t, (f t.1, g t.2))) = ent p (fun t => t) :=
    ent_eq_of_fun _ _ _ Prod.fst (fun t => (t, (f t.1, g t.2))) (fun _ => rfl) fun _ => rfl
  rw [e]; unfold ent; simp only [Function.comp_def]; ring

variable {K L : Type*} [AddCommGroup K] [Fintype K] [AddCommGroup L] [Fintype L]

/-- **Affine descriptions.** Excess over `2 H(Z)` of `U = A X^m + a`, `V = B Y^m + b`. -/
theorem ah_affine_excess (hρ : rhoZ P ≠ 0) (hz : |rhoZ P| < 1)
    (hc : ∀ b, |muCond P b| ≤ |rhoZ P|) (A : (Fin m → Bool) →+ K) (B : (Fin m → Bool) →+ L)
    (a : K) (b : L) :
    (1 - 2 * tauP P) * (log2 (Nat.card (A.prod B).range) -
        ent (wordLaw P m) (fun t => (A.prod B) (t.1 + t.2))) ≤
      ahObj xorWord (wordLaw P m) (fun x => pointLaw (A x + a)) (fun y => pointLaw (B y + b))
        - m * (2 * entZ P) := by
  set p := wordLaw P m with hp
  set D := A.prod B
  have hred := redundancy_contract P hρ hz hc D
  rw [ahObj_point]
  have hZ : ent p (fun t => t.1 + t.2) = m * entZ P := entropy_zLaw_word P m
  have hxx : ∀ x y : Fin m → Bool, x + (x + y) = y := fun x y => by
    rw [← add_assoc, word_add_self, zero_add]
  have hBy : ∀ x y : Fin m → Bool, B y = B x + B (x + y) := fun x y => by
    rw [← map_add, hxx]
  have hBx : ∀ x y : Fin m → Bool, B x = B y + B (x + y) := fun x y => by
    rw [← map_add]; congr 1; rw [add_comm x y, hxx]
  have e1 : ent p (fun t => (xorWord t.1 t.2, (A t.1 + a, B t.2 + b))) =
      ent p (fun t => (t.1 + t.2, D t.1)) := by
    refine ent_eq_of_fun _ _ _ (fun s => (s.1, (s.2.1 - a, s.2.2 - b + B s.1)))
      (fun s => (s.1, (s.2.1 + a, s.2.2 + B s.1 + b))) (fun t => ?_) (fun t => ?_)
    · have h : xorWord t.1 t.2 = t.1 + t.2 := rfl
      simp only [h, add_sub_cancel_right, ← hBx]; rfl
    · have h : xorWord t.1 t.2 = t.1 + t.2 := rfl
      have hD : D t.1 = (A t.1, B t.1) := rfl
      simp only [h, hD, ← hBy]
  have e2 : ent p (fun t => (A t.1 + a, B t.2 + b)) ≤
      log2 (Nat.card D.range) + ent p (fun t => D (t.1 + t.2)) := by
    have h1 : ent p (fun t => (A t.1 + a, B t.2 + b)) ≤
        ent p (fun t => (D t.1, D (t.1 + t.2))) :=
      ent_le_of_fun _ _ _ (fun s => (s.1.1 + a, s.1.2 + s.2.2 + b)) fun t => by
        have hD : ∀ x, D x = (A x, B x) := fun x => rfl
        simp only [hD, ← hBy]
    have h2 := ent_subadd p (fun t => D t.1) (fun t => D (t.1 + t.2))
    have h3 : ent p (fun t => D t.1) ≤ log2 (Nat.card D.range) := by
      have := entropy_map_le_rank D (p.map Prod.fst)
      rw [map_comp_eq] at this; exact this
    linarith
  rw [e1]
  rw [hZ] at hred
  linarith

/-- Affine descriptions never beat `2 H(Z)` when `2 τ ≤ 1`. -/
theorem ahRate_affine_ge (hm : 1 ≤ m) (hρ : rhoZ P ≠ 0) (hz : |rhoZ P| < 1)
    (hc : ∀ b, |muCond P b| ≤ |rhoZ P|) (hτ : 2 * tauP P ≤ 1)
    (A : (Fin m → Bool) →+ K) (B : (Fin m → Bool) →+ L) (a : K) (b : L) :
    2 * entZ P ≤ ahRate P (fun x => pointLaw (A x + a)) (fun y => pointLaw (B y + b)) := by
  have h := ah_affine_excess P hρ hz hc A B a b
  have h2 : ent (wordLaw P m) (fun t => (A.prod B) (t.1 + t.2)) ≤
      log2 (Nat.card (A.prod B).range) := by
    have := entropy_map_le_rank (A.prod B) (zLaw (wordLaw P m))
    unfold zLaw at this; rw [map_comp_eq] at this; exact this
  have h3 : 0 ≤ (1 - 2 * tauP P) * (log2 (Nat.card (A.prod B).range) -
      ent (wordLaw P m) (fun t => (A.prod B) (t.1 + t.2))) :=
    mul_nonneg (by linarith) (by linarith)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold ahRate
  rw [le_div_iff₀ hm0]; linarith

end InfoTheory.PaperProofs.KornerMartonModuloSum
