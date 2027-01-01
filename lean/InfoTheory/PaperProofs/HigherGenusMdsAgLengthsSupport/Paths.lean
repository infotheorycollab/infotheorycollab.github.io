module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Moore
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
open Finset
open scoped Classical
noncomputable section

variable {P J : Type*} [Fintype P] [Fintype J] {g q : ℕ}

/-- Effective divisors grown by adding a closed point. The starting divisor
represents a nonzero degree-zero class. No rational point is needed. -/
structure Paths (P J : Type*) [Fintype P] [Fintype J] (g q : ℕ) where
  degree : P → ℕ
  pos : ∀ v, 1 ≤ degree v
  places : ∀ d, 1 ≤ d → d ≤ g-1 →
    (univ.filter fun v => degree v = d).card ≤ (2*g+2)*q^d
  live : List P → Prop
  start : ¬ live []
  cls : List P → J

namespace Paths
variable (D : Paths P J g q)

def weight (l : List P) := (l.map D.degree).sum

def ends (l : List P) (t : ℕ) : Finset J :=
  univ.filter fun j => ∃ r : List P, D.weight r = t ∧ D.live (r ++ l) ∧ D.cls (r ++ l) = j

def placesAt (d : ℕ) := univ.filter fun v => D.degree v = d

def activated (l : List P) (d : ℕ) := (D.placesAt d).filter fun v => D.live (v::l)

def factor (l : List P) (q : ℕ) := if D.live l then q else 1

def growth (g : ℕ) := g*(8*g+2)+1

lemma branches (l : List P) (t : ℕ) (ht : 0 < t) :
    (D.ends l t).card ≤ ∑ i ∈ range t, ∑ v ∈ D.placesAt (i+1), (D.ends (v::l) (t-(i+1))).card := by
  refine (card_le_card (t := (range t).biUnion fun i => (D.placesAt (i+1)).biUnion
    fun v => D.ends (v::l) (t-(i+1))) ?_).trans
    (card_biUnion_le.trans (sum_le_sum fun i _ => card_biUnion_le))
  intro j hj
  obtain ⟨r,hr,hl,hj'⟩ := (mem_filter.mp hj).2
  induction r using List.reverseRecOn with
  | nil => simp [weight] at hr; omega
  | append_singleton r v _ =>
    have h : D.weight r + D.degree v = t := by simpa [weight] using hr
    have hv := D.pos v
    refine mem_biUnion.mpr ⟨D.degree v - 1,mem_range.mpr (by omega),mem_biUnion.mpr
      ⟨v,mem_filter.mpr ⟨mem_univ _,by omega⟩,mem_filter.mpr ⟨mem_univ _,r,by omega,?_⟩⟩⟩
    simpa using And.intro hl hj'

lemma step (hq : 1 ≤ q) (l : List P) (d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ g-1)
    (hj : ¬ D.live l → q*(D.activated l d).card ≤ 6*g*q^d) :
    ∑ v ∈ D.placesAt d, D.factor (v::l) q ≤ (8*g+2)*q^d*D.factor l q := by
  have hp : (D.placesAt d).card ≤ (2*g+2)*q^d := D.places d hd hd'
  by_cases h : D.live l
  · have h1 (v : P) : D.factor (v::l) q ≤ q := by unfold factor; split <;> omega
    refine (sum_le_sum (fun v _ => h1 v)).trans ?_
    rw [sum_const, smul_eq_mul, factor, ite_eq_left h]
    exact Nat.mul_le_mul_right _ (hp.trans (Nat.mul_le_mul_right _ (by omega)))
  have h1 (v : P) : D.factor (v::l) q ≤ 1 + (if D.live (v::l) then q else 0) := by
    unfold factor; split <;> omega
  refine (sum_le_sum (fun v _ => h1 v)).trans ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← sum_filter, sum_const, smul_eq_mul,
    mul_comm _ q, factor, ite_eq_right h, mul_one]
  exact (Nat.add_le_add hp (hj h)).trans_eq (by ring)

theorem count (hq : 1 ≤ q)
    (hj : ∀ l d, 1 ≤ d → D.weight l + d ≤ g-1 → ¬ D.live l →
      q*(D.activated l d).card ≤ 6*g*q^d)
    (t : ℕ) (l : List P) (ht : D.weight l + t ≤ g-1) :
    q*(D.ends l t).card ≤ growth g ^ t * q^t * D.factor l q := by
  induction t using Nat.strong_induction_on generalizing l with
  | ind t ih =>
    by_cases ht0 : t = 0
    · subst t
      have h (j : J) (hj : j ∈ D.ends l 0) : D.live l ∧ D.cls l = j := by
        obtain ⟨r,hr,hl,hj'⟩ := (mem_filter.mp hj).2
        cases r with
        | nil => exact ⟨hl,hj'⟩
        | cons v r =>
          simp [weight] at hr
          have := D.pos v
          omega
      by_cases hl : D.live l
      · have hs : D.ends l 0 ⊆ {D.cls l} := fun j hj => mem_singleton.mpr (h j hj).2.symm
        simpa [factor,hl] using Nat.mul_le_mul_left q (card_le_card hs)
      have hs : D.ends l 0 = ∅ := eq_empty_of_forall_notMem fun j hj => hl (h j hj).1
      simp [hs]
    have h1 (i : ℕ) (hi : i ∈ range t) :
        q*(∑ v ∈ D.placesAt (i+1), (D.ends (v::l) (t-(i+1))).card) ≤
        growth g ^ (t-1) * (8*g+2) * q^t * D.factor l q := by
      have hi' := mem_range.mp hi
      have he := D.step hq l (i+1) (by omega) (by omega) (hj l _ (by omega) (by omega))
      rw [mul_sum]
      calc
        _ ≤ ∑ v ∈ D.placesAt (i+1), growth g ^ (t-1) * q^(t-(i+1)) * D.factor (v::l) q := by
          apply sum_le_sum
          intro v hv
          have hd : D.degree v = i+1 := (mem_filter.mp hv).2
          have hh : D.weight (v::l) + (t-(i+1)) ≤ g-1 := by
            rw [show D.weight (v::l) = D.degree v + D.weight l by simp [weight]]
            omega
          refine (ih _ (by omega) _ hh).trans ?_
          gcongr
          · unfold growth; omega
          · omega
        _ ≤ growth g ^ (t-1) * q^(t-(i+1)) * ((8*g+2)*q^(i+1)*D.factor l q) := by
          rw [← mul_sum]; exact Nat.mul_le_mul_left _ he
        _ = _ := by
          conv_rhs => rw [show q^t = q^(t-(i+1))*q^(i+1) by rw [← pow_add, Nat.sub_add_cancel (by omega)]]
          ring
    refine (Nat.mul_le_mul_left q (D.branches l t (by omega))).trans ?_
    rw [mul_sum]
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, card_range, smul_eq_mul]
    have hm : t*(8*g+2) ≤ growth g := (Nat.mul_le_mul_right _ (show t ≤ g by omega)).trans
      (Nat.le_succ _)
    calc
      _ = growth g^(t-1)*(t*(8*g+2))*q^t*D.factor l q := by ring
      _ ≤ growth g^(t-1)*growth g*q^t*D.factor l q := by gcongr
      _ = _ := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]

theorem intersection (hg : 2 ≤ g) (hq : 1 ≤ q)
    (hj : ∀ l d, 1 ≤ d → D.weight l + d ≤ g-1 → ¬ D.live l →
      q*(D.activated l d).card ≤ 6*g*q^d)
    (T : Finset J) (hc : T ⊆ D.ends [] (g-1)) :
    T.card ≤ growth g ^ (g-1) * q^(g-2) := by
  have h := D.count hq hj (g-1) [] (by simp [weight])
  rw [factor, ite_eq_right D.start, mul_one, show q^(g-1) = q^(g-2)*q by rw [← pow_succ, show g-2+1 = g-1 by omega]] at h
  apply (Nat.le_of_mul_le_mul_left _ hq : T.card ≤ _)
  refine (Nat.mul_le_mul_left q (card_le_card hc)).trans (h.trans_eq ?_)
  ring

end Paths
end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths

namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
open Finset Module
open scoped Classical
noncomputable section
variable {F K L : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] {d g : ℕ}

def moore (F : Type*) [Fintype F] (u : Fin d → K) :=
  (Matrix.of fun i j : Fin d => u j ^ (Fintype.card F ^ i.val)).det

lemma independent_of_moore (u : Fin d → L) (h : moore F u ≠ 0) : LinearIndependent F u := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  by_contra hj
  apply h
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun i => algebraMap F L (c i), ?_, ?_⟩
  · intro he
    exact hj ((injective_iff_map_eq_zero _).mp (algebraMap F L).injective _ (congrFun he j))
  have he (r : ℕ) : ∑ i, c i • u i ^ (Fintype.card F ^ r) = 0 := by
    induction r with
    | zero => simpa using hc
    | succ r ih =>
      have hz := congrArg (FiniteField.frobeniusAlgHom F L) ih
      rw [map_sum, map_zero] at hz
      simp only [map_smul] at hz
      simp only [pow_succ, pow_mul]
      exact hz
  funext i
  simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, Algebra.smul_def,
    mul_comm] using he i.val

/-- L(nH) for an effective divisor H. -/
structure Poles (F K : Type*) [Field F] [Field K] [Algebra F K] where
  space : ℕ → Submodule F K
  one : (1:K) ∈ space 0
  mul : ∀ {a b x y}, x ∈ space a → y ∈ space b → x*y ∈ space (a+b)

lemma Poles.determinant (B : Poles F K) (u : Fin d → B.space 1) :
    moore F (fun i => (u i : K)) ∈ B.space (∑ i : Fin d, Fintype.card F ^ i.val) := by
  have hp (i : Fin d) (n : ℕ) : (u i:K)^n ∈ B.space n := by
    induction n with
    | zero => rw [pow_zero]; exact B.one
    | succ n ih => rw [pow_succ]; exact B.mul ih (u i).property
  rw [moore, ← Matrix.det_transpose, Matrix.det_apply]
  apply Submodule.sum_mem
  intro σ _
  rw [Units.smul_def]
  apply zsmul_mem
  suffices ∀ s : Finset (Fin d), (∏ i ∈ s, (u (σ i):K)^(Fintype.card F ^ i.val)) ∈
      B.space (∑ i ∈ s, Fintype.card F ^ i.val) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using B.one
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact B.mul (hp _ _) ih

variable {P J : Type*} [Fintype P] [Fintype J]

/-- Classical inputs at a prefix D. Outside supp H, localization commutes with
polynomial expressions in regular functions. The zero estimate is simply
d times the number of distinct degree-d zeros ≤ deg(nH). -/
structure RRStep (F K L : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]
    [Field L] [Algebra F L] (D : Paths P J g (Fintype.card F)) (l : List P) (d : ℕ) where
  B : Poles F K
  finite : FiniteDimensional F (B.space 1)
  rr : finrank F (B.space 1) + D.weight l = g-1
  supp : Finset P
  small : supp.card ≤ 2*g
  ev : P → B.space 1 →ₗ[F] L
  kernel : ∀ v ∈ D.activated l d, v ∉ supp →
    g ≤ finrank F (LinearMap.ker (ev v)) + D.weight l + d
  value : K → P → L
  specialize : ∀ v ∈ D.placesAt d, v ∉ supp → ∀ u : Fin d → B.space 1,
    value (moore F fun i => (u i : K)) v = moore F fun i => ev v (u i)
  zeros : ∀ n f, f ∈ B.space n → f ≠ 0 →
    d*((D.placesAt d).filter fun v => v ∉ supp ∧ value f v = 0).card ≤ n*(2*g)

namespace RRStep
variable {D : Paths P J g (Fintype.card F)} {l : List P}

lemma jump (R : RRStep F K L D l d) (hd : 1 ≤ d) (ht : D.weight l + d ≤ g-1) :
    Fintype.card F*(D.activated l d).card ≤ 6*g*Fintype.card F^d := by
  let q := Fintype.card F
  have hq : 1 ≤ q := Fintype.card_pos
  let : FiniteDimensional F (R.B.space 1) := R.finite
  have hr := R.rr
  obtain ⟨u,hu⟩ := exists_linearIndependent_of_le_finrank
    (show d ≤ finrank F (R.B.space 1) by omega)
  let f := moore F (fun i => (u i:K))
  have hf : f ≠ 0 := moore_det_ne_zero _ (hu.map' (R.B.space 1).subtype (Submodule.ker_subtype _))
  let Z := (D.placesAt d).filter fun v => v ∉ R.supp ∧ R.value f v = 0
  have hs : D.activated l d ⊆ R.supp ∪ Z := by
    intro v hv
    by_cases hv' : v ∈ R.supp
    · exact mem_union_left _ hv'
    have he : v ∈ D.placesAt d := (mem_filter.mp hv).1
    refine mem_union_right _ (mem_filter.mpr ⟨he,hv',?_⟩)
    unfold f
    rw [R.specialize v he hv' u]
    by_contra he'
    have hind := independent_of_moore _ he'
    have hi : LinearIndependent F (fun i => (R.ev v).rangeRestrict (u i)) :=
      LinearIndependent.of_comp (LinearMap.range (R.ev v)).subtype hind
    have hi' := hi.fintype_card_le_finrank
    rw [Fintype.card_fin] at hi'
    have := R.kernel v hv hv'
    have := (R.ev v).finrank_range_add_finrank_ker
    omega
  have hz : Z.card ≤ q^(d-1)*(2*g) := by
    apply Nat.le_of_mul_le_mul_left _ hd
    refine (R.zeros _ f (R.B.determinant u) hf).trans ?_
    have hs' : (∑ i : Fin d, q^i.val) ≤ d*q^(d-1) := by
      simpa using sum_le_sum (s := (univ : Finset (Fin d))) (fun i _ =>
        Nat.pow_le_pow_right hq (show i.val ≤ d-1 by omega))
    rw [← mul_assoc d]
    exact Nat.mul_le_mul_right _ hs'
  refine (Nat.mul_le_mul_left q ((card_le_card hs).trans (card_union_le _ _))).trans ?_
  have hp := Nat.pow_le_pow_right hq hd
  rw [pow_one] at hp
  calc
    _ ≤ q*(2*g + q^(d-1)*(2*g)) := Nat.mul_le_mul_left _ (Nat.add_le_add R.small hz)
    _ = q*(2*g)+q^d*(2*g) := by
      rw [mul_add, ← mul_assoc q (q^(d-1)), ← pow_succ', Nat.sub_add_cancel hd]
    _ ≤ q^d*(2*g)+q^d*(2*g) := Nat.add_le_add_right (Nat.mul_le_mul_right _ hp) _
    _ ≤ _ := by change _ ≤ 6*g*q^d; nlinarith [Nat.zero_le (g*q^d)]

end RRStep

/-- Proposition 2 for the rational effective classes. Each point of T has
a closed-point decomposition of total degree g-1 that becomes effective
after translation. The data in RRStep apply at any non-effective prefix. -/
theorem theta_intersection (K L : Type*) [Field K] [Algebra F K] [Field L] [Algebra F L]
    (hg : 2 ≤ g) (D : Paths P J g (Fintype.card F))
    (step : ∀ l d, 1 ≤ d → D.weight l + d ≤ g-1 → ¬ D.live l →
      Nonempty (RRStep F K L D l d))
    (T : Finset J) (hc : T ⊆ D.ends [] (g-1)) :
    T.card ≤ Paths.growth g ^ (g-1) * Fintype.card F^(g-2) := by
  apply D.intersection hg Fintype.card_pos _ T hc
  intro l d hd ht hn
  obtain ⟨R⟩ := step l d hd ht hn
  exact R.jump hd ht

omit [Fintype J] in
/-- The genus two exceptional constant. The geometric input says that
two distinct degree-two divisors of the same class must be canonical. -/
theorem genus_two_intersection [AddCommGroup J] (theta : Finset J) (canonical : J)
    (rr : ∀ a ∈ theta, ∀ b ∈ theta, ∀ c ∈ theta, ∀ d ∈ theta,
      a+b = c+d → a ≠ c → a ≠ d → a+b = canonical) (δ : J) (hd : δ ≠ 0) :
    (theta.filter fun a => a+δ ∈ theta).card ≤ 2 := by
  let T := theta.filter fun a => a+δ ∈ theta
  rcases T.eq_empty_or_nonempty with he|⟨b,hb⟩
  · change T.card ≤ 2; simp [he]
  have hs : T ⊆ {b,canonical-(b+δ)} := by
    intro a ha
    obtain ⟨ha,hδ⟩ := mem_filter.mp ha
    obtain ⟨hb,hδ'⟩ := mem_filter.mp hb
    rw [mem_insert,mem_singleton,eq_sub_iff_add_eq]
    by_cases h : a = b
    · exact Or.inl h
    exact Or.inr (rr _ ha _ hδ' _ hb _ hδ (by ac_rfl) h
      (fun e => hd (add_left_cancel (e.symm.trans (add_zero a).symm))))
  exact (card_le_card hs).trans (by simpa using card_insert_le b {canonical-(b+δ)})

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths
