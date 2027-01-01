module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Density
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Paths
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Sampling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Sampling
open Real
noncomputable section
variable {h z q m C : ℕ}

def power (h : ℕ) := 3*h*h

def threshold (h C : ℕ) := (16 + 2*h + 24*C*mult h + 2^power h) ^ power h

lemma root_range (hh : 3 ≤ h) (hq : threshold h C ≤ q) :
    ∃ z, 16 + 2*h + 24*C*mult h + 2^power h ≤ z ∧ z^power h ≤ q ∧ q ≤ z^(power h+1) := by
  have he : power h ≠ 0 := by unfold power; positivity
  have hp : ∃ z : ℕ, q < (z+1)^power h :=
    ⟨q, (Nat.lt_succ_self q).trans_le (le_self_pow (Nat.succ_pos _) he)⟩
  let z := Nat.find hp
  have hl : q < (z+1)^power h := Nat.find_spec hp
  have hz : 16 + 2*h + 24*C*mult h + 2^power h ≤ z := by
    by_contra! hb
    exact (not_lt.mpr hq) (hl.trans_le (Nat.pow_le_pow_left hb _))
  have hn₀ := Nat.zero_le (2^power h)
  refine ⟨z,hz,?_,?_⟩
  · have hn := Nat.find_min hp (show z-1 < z by omega)
    rw [Nat.sub_add_cancel (by omega)] at hn
    exact le_of_not_gt hn
  calc
    _ ≤ (z+1)^power h := hl.le
    _ ≤ (z*2)^power h := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by rw [mul_pow,pow_succ]; exact Nat.mul_le_mul_left _ (by omega)

lemma choose_scale (hh : 3 ≤ h) (hc : 1 ≤ C) (hq : threshold h C ≤ q) :
    ∃ z m : ℕ, 2 ≤ z ∧ Scale h m q C ∧ q*z ≤ m^h ∧ q ≤ z^(power h+1) := by
  obtain ⟨z,hz,hl,hu⟩ := root_range hh hq
  have hn₀ := Nat.zero_le (2^power h)
  let m := z^(3*h+1)
  have hz' : 1 ≤ z := by omega
  have hm : z ≤ m := le_self_pow hz' (by omega)
  refine ⟨z,m,by omega,⟨by omega,by omega,?_,?_,hc⟩,?_,hu⟩
  · calc
      _ ≤ z*m := Nat.mul_le_mul_right _ (by omega)
      _ = z^(3*h+1+1) := (pow_succ' _ _).symm
      _ ≤ z^power h := Nat.pow_le_pow_right hz' (by unfold power; nlinarith)
      _ ≤ q := hl
  · calc
      _ ≤ z*m^(2*h) := Nat.mul_le_mul_right _ (by omega)
      _ = z^((3*h+1)*(2*h)+1) := by unfold m; rw [← pow_mul,pow_succ']
      _ ≤ z^(3*h+1+power h*2) := Nat.pow_le_pow_right hz' (by unfold power; nlinarith)
      _ = m*(z^power h)^2 := by unfold m; rw [pow_add,pow_mul]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)
  · calc
      _ ≤ z^(power h+1)*z := Nat.mul_le_mul_right _ hu
      _ = z^(power h+1+1) := (pow_succ _ _).symm
      _ ≤ z^((3*h+1)*h) := Nat.pow_le_pow_right hz' (by unfold power; nlinarith)
      _ = m^h := pow_mul _ _ _

lemma log_ratio {a b : ℝ} (ha : 0 < a) (hl : 1 ≤ log a) (hab : a ≤ b) :
    a*log b ≤ b*log a := by
  have h := log_le_sub_one_of_pos (div_pos (ha.trans_le hab) ha)
  rw [log_div (ha.trans_le hab).ne' ha.ne'] at h
  have he := (le_div_iff₀ ha).mp (show log b-log a+1 ≤ b/a by linarith)
  nlinarith

lemma log_lower (_hz : 2 ≤ z) (hq : 0 < q) (hu : q ≤ z^(power h+1)) :
    log (q:ℝ) ≤ ((power h:ℝ)+1)*log z := by
  have hp := log_le_log (show 0 < (q:ℝ) by positivity)
    (show (q:ℝ) ≤ (z:ℝ)^(power h+1) by exact_mod_cast hu)
  simpa [Real.log_pow] using hp

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Sampling

namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Sampling
open Finset Real
open scoped Classical
noncomputable section

variable {V X J : Type*} [Fintype V] [Fintype X] [Fintype J] [AddCommGroup J]
  {h m q z C r : ℕ} {c : ℝ}

/-- Duke, Lefmann and Rödl (1995), average-degree form with both sides
raised to the h-th power. Here d=t^h, so the constant absorbs 1/h.
Take r/2 above the degree threshold and e. -/
def DLR (h r : ℕ) (c : ℝ) : Prop :=
  ∀ (m : ℕ) (A : Finset (Fin m)) (E : Finset (Finset (Fin m))),
    Linear A E h → 0 < A.card → ∀ d : ℝ, (r:ℝ) ≤ 2*d →
    ((h:ℝ)+1)*E.card = d*A.card →
    ∃ B, Free A E B ∧ c*(A.card:ℝ)^h*log d ≤ (B.card:ℝ)^h*d

def coef (h C : ℕ) : ℝ := 4*C*((h:ℝ)+1)

def costBound (h C r : ℕ) (c : ℝ) :=
  max (((power h:ℝ)+1)*(4*r)^h) (((power h:ℝ)+1)*coef h C*2^h/c)

lemma coef_one (hc : 1 ≤ C) : 1 ≤ coef h C := by
  have hc' : 1 ≤ (C:ℝ) := by exact_mod_cast hc
  unfold coef
  nlinarith [Nat.cast_nonneg (α := ℝ) h]

lemma cost_pos (h C : ℕ) (hr : 1 ≤ r) (c : ℝ) :
    0 < costBound h C r c := by
  unfold costBound
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

lemma small_case {n : ℕ} (hq : 0 < q) (hz : 2 ≤ z) (hu : q ≤ z^(power h+1))
    (hl : q*z ≤ m^h) (hn : m ≤ 4*r*n) :
    (q:ℝ)*log q ≤ costBound h C r c * (n:ℝ)^h := by
  have he : log (q:ℝ) ≤ ((power h:ℝ)+1)*z := (log_lower hz hq hu).trans
    (mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos (by positivity : 0 < (z:ℝ))).trans
      (by linarith)) (by positivity))
  have hm : (q:ℝ)*z ≤ (4*(r:ℝ)*n)^h := by exact_mod_cast hl.trans (Nat.pow_le_pow_left hn h)
  rw [mul_pow] at hm
  calc
    _ ≤ (q:ℝ)*(((power h:ℝ)+1)*z) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = ((power h:ℝ)+1)*(q*z:ℝ) := by ring
    _ ≤ ((power h:ℝ)+1)*((4*r)^h*(n:ℝ)^h) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

lemma high_case {a n : ℕ} {d : ℝ} (hp : 0 < c) (hc : 1 ≤ C)
    (hm : 0 < m) (hq : 0 < q) (hz : 2 ≤ z) (hu : q ≤ z^(power h+1))
    (hl : q*z ≤ m^h) (ha : m ≤ 2*a) (hd : 0 < d) (hd' : 1 ≤ log d)
    (hD : d*q ≤ coef h C*(m:ℝ)^h)
    (hn : c*(a:ℝ)^h*log d ≤ (n:ℝ)^h*d) :
    (q:ℝ)*log q ≤ costBound h C r c * (n:ℝ)^h := by
  let U := coef h C*(m:ℝ)^h/q
  have hq' : 0 < (q:ℝ) := by positivity
  have hdU : d ≤ U := (le_div_iff₀ hq').mpr hD
  have hzU : (z:ℝ) ≤ U := by
    unfold U
    apply (le_div_iff₀ hq').mpr
    rw [mul_comm]
    exact (show (q:ℝ)*z ≤ (m:ℝ)^h by exact_mod_cast hl).trans
      (le_mul_of_one_le_left (by positivity) (coef_one hc))
  have hlog := (log_lower hz hq hu).trans
    (mul_le_mul_of_nonneg_left (log_le_log (by positivity) hzU) (by positivity))
  have h1 : c*(m:ℝ)^h*log d ≤ 2^h*(n:ℝ)^h*d := by
    have hm' : (m:ℝ)^h ≤ (2*a:ℝ)^h := by exact_mod_cast Nat.pow_le_pow_left ha h
    rw [mul_pow] at hm'
    nlinarith [mul_le_mul_of_nonneg_left hm' (show 0 ≤ c*log d by
      exact mul_nonneg hp.le (by linarith)),mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (2:ℝ)^h)]
  have h2 : c*(m:ℝ)^h*(d*log U) ≤ U*(2^h*(n:ℝ)^h*d) := by
    refine (mul_le_mul_of_nonneg_left (log_ratio hd hd' hdU) (by positivity : 0 ≤ c*(m:ℝ)^h)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h1 (hd.trans_le hdU).le]
  have h3 : c*(q:ℝ)*log U ≤ coef h C*2^h*(n:ℝ)^h := by
    unfold U at h2 ⊢
    field_simp at h2
    rwa [mul_comm (coef h C)]
  calc
    _ ≤ (q:ℝ)*(((power h:ℝ)+1)*log U) := mul_le_mul_of_nonneg_left hlog hq'.le
    _ ≤ ((power h:ℝ)+1)*coef h C*2^h/c * (n:ℝ)^h := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hp]
      nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (power h:ℝ)+1)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem independent (hh : 3 ≤ h) (hp : 0 < c) (hr : 2*exp 1 ≤ (r:ℝ))
    (drl : DLR h r c) (sc : Scale h m q C) (hz : 2 ≤ z)
    (hl : q*z ≤ m^h) (hu : q ≤ z^(power h+1))
    {A : Finset (Fin m)} {E : Finset (Finset (Fin m))}
    (D : Linear A E h) (ha : m ≤ 2*A.card)
    (he : q*E.card ≤ 2*C*m^(h+1)) :
    ∃ B, Free A E B ∧ (q:ℝ)*log q ≤ costBound h C r c * (B.card:ℝ)^h := by
  have hm : 0 < m := sc.positive
  let : NeZero m := ⟨hm.ne'⟩
  have hq : 0 < q := by have := sc.enough; omega
  have ha' : 0 < A.card := by omega
  have hr' : 1 ≤ r := by
    have h0 := Real.exp_pos 1
    exact Nat.succ_le_of_lt (by exact_mod_cast (show 0 < (r:ℝ) by linarith))
  by_cases hsmall : 2*E.card ≤ r*A.card
  · obtain ⟨B,hB,hb⟩ := colors D (by omega) hr' hsmall
    exact ⟨B,hB,small_case hq hz hu hl (by nlinarith)⟩
  let d : ℝ := ((h:ℝ)+1)*E.card/A.card
  have ha0 : 0 < (A.card:ℝ) := by positivity
  have hd : ((h:ℝ)+1)*E.card = d*A.card := (div_mul_cancel₀ _ ha0.ne').symm
  have hr2 : (r:ℝ) ≤ 2*d := by
    have h1 : (r:ℝ)*A.card < 2*E.card := by exact_mod_cast not_le.mp hsmall
    apply le_of_mul_le_mul_right _ ha0
    nlinarith [Nat.cast_nonneg (α := ℝ) h,Nat.cast_nonneg (α := ℝ) E.card]
  have hd0 : 0 < d := by linarith [Real.exp_pos 1]
  have hlog : 1 ≤ log d := (Real.le_log_iff_exp_le hd0).mpr (by linarith)
  obtain ⟨B,hB,hb⟩ := drl m A E D ha' d hr2 hd
  refine ⟨B,hB,high_case hp sc.coeff hm hq hz hu hl ha hd0 hlog ?_ hb⟩
  have he' : (q:ℝ)*E.card ≤ 2*C*(m:ℝ)^(h+1) := by exact_mod_cast he
  have hma : (m:ℝ) ≤ 2*A.card := by exact_mod_cast ha
  unfold coef
  rw [pow_succ] at he'
  apply le_of_mul_le_mul_right _ ha0
  linarith [congrArg (· * (q:ℝ)) hd, mul_le_mul_of_nonneg_left he'
    (show 0 ≤ (h:ℝ)+1 by positivity),mul_le_mul_of_nonneg_left hma
    (by positivity : 0 ≤ (C:ℝ)*((h:ℝ)+1)*(m:ℝ)^h)]

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Sampling

namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Sampling
open Finset Real
open scoped Classical
noncomputable section
variable {X J F : Type*} [Fintype X] [Fintype J] [AddCommGroup J] [Field F]
  {h g q r C : ℕ} {c : ℝ} {theta : Finset J}

def sparsity (g : ℕ) := 2+2*Paths.growth g^(g-1)

/-- The single-edge and transverse-pair density bounds follow from the
zeta estimate and Proposition 2 with a common uniform constant. -/
lemma sparse_of_zeta {t : ℝ} (Z : ZetaData g t) (hg : 2 ≤ g)
    (ht : 4*(g:ℝ) ≤ t) (ht' : densityCost g ≤ t) (hq : t^2 = q)
    (hJ : Z.classes = Fintype.card J) (hT : theta.card ≤ (univ.image Z.effective).card)
    (hi : ∀ δ : J, δ ≠ 0 → (theta.filter fun a => a+δ ∈ theta).card ≤
      Paths.growth g^(g-1)*q^(g-2)) :
    Sparse theta q (sparsity g) := by
  have hg' : 2 ≤ (g:ℝ) := by exact_mod_cast hg
  have hp : 0 < t := by linarith
  have hh : q^g ≤ 2*Fintype.card J := by
    have he : t^(2*g-1)*t = t^(2*g) := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    have hj := jacobian_low Z hg ht
    have h : t^(2*g) ≤ 2*(Z.classes:ℝ) := by
      linarith [mul_le_mul_of_nonneg_right ht (pow_nonneg hp.le (2*g-1))]
    rw [pow_mul,hq,hJ] at h
    exact_mod_cast h
  constructor
  · obtain ⟨he,_,hd⟩ := theta_density Z hg ht
    have hm : (Z.divisors:ℝ)*t^2 ≤ Z.classes*2 :=
      hd.trans (mul_le_mul_of_nonneg_left (by linarith [(div_le_one hp).mpr ht']) (by positivity))
    rw [hq,hJ] at hm
    have hx : Z.divisors*q ≤ Fintype.card J * 2 := by exact_mod_cast hm
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (hT.trans he)).trans (hx.trans
      (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by unfold sparsity; omega)))
  intro δ hδ
  refine (Nat.mul_le_mul_left _ (hi δ hδ)).trans ?_
  calc
    _ = Paths.growth g^(g-1)*q^g := by
      rw [mul_left_comm,← pow_add,show 2+(g-2) = g by omega]
    _ ≤ Paths.growth g^(g-1)*(2*Fintype.card J) := Nat.mul_le_mul_left _ hh
    _ ≤ _ := by unfold sparsity; nlinarith

lemma points {t : ℝ} (ht : 4*(g:ℝ) ≤ t) (hq : t^2 = q) (hx : t^2+1-2*g*t ≤ Fintype.card X) :
    q ≤ 2*Fintype.card X := by
  have hp : 0 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) g]
  have h : (q:ℝ) ≤ 2*Fintype.card X := by linarith [mul_le_mul_of_nonneg_right ht hp]
  exact_mod_cast h

/-- A direct resampling proof. After fixing all other labels, equality
of the two Abel sums fixes one remaining label. The equal-sum case
therefore costs only 1/|X| times the one-edge density. -/
theorem free_sequence [Nonempty X] (x : X ↪ J) (s : Sparse theta q C)
    (hh : 3 ≤ h) (hc : 1 ≤ C) (hp : 0 < c) (hr : 2*exp 1 ≤ (r:ℝ))
    (drl : DLR h r c) (hq : threshold h C ≤ q) (hx : q ≤ 2*Fintype.card X) :
    ∃ (n : ℕ) (y : Fin n ↪ X) (b : J),
      (q:ℝ)*log q ≤ costBound h C r c * (n:ℝ)^h ∧
      ∀ S : Finset (Fin n), S.card = h+1 → b - ∑ i ∈ S, x (y i) ∉ theta := by
  obtain ⟨z,m,hz,sc,hl,hu⟩ := choose_scale hh hc hq
  have hm := sc.positive
  let : NeZero m := ⟨by omega⟩
  obtain ⟨w,hd,he⟩ := select (V := Fin m) s x hx (by simpa using sc)
  obtain ⟨A,E,ha,hs,D,hi,hE⟩ := delete w hd
  rw [Fintype.card_fin] at ha he
  obtain ⟨B,hB,hb⟩ := independent hh hp hr drl sc hz hl hu D ha
    ((Nat.mul_le_mul_left q (card_le_card hs)).trans he)
  let e : Fin B.card ≃ ↥B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let u : Fin B.card ↪ Fin m := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ B))
  have hmem (i : Fin B.card) : u i ∈ B := (e i).property
  let y : Fin B.card ↪ X := ⟨fun i => w.1 (u i), fun i j h =>
    u.injective (hi (hB.1 (hmem i)) (hB.1 (hmem j)) h)⟩
  refine ⟨B.card,y,w.2,hb,?_⟩
  intro S hS hbad
  have hsub : S.map u ⊆ B := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_map.mp ht
    exact hmem _
  apply hB.2 (S.map u) _ hsub
  apply hE _ (hsub.trans hB.1) (by rw [card_map,hS])
  unfold bad total
  rw [sum_map]
  exact hbad

/-- Theorem 5 in powered form. The constants depend only on the genus
through C and on the dimension k=h+1. The given evaluation spaces are
the usual disjoint representatives of degree h+g. -/
theorem universal (x : X ↪ J) (s : Sparse theta q C)
    (hg : 2 ≤ g) (hk : g+2 ≤ h+1) (hc : 1 ≤ C) (hp : 0 < c) (hr : 2*exp 1 ≤ (r:ℝ))
    (drl : DLR h r c) (hq : threshold h C ≤ q) (hx : q ≤ 2*Fintype.card X)
    (hq' : exp 1 ≤ (q:ℝ)) (hl : costBound h C r c * ((h+g+3:ℕ):ℝ)^h ≤ q)
    (A : ∀ (n : ℕ) (y : Fin n ↪ X), h+g+3 ≤ n →
      Evaluations F (h+1) (fun i => x (y i)) Set.univ (theta : Set J)) :
    ∃ (n : ℕ) (y : Fin n ↪ X) (hn : h+g+3 ≤ n) (b : J),
      (q:ℝ)*log q ≤ costBound h C r c * (n:ℝ)^h ∧ MeetsSingleton ((A n y hn).space b) (h+1) := by
  have hr' : 1 ≤ r := Nat.succ_le_of_lt (by
    exact_mod_cast (show 0 < (r:ℝ) by linarith [exp_pos 1]))
  have hq0 : 0 < (q:ℝ) := (exp_pos _).trans_le hq'
  have : Nonempty X := Fintype.card_pos_iff.mp (by
    have : 0 < q := by exact_mod_cast hq0
    omega)
  obtain ⟨n,y,b,hn,hfree⟩ := free_sequence x s (by omega) hc hp hr drl hq hx
  have hn' : h+g+3 ≤ n := by
    by_contra! hlt
    have hm := pow_lt_pow_left₀ (show (n:ℝ) < ((h+g+3:ℕ):ℝ) by exact_mod_cast hlt)
      (by positivity) (show h ≠ 0 by omega)
    have h1 := mul_lt_mul_of_pos_left hm (cost_pos h C hr' c)
    have h2 := le_mul_of_one_le_right hq0.le ((Real.le_log_iff_exp_le hq0).mpr hq')
    exact (not_lt.mpr (hl.trans (h2.trans hn))) h1
  exact ⟨n,y,hn',b,hn,meets_of_avoids _ (by omega) (Set.mem_univ _) hfree⟩

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Sampling
