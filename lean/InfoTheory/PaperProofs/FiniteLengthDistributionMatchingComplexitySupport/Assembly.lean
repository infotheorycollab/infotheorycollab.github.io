module

public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.HSPMComplete
public import Mathlib.Data.Fintype.Perm

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.HSPMComplete

open Finset Real Finite.HSPM FP FP.Shell
open InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open scoped Classical

variable {n M k : ℕ}

abbrev Hist (M n : ℕ) := Fin M → Fin (n+1)
def weights (j : Hist M n) (i : Fin M) := (j i).val

/-- Label every occurrence of every letter separately. A word of the
specified type and a permutation of each letter's labels determine a
bijection from the positions to the disjoint union of label sets. -/
theorem fiber_bound (j : Hist M n) (hj : ∑ i, weights j i = n) :
    (fiber typeOf j).card ≤ multinomial (List.ofFn (weights j)) := by
  have dec {α : Type} [Fintype α] (f : α → Prop) (d e : DecidablePred f) :
      (@Finset.filter _ f d univ) = (@Finset.filter _ f e univ) := by
    rw [Subsingleton.elim d e]
  let w := weights j
  let X := {x : Fin n → Fin M // typeOf x = j}
  let A := Σ i, Fin (w i)
  let P := ∀ i, Equiv.Perm (Fin (w i))
  have hc : Fintype.card A = n := by simp [A, w, hj]
  let lab (x : X) (i : Fin M) : {u // x.val u = i} ≃ Fin (w i) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype]
      refine Eq.trans (congrArg Finset.card (dec (fun u => x.val u = i) _
        (fun _ => Classical.propDecidable _))) ?_
      exact congrArg Fin.val (congrFun x.property i))
  let base (x : X) : Fin n ≃ A :=
    (Equiv.sigmaFiberEquiv x.val).symm.trans (Equiv.sigmaCongrRight (lab x))
  let f (z : X × P) : Fin n ≃ A :=
    (base z.1).trans (Equiv.sigmaCongrRight z.2)
  have hi : Function.Injective f := by
    rintro ⟨x,p⟩ ⟨y,q⟩ he
    have hxy : x = y := by
      apply Subtype.ext
      funext u
      exact congrArg (fun e : Fin n ≃ A => (e u).1) he
    subst y
    congr 1
    funext i
    apply Equiv.ext
    intro u
    obtain ⟨a,ha⟩ := (base x).surjective ⟨i,u⟩
    have h := congrArg (fun e : Fin n ≃ A => e a) he
    change Equiv.sigmaCongrRight p (base x a) = Equiv.sigmaCongrRight q (base x a) at h
    rw [ha] at h
    exact eq_of_heq (Sigma.mk.inj h).2
  have h := Fintype.card_le_of_injective f hi
  rw [Fintype.card_prod, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hc])),
    Fintype.card_fin] at h
  have hp : Fintype.card P = ∏ i, (w i).factorial := by
    simp [P, Fintype.card_pi, Fintype.card_perm]
  have hx : Fintype.card X = (fiber typeOf j).card := by
    unfold X fiber
    rw [Fintype.card_subtype]
    exact congrArg Finset.card (dec _ _ _)
  rw [hp,hx] at h
  have he := multinomial_spec (List.ofFn w)
  rw [List.map_ofFn, List.prod_ofFn, List.sum_ofFn, show ∑ i, w i = n from hj] at he
  apply le_of_mul_le_mul_right _ (show 0 < ∏ i, (w i).factorial from
    prod_pos fun _ _ => Nat.factorial_pos _)
  exact h.trans_eq he.symm

def retained (n : ℕ) (α : ℝ) := max ((2:ℝ)^(-0.37:ℝ)) (1-1/(5*(n:ℝ)^α))

theorem retained_pos (n : ℕ) (α : ℝ) : 0 < retained n α :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

def width (n : ℕ) (α : ℝ) := Parameters.bits n (α+1)+4

theorem binary_exists {m w : ℕ} (hn : 4 ≤ n) (hm : 0 < m) (hm' : m ≤ n)
    (hw : w ≤ m) {α : ℝ} (ha : 0 ≤ α) :
    ∃ b : Layer (retained n α) m w, b.count.mant ≤ 2^width n α := by
  let y := (w:ℝ)/m
  have hy : y ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold y; positivity,(div_le_one (by positivity : (0:ℝ)<m)).mpr (by exact_mod_cast hw)⟩
  let a := Parameters.schedule n α y (fun j => Parameters.constant α*√(j*log n))
    hn ha hy (fun _ => by simp)
  have h : a.Active m w := by
    right
    change |(w:ℝ)-m*((w:ℝ)/m)| ≤ Parameters.constant α*√(m*log n)
    rw [mul_div_cancel₀ _ (by positivity),sub_self,abs_zero]
    unfold Parameters.constant; positivity
  exact ⟨balanced a false hm hm' hw h, (a.inductive_retention hm hm' hw h).1.2.1.le⟩

theorem multi_exists (hn : 4 ≤ n) (t : List ℕ) (ht : t ≠ []) (hl : t.sum ≤ n)
    (hw : ∀ w ∈ t, 0 < w) {α : ℝ} (ha : 0 ≤ α) :
    ∃ s : Layers (retained n α) t,
      s.count.mant ≤ 2^(width n α * (t.length - 1)) := by
  induction t with
  | nil => contradiction
  | cons w t ih =>
    by_cases he : t = []
    · subst t
      exact ⟨.last w, by simp [Layers.count]⟩
    rw [List.sum_cons] at hl
    have h₀ := hw w (by simp)
    obtain ⟨L,hL⟩ := binary_exists hn (by omega) hl (Nat.le_add_right w t.sum) ha
    obtain ⟨S,hS⟩ := ih he (by omega) (fun i hi => hw i (by simp [hi]))
    refine ⟨.more L S, ?_⟩
    have hlen := List.length_pos_iff.mpr he
    have h : width n α * ((w::t).length-1) = width n α + width n α * (t.length-1) := by
      rw [List.length_cons, Nat.add_sub_cancel]
      conv => lhs; rhs; rw [show t.length = 1+(t.length-1) by omega]
      rw [Nat.mul_add, Nat.mul_one]
    rw [h,pow_add]
    exact Nat.mul_le_mul hL hS

def denom (M n : ℕ) (α : ℝ) := (retained n α ^ (M-1))⁻¹
def budget (M n : ℕ) (α : ℝ) := width n α * (M-1)

theorem denom_ge (M n : ℕ) (α : ℝ) : 1 ≤ denom M n α := by
  have h := retained_pos n α
  apply one_le_inv₀ (by positivity) |>.mpr
  apply pow_le_one₀ h.le
  exact max_le (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))
    (sub_le_self 1 (by positivity))

def bitEquiv (b : ℕ) : Bits b ≃ Fin (2^b) :=
  Fintype.equivFinOfCardEq (by simp [Bits])

/-- Transport the *actual* layer pack across the alphabet and length
identifications, retaining its mantissa, high precision and histogram. -/
theorem transport {t : List ℕ} {R : ℝ} (s : Layers R t) (hR : 0 < R)
    (hn : t.sum = n) (hm : t.length = M) (hk : k ≤ s.count.exp) (d : ℕ) :
    ∃ p : Pack (Fin n → Fin M) k, p.m = s.count.mant ∧ p.d = d ∧
      p.size = s.count.value ∧
      ∀ z i, (typeOf (p.word z) i).val = hist t i := by
  subst M n
  obtain ⟨he,hc,_⟩ := s.pack_spec false hR hk bitEquiv d
  exact ⟨s.pack false hR hk bitEquiv d, rfl, rfl, he, hc⟩

def Valid (j : Hist M n) : Prop :=
  (∑ i, weights j i = n) ∧ ∀ i, 0 < weights j i

def Row (α : ℝ) (j : Hist M n) (b e : ℕ) : Prop :=
  0 < b ∧ b ≤ 2^budget M n α ∧
  ((fiber typeOf j).card : ℝ) ≤ denom M n α * b * 2^e ∧
  (multinomial (List.ofFn (weights j)) : ℝ) ≤ denom M n α * b * 2^e ∧
  ∀ k : ℕ, k ≤ e → ∀ d, ∃ p : Pack (Fin n → Fin M) k,
    p.m = b ∧ p.d = d ∧ p.size = b * 2^e ∧ ∀ z, typeOf (p.word z) = j

theorem make_row (hn : 4 ≤ n) (hM : 0 < M) {α : ℝ} (ha : 0 ≤ α)
    {j : Hist M n} (hj : Valid j) : ∃ b e, Row α j b e := by
  let t := List.ofFn (weights j)
  have ht : t.length = M := List.length_ofFn
  have hs : t.sum = n := by rw [List.sum_ofFn,hj.1]
  obtain ⟨s,hb⟩ := multi_exists hn t (List.length_pos_iff.mp (by omega)) hs.le (by
    intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact hj.2 i) ha
  rw [ht] at hb
  have hR := retained_pos n α
  have hc : (multinomial t : ℝ) ≤ denom M n α * s.count.mant * 2^s.count.exp := by
    rw [mul_assoc, denom, le_inv_mul_iff₀ (by positivity)]
    have h := s.retention hR.le
    rw [ht, FloatCount.value, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  refine ⟨s.count.mant, s.count.exp, s.size_pos hR, hb, le_trans ?_ hc, hc, ?_⟩
  · exact_mod_cast fiber_bound j hj.1
  intro k hk d
  obtain ⟨p,hp,hd,he,hc'⟩ := transport s hR hs ht hk d
  refine ⟨p,hp,hd,he,fun z => funext fun i => Fin.ext ?_⟩
  exact (hc' z i).trans (hist_ofFn (weights j) i)

/-- Sufficient condition for a designated fallback histogram to be admitted.
The information surplus pays the Stirling correction and the exponent lost
to the product of the binary mantissas. -/
theorem admit {α D p : ℝ} {j : Hist M n} {b e : ℕ} (hj : Valid j) (hr : Row α j b e)
    (hn : 0 < n) {P : Fin M → ℝ} (hp : 0 < p) (hq : ∀ i, p ≤ P i) (hs : ∑ i, P i = 1)
    (hd : ∀ i, ((weights j i:ℝ)-n*P i)^2 ≤ n*D)
    (h : logb 2 (denom M n α) + budget M n α + k ≤
      (∑ i, (weights j i:ℝ)*info P i) - ((M:ℝ)-1)/2*logb 2 n - M*(1+D/p)/log 2) :
    k ≤ e := by
  have h₁ := h.trans (shell_log hn hj.1 hj.2 hp hq hs hd)
  have h₂ : 0 < denom M n α := lt_of_lt_of_le zero_lt_one (denom_ge M n α)
  have h₃ : 0 < (multinomial (List.ofFn (weights j)):ℝ) := by
    apply Nat.cast_pos.mpr
    apply Nat.pos_of_mul_pos_right (b := ((List.ofFn (weights j)).map Nat.factorial).prod)
    rw [multinomial_spec]; exact Nat.factorial_pos _
  have h₄ : (multinomial (List.ofFn (weights j)):ℝ) ≤
      denom M n α * 2^budget M n α * 2^e :=
    hr.2.2.2.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hr.2.1) h₂.le) (by positivity))
  have h₅ := h₁.trans (logb_le_logb_of_le (by norm_num) h₃ h₄)
  rw [logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
    logb_pow,logb_pow,logb_self_eq_one (by norm_num),mul_one,mul_one] at h₅
  exact_mod_cast le_of_add_le_add_left h₅

theorem bank (hn : 4 ≤ n) (hM : 0 < M) {α : ℝ} (ha : 0 ≤ α)
    {W : Finset (Hist M n)} (hw : ∀ j ∈ W, Valid j) :
    ∃ b e : Hist M n → ℕ, ∀ j ∈ W, Row α j (b j) (e j) := by
  have h (j : Hist M n) : ∃ b e, j ∈ W → Row α j b e := by
    by_cases h : j ∈ W
    · obtain ⟨b,e,hr⟩ := make_row hn hM ha (hw j h)
      exact ⟨b,e,fun _ => hr⟩
    · exact ⟨0,0,fun hj => (h hj).elim⟩
  choose b e he using h
  exact ⟨b,e,he⟩

theorem packs {α : ℝ} {W : Finset (Hist M n)} {b e : Hist M n → ℕ}
    (hr : ∀ j ∈ W, Row α j (b j) (e j)) {i : Hist M n}
    (hi : i ∈ W) (hk : k ≤ e i) (d : ℕ) :
    ∃ s : Hist M n → Pack (Fin n → Fin M) k,
      ∀ j ∈ W.filter (fun j => k ≤ e j),
        ((fiber typeOf j).card : ℝ) ≤ denom M n α * (s j).size ∧
        (∀ z, typeOf ((s j).word z) = j) ∧
        ((s j).m : ℝ)/2^(s j).d ≤ (2:ℝ)^budget M n α/2^d := by
  obtain ⟨p,_⟩ := (hr i hi).2.2.2.2 k hk d
  suffices ∀ j, ∃ q : Pack (Fin n → Fin M) k, j ∈ W.filter (fun j => k ≤ e j) →
      ((fiber typeOf j).card : ℝ) ≤ denom M n α * q.size ∧
      (∀ z, typeOf (q.word z) = j) ∧
      (q.m : ℝ)/2^q.d ≤ (2:ℝ)^budget M n α/2^d by
    choose s h using this
    exact ⟨s,h⟩
  intro j
  by_cases h : j ∈ W.filter (fun j => k ≤ e j)
  · obtain ⟨hj, he⟩ := mem_filter.mp h
    have r := hr j hj
    obtain ⟨q,hq,hd,hc,hu⟩ := r.2.2.2.2 k he d
    refine ⟨q,fun _ => ⟨?_,hu,?_⟩⟩
    · rw [hc,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc]
      exact r.2.2.1
    · rw [hq,hd]
      exact div_le_div_of_nonneg_right (by exact_mod_cast r.2.1) (by positivity)
  · exact ⟨p,fun hj => (h hj).elim⟩

set_option maxHeartbeats 1400000 in
/-- A finite simultaneous statement. The window and fallback need only
satisfy deterministic tests. The dyadic law, layer tables, admitted family,
random high digits and output law are constructed together. -/
theorem assemble (hn : 4 ≤ n) (hM : 0 < M) {P : Fin M → ℝ} (hs : ∑ i, P i = 1)
    {p α D F : ℝ} (hp : 0 < p) (hq : ∀ i, p ≤ P i) (ha : 0 ≤ α)
    (hD : 0 ≤ D) (hd : 4*D ≤ n)
    (W : Finset (Hist M n)) (hv : ∀ j ∈ W, Valid j)
    (hw : ∀ x : Fin n → Fin M, (∀ a, |(counts x a:ℝ)-n*P a| ≤ 4*√(n*D)) → typeOf x ∈ W)
    (i : Hist M n) (hi : i ∈ W)
    (hf : ∀ a, ((weights i a:ℝ)-n*P a)^2 ≤ n*F)
    (hk : logb 2 (denom M n α) + budget M n α + k ≤
      (∑ a, (weights i a:ℝ)*info P a) - ((M:ℝ)-1)/2*logb 2 n - M*(1+F/p)/log 2)
    (bQ : ℕ) (hbQ : (M : ℝ) * (2 : ℝ) ^ (-(bQ : ℤ)) ≤ p / 2)
    (d t : ℕ) (T : ℝ) :
    let L := exp (2 * (M : ℝ) * (2 : ℝ) ^ (-(bQ : ℤ)) / p)
    let B := budget M n α
    let H := denom M n α
    let C := H*(1+(2:ℝ)^B/2^d)
    ∃ (q : Fin M → ℕ) (b e : Hist M n → ℕ) (s : Hist M n → Pack (Fin n → Fin M) k),
      let Q := fun a => (q a:ℝ)*(2:ℝ)^(-(bQ:ℤ))
      let G := W.filter (fun j => k ≤ e j)
      let R := draw G (bucket typeOf (joint Q n)) (fun j => (s j).emit) i t
      let U := C*(L^n)^2/(∑ j ∈ G, bucket typeOf (joint P n) j)
      let f := (1-∑ j ∈ G, bucket typeOf (joint Q n) j)^t
      (∑ a, Q a = 1) ∧ (∀ a, 0 < Q a) ∧
      (∀ a, Q a ≤ L * P a) ∧ (∀ a, P a ≤ L * Q a) ∧
      (∀ j ∈ W, Row α j (b j) (e j)) ∧ i ∈ G ∧
      (∀ j ∈ G, ∀ z, typeOf ((s j).word z) = j) ∧
      (1 - ∑ j ∈ G, bucket typeOf (joint P n) j ≤
        M * (2 * exp (-4*D)) +
        (∑ x ∈ univ.filter (fun x => total (info P) n x < T), joint P n x) +
        ((n:ℝ)+1)^M * (H*2^B*2^k) * (2:ℝ)^(-T)) ∧
      Decodes R k ∧ (∀ x, 0 ≤ R x) ∧ ∑ x, R x = 1 ∧
        kl R (joint P n) ≤ logb 2 U+f*logb 2 (C/bucket typeOf (joint P n) i) ∧
        tv R (joint P n) ≤ 1-(1-f)/U := by
  intro L B H C
  have hp' : ∀ a, 0 < P a := fun a => hp.trans_le (hq a)
  obtain ⟨q,hqs,hqp,_,hL,h₁,h₂,_⟩ := dyadic_proposal_exists hM hp' hs hp hq bQ hbQ
  obtain ⟨b,e,hr⟩ := bank hn hM ha hv
  have hi' := admit (hv i hi) (hr i hi) (by omega) hp hq hs hf hk
  obtain ⟨s,hsp⟩ := packs hr hi hi' d
  have hiG : i ∈ W.filter (fun j => k ≤ e j) := mem_filter.mpr ⟨hi, hi'⟩
  have hu := fun j hj => (hsp j hj).2.1
  refine ⟨q,b,e,s,hqs,hqp,h₁,h₂,hr,hiG,hu,?_,?_⟩
  · have hg := gate hp' hs hD (by omega) hd W b e hw (denom_ge M n α)
      (fun j hj => (hr j hj).2.1) (fun j hj => (hr j hj).2.2.1) k T
    rw [Fintype.card_fin] at hg
    exact hg
  · exact output hp' hs (fun a => (hqp a).le) hqs hL h₁ h₂ hiG s (denom_ge M n α)
      (fun j hj => (hsp j hj).1) hu (by positivity) (fun j hj => (hsp j hj).2.2) t

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.HSPMComplete
