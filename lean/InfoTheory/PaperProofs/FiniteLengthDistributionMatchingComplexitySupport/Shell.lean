module

public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Codec
public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Histogram

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.FP.Shell
open Real Finset

/-! Constant-composition layer products. The first mask selects symbol zero.
Unoccupied slots are filled in order with the residual alphabet shifted by one.
All binary tables retain their own mantissa and exponent. -/

def scatter : List Bool → List ℕ → List ℕ
  | [], _ => []
  | true::u, v => 0 :: scatter u v
  | false::u, v => (v.headD 0 + 1) :: scatter u v.tail

def mask (x : List ℕ) := x.map (· == 0)
def rest (x : List ℕ) := x.filterMap (fun a => if a = 0 then none else some (a-1))

theorem scatter_spec (u : List Bool) (v : List ℕ) (h : u.count true + v.length = u.length) :
    (scatter u v).length = u.length ∧ mask (scatter u v) = u ∧ rest (scatter u v) = v ∧
    (scatter u v).count 0 = u.count true ∧
    ∀ a, (scatter u v).count (a+1) = v.count a := by
  induction u generalizing v with
  | nil =>
    simp at h
    simp [h,scatter,mask,rest]
  | cons b u ih =>
    cases b
    · cases v with
      | nil =>
        have hh := List.count_le_length (a := true) (l := u)
        simp at h
        omega
      | cons x v =>
        simp at h
        obtain ⟨hl,hm,hr,hc,hh⟩ := ih v (by omega)
        unfold mask at hm
        unfold rest at hr
        simp [scatter,mask,rest,hl,hm,hr,hc,hh,List.count_cons]
    · simp at h
      obtain ⟨hl,hm,hr,hc,hh⟩ := ih v (by omega)
      unfold mask at hm
      unfold rest at hr
      simp [scatter,mask,rest,hl,hm,hr,hc,hh]

/-- An actual layer gives more than a subset of words. Its rank function is
a left inverse on the entire rounded integer interval. -/
structure Layer (R : ℝ) (n w : ℕ) where
  count : FloatCount
  word : ℕ → List Bool
  rank : List Bool → ℕ
  spec : ∀ z < count.value, (word z).length = n ∧ (word z).count true = w ∧ rank (word z) = z
  retain : R*(n.choose w:ℝ) ≤ count.value

def factor (a : Parameters) := max ((2:ℝ)^(-0.37:ℝ)) (1-1/(5*(a.n:ℝ)^a.alpha))

def balanced (a : Parameters) (split : Bool) {n w : ℕ} (hn : 0 < n) (hn' : n ≤ a.n)
    (hw : w ≤ n) (hp : a.Active n w) : Layer (factor a) n w where
  count := a.N n w
  word := a.unrank split n w
  rank := a.rank split n w
  spec _ hz := by
    obtain ⟨h₁,h₂,h₃,_⟩ := a.codec split hn hn' hw hp hz
    exact ⟨h₁,h₂,h₃⟩
  retain := a.retention hn hn' hw hp

def unequal (a : Parameters) (split : Bool) {l r w : ℕ} (hl : 0 < l) (hr : 0 < r)
    (hn : l+r ≤ a.n) (hw : w ≤ l+r) (hn' : 25 ≤ a.n)
    {B : ℝ} (hb : 5 ≤ B) (hb' : 9*(a.alpha+2) ≤ B^2)
    (hL : a.Margin l (l+r) w B) (hR : a.Margin r (l+r) w B) :
    Layer (factor a) (l+r) w where
  count := (a.branch l r w).parent a.p a.q
  word := a.rootUnrank split l r w
  rank := a.rootRank split l r w
  spec _ hz := by
    obtain ⟨h₁,h₂,h₃,_⟩ := a.unequal_codec split hl hr hn hz
    exact ⟨h₁,h₂,h₃⟩
  retain := (a.unequal_retention hl hr hn hw hn' a.log_bounds.1 hb hb' hL hR).2

/-- Each successive binary table covers precisely the number of
not-yet-occupied positions. The last symbol needs no mask. -/
inductive Layers (R : ℝ) : List ℕ → Type
  | last (w : ℕ) : Layers R [w]
  | more {w : ℕ} {t : List ℕ} (L : Layer R (w+t.sum) w) (s : Layers R t) :
      Layers R (w::t)

def times (x y : FloatCount) : FloatCount := ⟨x.mant*y.mant,x.exp+y.exp⟩

theorem times_val (x y : FloatCount) : (times x y).value = x.value*y.value := by
  simp only [times,FloatCount.value,pow_add]; ring

def hist : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x::_, 0 => x
  | _::xs, i+1 => hist xs i

def multinomial : List ℕ → ℕ
  | [] => 1
  | w::t => (w+t.sum).choose w * multinomial t

theorem multinomial_spec (t : List ℕ) :
    multinomial t * (t.map Nat.factorial).prod = t.sum.factorial := by
  induction t with
  | nil => simp [multinomial]
  | cons w t ih =>
    simp only [multinomial,List.map_cons,List.prod_cons,List.sum_cons]
    rw [mul_mul_mul_comm,ih]
    simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right w t.sum)

namespace Layers

variable {R : ℝ} {t : List ℕ}

def count : {t : List ℕ} → Layers R t → FloatCount
  | _, .last _ => ⟨1,0⟩
  | _, .more L s => times L.count s.count

def unrank (split : Bool) : {t : List ℕ} → Layers R t → ℕ → List ℕ
  | _, .last w, _ => List.replicate w 0
  | _, .more L s, z =>
    let d := decode split L.count s.count z
    scatter (L.word d.1) (s.unrank split d.2)

def rank (split : Bool) : {t : List ℕ} → Layers R t → List ℕ → ℕ
  | _, .last _, _ => 0
  | _, .more L s, x =>
    join split L.count s.count (L.rank (mask x)) (s.rank split (rest x))

theorem codec (s : Layers R t) (split : Bool) (z : ℕ) (hz : z < s.count.value) :
    (s.unrank split z).length = t.sum ∧
    (∀ i, (s.unrank split z).count i = hist t i) ∧
    s.rank split (s.unrank split z) = z := by
  induction s generalizing z with
  | last w =>
    simp [count,FloatCount.value] at hz
    refine ⟨by simp [unrank],?_,by simp [rank,hz]⟩
    intro i
    cases i <;> simp [unrank,hist,List.count_replicate]
  | @more w t L s ih =>
    rw [count,times_val] at hz
    obtain ⟨hu,hv,hd⟩ := split_spec split hz
    obtain ⟨hul,huc,hur⟩ := L.spec _ hu
    obtain ⟨hvl,hvc,hvr⟩ := ih _ hv
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := scatter_spec _ _ (by rw [hul,huc,hvl])
    simp only [unrank,rank,List.sum_cons,h₁,hul,h₂,h₃,hur,hvr,hd,and_true,true_and]
    intro i
    cases i <;> simp [hist,h₄,h₅,huc,hvc]

theorem nonempty (s : Layers R t) : t ≠ [] := by cases s <;> simp

theorem retention (s : Layers R t) (hr : 0 ≤ R) :
    R^(t.length-1)*(multinomial t:ℝ) ≤ s.count.value := by
  induction s with
  | last w => simp [multinomial,count,FloatCount.value]
  | @more w t L s ih =>
    have ht : t.length = t.length-1+1 := by have := List.length_pos_iff.mpr s.nonempty;omega
    rw [count,times_val,multinomial,Nat.cast_mul,List.length_cons,Nat.add_sub_cancel,
      ht,pow_succ',mul_mul_mul_comm,Nat.cast_mul]
    exact mul_le_mul L.retain ih (by positivity) (by positivity)


theorem hist_zero {i : ℕ} (hi : t.length ≤ i) : hist t i = 0 := by
  induction t generalizing i with
  | nil => simp [hist]
  | cons _ t ih =>
    cases i with
    | zero => simp at hi
    | succ i => exact ih (by simpa using hi)

theorem range_bound (s : Layers R t) (split : Bool) (z : Fin s.count.value) {i : ℕ}
    (hi : i ∈ s.unrank split z) : i < t.length := by
  by_contra! h
  have he := (s.codec split _ z.isLt).2.1 i
  rw [hist_zero h] at he
  exact (List.count_pos_iff.mpr hi).ne' he

/-- The list implementation as an actual finite-alphabet word. -/
def encode (s : Layers R t) (split : Bool) (z : Fin s.count.value) (j : Fin t.sum) :
    Fin t.length :=
  let i : Fin (s.unrank split z).length := j.cast (s.codec split _ z.isLt).1.symm
  ⟨(s.unrank split z).get i,s.range_bound split z (List.get_mem _ _)⟩

theorem ofFn_encode (s : Layers R t) (split : Bool) (z : Fin s.count.value) :
    List.ofFn (fun j => (s.encode split z j).val) = s.unrank split z := by
  apply List.ext_getElem
  · rw [List.length_ofFn,(s.codec split _ z.isLt).1]
  intro i hi hj
  simp [encode]

theorem counts_encode (s : Layers R t) (split : Bool) (z : Fin s.count.value)
    (i : Fin t.length) :
    (univ.filter (fun j => s.encode split z j = i)).card = hist t i := by
  have he := (s.codec split _ z.isLt).2.1 i
  rw [← s.ofFn_encode split z,List.count_ofFn] at he
  simpa only [Fin.val_inj] using he

theorem decode_encode (s : Layers R t) (split : Bool) (z : Fin s.count.value) :
    s.rank split (List.ofFn (fun j => (s.encode split z j).val)) = z.val := by
  rw [s.ofFn_encode]
  exact (s.codec split _ z.isLt).2.2

theorem encode_inj (s : Layers R t) (split : Bool) : Function.Injective (s.encode split) := by
  intro u v h
  apply Fin.ext
  rw [← s.decode_encode split u,← s.decode_encode split v,h]

theorem retained_bits (s : Layers R t) (hr : (2:ℝ)^(-0.37:ℝ) ≤ R) {k : ℕ}
    (hk : (k:ℝ) ≤ logb 2 (multinomial t)-0.37*(t.length-1:ℕ)) : 2^k ≤ s.count.value := by
  have hr' : 0 < R := lt_of_lt_of_le (by positivity) hr
  have hm : 0 < multinomial t := Nat.pos_of_mul_pos_right
    ((multinomial_spec t).symm ▸ Nat.factorial_pos _)
  have hx := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hk
  rw [sub_eq_add_neg,← neg_mul,rpow_add (by norm_num : (0:ℝ)<2),
    rpow_logb (by norm_num) (by norm_num) (by positivity),rpow_natCast,
    rpow_mul_natCast (by norm_num : (0:ℝ)≤2),mul_comm] at hx
  have hh : (2:ℝ)^k ≤ s.count.value := by
    apply le_trans hx
    apply le_trans _ (s.retention hr'.le)
    gcongr
  exact_mod_cast hh

end Layers

def logDenom (L : ℕ → ℝ) (t : List ℕ) := (t.map (fun j => L j+1)).sum

theorem log_sum_bounds {L : ℕ → ℝ} (hL : ∀ j, L j ≤ logb 2 j.factorial ∧ logb 2 j.factorial ≤ L j+1)
    (t : List ℕ) :
    logb 2 (t.map Nat.factorial).prod ≤ logDenom L t ∧
    logDenom L t ≤ logb 2 (t.map Nat.factorial).prod+t.length := by
  induction t with
  | nil => simp [logDenom]
  | cons w t ih =>
    have h₀ : 0 < (t.map Nat.factorial).prod := Nat.pos_of_mul_pos_left
      (show 0 < multinomial t * (t.map Nat.factorial).prod by
        rw [multinomial_spec];exact Nat.factorial_pos _)
    have h₁ := Nat.factorial_pos w
    have he : logDenom L (w::t) = L w + 1 + logDenom L t := by simp [logDenom]
    rw [he,List.map_cons,List.prod_cons,Nat.cast_mul,logb_mul (by positivity) (by positivity),
      List.length_cons,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith [(hL w).1,(hL w).2,ih.1,ih.2]

/-- The dyadic factorial lower bounds support a conservative common payload
without computing the exact floor of transcendental expressions. -/
theorem payload_bounds {L : ℕ → ℝ} (hL : ∀ j, L j ≤ logb 2 j.factorial ∧ logb 2 j.factorial ≤ L j+1)
    (t : List ℕ) :
    logb 2 (multinomial t)-t.length-1 ≤ L t.sum-logDenom L t ∧
      L t.sum-logDenom L t ≤ logb 2 (multinomial t) := by
  have h : 0 < multinomial t * (t.map Nat.factorial).prod := by
    rw [multinomial_spec];exact Nat.factorial_pos _
  have h₁ := Nat.pos_of_mul_pos_left h
  have h₂ := Nat.pos_of_mul_pos_right h
  have he := congrArg (fun j : ℕ => logb 2 j) (multinomial_spec t)
  rw [Nat.cast_mul,logb_mul (by positivity) (by positivity)] at he
  obtain ⟨hl,hu⟩ := log_sum_bounds hL t
  constructor <;> linarith [(hL t.sum).1,(hL t.sum).2]

/-- A first-stage index selects a distinct histogram and the second-stage
index is decoded using that histogram's binary layers. -/
theorem shell_injective {ι : Type*} {R : ℝ} (split : Bool) (t : ι → List ℕ)
    (ht : Function.Injective (fun i => hist (t i))) (s : ∀ i, Layers R (t i))
    {k : ℕ} (hk : ∀ i, 2^k ≤ (s i).count.value) :
    Function.Injective (fun z : ι × Fin (2^k) => (s z.1).unrank split z.2) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change (s i).unrank split x = (s j).unrank split y at h
  have hx := (s i).codec split _ (lt_of_lt_of_le x.isLt (hk i))
  have hy := (s j).codec split _ (lt_of_lt_of_le y.isLt (hk j))
  have he : i = j := by
    apply ht
    funext a
    change hist (t i) a = hist (t j) a
    rw [← hx.2.1 a,← hy.2.1 a,h]
  subst j
  have hr := hx.2.2
  rw [h,hy.2.2] at hr
  rw [Fin.ext hr]

namespace Layers

open InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
variable {R : ℝ} {t : List ℕ}

theorem size_pos (s : Layers R t) (hR : 0 < R) : 0 < s.count.mant := by
  have hm : 0 < multinomial t := Nat.pos_of_mul_pos_right
    (show 0 < multinomial t * (t.map Nat.factorial).prod by
      rw [multinomial_spec]; exact Nat.factorial_pos _)
  have he : (0:ℝ) < s.count.value := lt_of_lt_of_le (by positivity) (s.retention hR.le)
  exact Nat.pos_of_mul_pos_right (show 0 < s.count.value by exact_mod_cast he)

/-- The message and random low bits are separate digits below the high rank. -/
def index (s : Layers R t) {k : ℕ} (hk : k ≤ s.count.exp)
    (bits : ∀ b, Bits b ≃ Fin (2^b)) :
    (Fin s.count.mant × Bits (s.count.exp-k) × Bits k) ≃ Fin s.count.value :=
  (Equiv.prodCongr (Equiv.refl _) (((bits _).prodCongr (bits k)).trans finProdFinEquiv)).trans
    (finProdFinEquiv.trans (finCongr (by rw [← pow_add,Nat.sub_add_cancel hk];rfl)))

def pack (s : Layers R t) (split : Bool) (hR : 0 < R) {k : ℕ} (hk : k ≤ s.count.exp)
    (bits : ∀ b, Bits b ≃ Fin (2^b)) (d : ℕ) :
    HSPM.Pack (Fin t.sum → Fin t.length) k where
  m := s.count.mant
  r := s.count.exp-k
  d := d
  hm := s.size_pos hR
  word := (s.encode split) ∘ (s.index hk bits)
  inj := (s.encode_inj split).comp (s.index hk bits).injective

theorem pack_spec (s : Layers R t) (split : Bool) (hR : 0 < R) {k : ℕ} (hk : k ≤ s.count.exp)
    (bits : ∀ b, Bits b ≃ Fin (2^b)) (d : ℕ) :
    let p := s.pack split hR hk bits d
    p.size = s.count.value ∧
    (∀ z (a : Fin t.length), (HSPM.typeOf (p.word z) a).val = hist t a) ∧
    R^(t.length-1)*(multinomial t:ℝ) ≤ p.size := by
  have he : (s.pack split hR hk bits d).size = s.count.value := by
    simp only [HSPM.Pack.size,pack,FloatCount.value,mul_assoc,←pow_add,Nat.sub_add_cancel hk]
  refine ⟨he,?_,?_⟩
  · intro z i
    change Fin s.count.mant × Bits (s.count.exp-k) × Bits k at z
    rw [← s.counts_encode split (s.index hk bits z) i]
    have eqdi (f : Fin t.sum → Prop) (d e : DecidablePred f) :
        (@Finset.filter _ f d univ) = (@Finset.filter _ f e univ) := by
      rw [Subsingleton.elim d e]
    exact congrArg Finset.card (eqdi (fun j => s.encode split (s.index hk bits z) j = i)
      (fun j => Classical.propDecidable _) (fun j => inferInstance))
  rw [he]
  exact s.retention hR.le

end Layers

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.FP.Shell
end
