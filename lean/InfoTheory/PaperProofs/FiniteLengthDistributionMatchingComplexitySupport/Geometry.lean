module

public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Shell
public import Mathlib.Analysis.SpecialFunctions.Stirling

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.FP.Shell
open Real Finset
open InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite

variable {M n : ℕ}

/-- Explicit upper companion of the lower Stirling bound. -/
theorem upper_stirling (hn : 0 < n) :
    log n.factorial ≤ n * log n - n + log n / 2 + 1 := by
  cases n with
  | zero => omega
  | succ m =>
    have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le m)
    simp only [Function.comp_apply,Nat.succ_eq_add_one,Nat.zero_add,
      Stirling.log_stirlingSeq_formula] at h
    rw [log_mul (by norm_num : (2:ℝ)≠0)
      (by positivity : ((m+1:ℕ):ℝ) ≠ 0),
      log_div (by positivity : ((m+1:ℕ):ℝ) ≠ 0) (exp_pos _).ne',log_exp] at h
    norm_num [log_inv] at h
    push_cast
    linarith

theorem multinomial_log (w : Fin M → ℕ) (hn : ∑ i, w i = n) :
    log (multinomial (List.ofFn w)) + ∑ i, log (w i).factorial = log n.factorial := by
  have he := multinomial_spec (List.ofFn w)
  rw [List.map_ofFn,List.prod_ofFn,List.sum_ofFn,hn] at he
  have hp : 0 < multinomial (List.ofFn w) * ∏ i, (w i).factorial := by
    simp only [Function.comp_apply] at he
    rw [he]
    exact Nat.factorial_pos _
  have hp₁ := Nat.pos_of_mul_pos_right hp
  have hp₂ := Nat.pos_of_mul_pos_left hp
  have hh := congrArg (fun j : ℕ => log j) he
  change log ((multinomial (List.ofFn w) * ∏ i, (w i).factorial:ℕ):ℝ) = log n.factorial at hh
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_prod,
    log_prod (fun i _ => by have := Nat.factorial_pos (w i);positivity)] at hh
  exact hh

theorem coordinate_bound {w : ℕ} (hw : 0 < w) (hw' : w ≤ n)
    {p q D : ℝ} (hp : 0 < p) (hq : p ≤ q) (hd : ((w:ℝ)-n*q)^2 ≤ n*D) :
    log w.factorial ≤ w*log n+w*log q-n*q+log n/2+1+D/p := by
  have hn : 0 < n := by omega
  have h₀ : 0 < q := hp.trans_le hq
  have h₁ := log_le_sub_one_of_pos (by positivity : 0 < (w:ℝ)/(n*q))
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) h₀.ne'] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (w:ℝ))
  have h₃ : 0 ≤ D := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hd) (by positivity)
  have h₄ : (w:ℝ)*(w/(n*q)-1) ≤ w-n*q+D/p := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ)*q)
    rw [mul_assoc,sub_mul,div_mul_cancel₀ _ (by positivity)]
    have h₅ : n*D ≤ D/p*(n*q) := by
      rw [mul_comm (D/p),←mul_div_assoc,le_div_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_left hq (show 0 ≤ n*D by positivity)]
    linarith only [hd,h₅]
  have h₆ := log_le_log (by positivity : (0:ℝ)<w) (by exact_mod_cast hw' : (w:ℝ) ≤ n)
  linarith only [upper_stirling hw,h₂,h₄,h₆]

/-- Uniform shell-box lower bound. The center Q may vary with n.
D and p are a squared-deviation coefficient and a probability floor. -/
theorem shell_log {w : Fin M → ℕ} {Q : Fin M → ℝ} {p D : ℝ}
    (hn : 0 < n) (h : ∑ i, w i = n) (hw : ∀ i, 0 < w i)
    (hp : 0 < p) (hq : ∀ i, p ≤ Q i) (hs : ∑ i, Q i = 1)
    (hd : ∀ i, ((w i:ℝ)-n*Q i)^2 ≤ n*D) :
    (∑ i, (w i:ℝ)*info Q i) - ((M:ℝ)-1)/2*logb 2 n - M*(1+D/p)/log 2 ≤
      logb 2 (multinomial (List.ofFn w)) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h₁ : (0:ℝ) ≤ log (2*π) := log_nonneg (by linarith [one_le_pi_div_two])
  have hw' (i) : w i ≤ n :=
    (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq h
  have h₃ := sum_le_sum (s := univ) fun i _ => coordinate_bound (hw i) (hw' i) hp (hq i) (hd i)
  have h₄ : ∑ i, (w i:ℝ) = n := by exact_mod_cast h
  simp only [sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,h₄,hs,mul_one,
    sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at h₃
  simp only [info,logb,mul_neg,←mul_div_assoc,sum_neg_distrib,←sum_div]
  apply le_of_mul_le_mul_right _ h₂
  simp only [sub_mul,neg_mul,div_mul_cancel₀ _ h₂.ne']
  linarith only [h₃,h₁,multinomial_log w h,Stirling.le_log_factorial_stirling hn.ne']


def free (a b : Fin M) : Finset (Fin M) := (univ.erase b).erase a

theorem split_sum {a b : Fin M} (hab : a ≠ b) (F : Fin M → ℝ) :
    ∑ i, F i = ∑ i ∈ free a b, F i + F a + F b := by
  rw [free,sum_erase_add _ _ (mem_erase.mpr ⟨hab,mem_univ a⟩),sum_erase_add _ _ (mem_univ b)]

theorem free_sum_bound {a b : Fin M} {R : ℝ} (hr : 0 ≤ R) (F : Fin M → ℝ)
    (h : ∀ i ∈ free a b, |F i| ≤ R) :
    |∑ i ∈ free a b, F i| ≤ M*R := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum h)
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hr
  exact_mod_cast (card_le_univ (free a b)).trans_eq (Fintype.card_fin _)

/-- The ideal penultimate count after the first M−2 digits have fixed
their respective coordinates. -/
def penultimate (Y Q : Fin M → ℝ) (a b : Fin M) (n : ℕ) (u : Fin M → ℕ) :=
  n*Q a - (∑ i ∈ free a b, ((u i:ℝ)-n*Q i)*(Y i-Y b))/(Y a-Y b)

def fill (a b : Fin M) (n : ℕ) (u : Fin M → ℕ) (v : ℕ) (i : Fin M) :=
  if i = b then n - (∑ j ∈ free a b, u j) - v else if i = a then v else u i

theorem fill_free {a b i : Fin M} (hi : i ∈ free a b) (u : Fin M → ℕ) (v : ℕ) :
    fill a b n u v i = u i := by
  simp only [free,mem_erase] at hi
  simp [fill,hi.1,hi.2.1]

theorem penultimate_bound {a b : Fin M} {Y Q : Fin M → ℝ} (hy : Y a ≠ Y b)
    {u : Fin M → ℕ} {R K : ℝ} (hr : 0 ≤ R) (hk : 0 ≤ K)
    (hu : ∀ i ∈ free a b, |(u i:ℝ)-n*Q i| ≤ R)
    (hY : ∀ i ∈ free a b, |Y i-Y b| ≤ K*|Y a-Y b|) :
    |penultimate Y Q a b n u - n*Q a| ≤ M*R*K := by
  have h := free_sum_bound (a := a) (b := b)
    (by positivity : 0 ≤ R*(K*|Y a-Y b|))
    (fun i => ((u i:ℝ)-n*Q i)*(Y i-Y b)) (fun i hi => by
      rw [abs_mul];exact mul_le_mul (hu _ hi) (hY _ hi) (abs_nonneg _) hr)
  unfold penultimate
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_div,
    div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hy))]
  linarith only [h]

/-- Complete the histogram at the two reserved coordinates. Bounded
coefficient errors are allowed, including the integer rounding of v. -/
theorem fill_spec {a b : Fin M} {Y Q : Fin M → ℝ} (hy : Y a ≠ Y b)
    (hs : ∑ i, Q i = 1) {u : Fin M → ℕ} {v : ℕ} {R K : ℝ} (hr : 0 ≤ R) (hk : 0 ≤ K)
    (hu : ∀ i ∈ free a b, |(u i:ℝ)-n*Q i| ≤ R)
    (hY : ∀ i ∈ free a b, |Y i-Y b| ≤ K*|Y a-Y b|)
    (hv : |(v:ℝ)-penultimate Y Q a b n u| ≤ 1)
    (hl : ∀ i, R+M*R*(1+K)+1 < n*Q i) :
    let w := fill a b n u v
    ∑ i, w i = n ∧ (∀ i, 0 < w i ∧ |(w i:ℝ)-n*Q i| ≤ R+M*R*(1+K)+1) ∧
    |∑ i, (w i:ℝ)*Y i - n*∑ i, Q i*Y i| ≤ |Y a-Y b| := by
  have hab : a ≠ b := fun h => hy (congrArg Y h)
  have ha := penultimate_bound hy hr hk hu hY
  have ha' : |(v:ℝ)-n*Q a| ≤ M*R*K+1 := by
    rw [← sub_add_sub_cancel (v:ℝ) (penultimate Y Q a b n u) (n*Q a)]
    linarith [abs_add_le ((v:ℝ)-penultimate Y Q a b n u) (penultimate Y Q a b n u-n*Q a)]
  have h₀ := free_sum_bound hr (fun i => (u i:ℝ)-n*Q i) (a := a) (b := b) hu
  have h₁ := split_sum hab Q
  have h₂ : |((n:ℝ)-(∑ i ∈ free a b, (u i:ℝ))-v)-n*Q b| ≤ M*R*(1+K)+1 := by
    rw [sum_sub_distrib,←mul_sum] at h₀
    rw [hs] at h₁
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp h₀).1,(abs_le.mp h₀).2,(abs_le.mp ha').1,
      (abs_le.mp ha').2,congrArg ((n:ℝ)*·) h₁]
  have ht : (∑ i ∈ free a b, u i)+v ≤ n := by
    have h : (∑ i ∈ free a b, (u i:ℝ))+v ≤ n := by linarith [(abs_le.mp h₂).1,hl b]
    exact_mod_cast h
  let w := fill a b n u v
  have hw₁ : w a = v := by simp [w,fill,hab]
  have hw₂ : (w b:ℝ) = n - (∑ i ∈ free a b, (u i:ℝ)) - v := by
    simp only [w,fill,ite_true,Nat.cast_sub (by omega : v ≤ n-(∑ i ∈ free a b,u i)),
      Nat.cast_sub (by omega : (∑ i ∈ free a b,u i) ≤ n),Nat.cast_sum]
  have ht' : ∑ i, (w i:ℝ) = n := by
    rw [split_sum hab,hw₁,hw₂,sum_congr rfl (fun i hi => congrArg Nat.cast (fill_free hi u v))]
    ring
  refine ⟨by exact_mod_cast ht',?_,?_⟩
  · intro i
    have h : |(w i:ℝ)-n*Q i| ≤ R+M*R*(1+K)+1 := by
      by_cases hi : i=b
      · rw [hi,hw₂];linarith
      by_cases hj : i=a
      · rw [hj,hw₁];linarith [show 0 ≤ M*R by positivity]
      have h' : i ∈ free a b := by simp [free,hi,hj]
      rw [show w i = u i from fill_free h' u v]
      linarith [hu _ h',show 0 ≤ M*R*(1+K) by positivity]
    have hp : 0 < (w i:ℝ) := by linarith [(abs_le.mp h).1,hl i]
    exact ⟨by exact_mod_cast hp,h⟩
  · have he : ∑ i, (w i:ℝ)*Y i - n*∑ i, Q i*Y i =
        ∑ i, ((w i:ℝ)-n*Q i)*(Y i-Y b) := by
      simp only [mul_sub,sub_mul,sum_sub_distrib,←sum_mul,←mul_sum,ht',hs]
      simp_rw [mul_assoc (n:ℝ) (Q _) (Y _),←mul_sum]
      ring
    rw [he,split_sum hab,hw₁,sub_self,mul_zero,add_zero]
    rw [sum_congr rfl (fun i hi => by rw [show w i = u i from fill_free hi u v])]
    rw [show (∑ i ∈ free a b, ((u i:ℝ)-n*Q i)*(Y i-Y b)) + (v-n*Q a)*(Y a-Y b) =
        (v-penultimate Y Q a b n u)*(Y a-Y b) by
          unfold penultimate;field_simp [sub_ne_zero.mpr hy];ring]
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hv


abbrev Index (a b : Fin M) (L : ℕ) := {i // i ∈ free a b} → Fin L

theorem index_card {a b : Fin M} (hab : a ≠ b) (ℓ : ℕ) :
    Fintype.card (Index a b (2^ℓ)) = 2^((M-2)*ℓ) := by
  have h : (free a b).card = M-2 := by
    rw [free,card_erase_of_mem (mem_erase.mpr ⟨hab,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  unfold Index
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,h,←pow_mul,mul_comm ℓ]

def slots {a b : Fin M} {L : ℕ} (n : ℕ) (Q : Fin M → ℝ) (z : Index a b L) (i : Fin M) :=
  if hi : i ∈ free a b then ⌊n*Q i⌋₊ + (z ⟨i,hi⟩).val - L/2 else 0

def composition {a b : Fin M} {L : ℕ} (n : ℕ) (Y Q : Fin M → ℝ) (z : Index a b L) :=
  fill a b n (slots n Q z) ⌊penultimate Y Q a b n (slots n Q z)⌋₊

theorem composition_inj {a b : Fin M} {L : ℕ} {Y Q : Fin M → ℝ}
    (h : ∀ i, L+1 < n*Q i) : Function.Injective (composition (a:=a) (b:=b) (L:=L) n Y Q) := by
  intro z z' he
  funext i
  have ht := congrFun he i.val
  unfold composition at ht
  rw [fill_free i.property,fill_free i.property,slots,slots,dite_eq_left i.property,dite_eq_left i.property] at ht
  have hh : L ≤ ⌊n*Q i.val⌋₊ := Nat.le_floor (by linarith [h i.val])
  change ⌊n*Q i.val⌋₊ + (z i).val - L/2 = ⌊n*Q i.val⌋₊ + (z' i).val - L/2 at ht
  apply Fin.ext
  omega

theorem composition_spec {a b : Fin M} {Y Q : Fin M → ℝ} (hy : Y a ≠ Y b)
    (hs : ∑ i, Q i = 1) {L : ℕ} {K : ℝ} (hk : 0 ≤ K)
    (hY : ∀ i ∈ free a b, |Y i-Y b| ≤ K*|Y a-Y b|)
    (hl : ∀ i, (L+1:ℝ)+M*(L+1:ℝ)*(1+K)+1 < n*Q i) (z : Index a b L) :
    let w := composition n Y Q z
    ∑ i, w i = n ∧ (∀ i, 0 < w i ∧ |(w i:ℝ)-n*Q i| ≤ (L+1:ℝ)+M*(L+1:ℝ)*(1+K)+1) ∧
    |∑ i, (w i:ℝ)*Y i - n*∑ i, Q i*Y i| ≤ |Y a-Y b| := by
  have h₀ : 0 ≤ M*(L+1:ℝ)*(1+K) := by positivity
  have hu : ∀ i ∈ free a b, |(slots n Q z i:ℝ)-n*Q i| ≤ (L:ℝ)+1 := by
    intro i hi
    have h₁ : (L:ℝ)+1 < n*Q i := by linarith [hl i]
    have h₂ : L ≤ ⌊n*Q i⌋₊ := Nat.le_floor (by linarith)
    have h₃ : ((z ⟨i,hi⟩).val:ℝ) < L := by exact_mod_cast (z ⟨i,hi⟩).isLt
    have h₄ : ((L/2:ℕ):ℝ) ≤ L := by exact_mod_cast (show L/2 ≤ L by omega)
    rw [slots,dite_eq_left hi,Nat.cast_sub (by omega),Nat.cast_add]
    rw [abs_le]
    constructor <;> linarith [Nat.floor_le (by linarith : 0 ≤ n*Q i),Nat.lt_floor_add_one (n*Q i),
      Nat.cast_nonneg (α := ℝ) (z ⟨i,hi⟩).val,Nat.cast_nonneg (α := ℝ) (L/2)]
  have ha := penultimate_bound hy (by positivity) hk hu hY
  let X := penultimate Y Q a b n (slots n Q z)
  have hx : 0 ≤ X := by
    unfold X
    linarith [(abs_le.mp ha).1,hl a,show 0 ≤ M*(L+1:ℝ) by positivity]
  apply fill_spec hy hs (by positivity) hk hu hY _ hl
  change |(⌊X⌋₊:ℝ)-X| ≤ 1
  rw [abs_le]
  constructor <;> linarith [Nat.floor_le hx,Nat.lt_floor_add_one X]

theorem shell_bound {Y Q : Fin M → ℝ} {a b : Fin M}
    {r s : ℝ} (hr : |r| ≤ 1) (hY : ∀ i, info Q i = r*Y i+s)
    {w : Fin M → ℕ} (h : ∑ i, w i = n) (hs : ∑ i, Q i = 1)
    (he : |∑ i, (w i:ℝ)*Y i - n*∑ i, Q i*Y i| ≤ |Y a-Y b|) :
    n*entropy Q - |Y a-Y b| ≤ ∑ i, (w i:ℝ)*info Q i := by
  have h₀ : ∑ i, (w i:ℝ) = n := by exact_mod_cast h
  have h₁ := mul_le_mul hr he (abs_nonneg _) zero_le_one
  rw [one_mul,← abs_mul] at h₁
  simp only [entropy,hY,mul_add,mul_left_comm (Q _) r,mul_left_comm ((w _):ℝ) r,
    sum_add_distrib,← mul_sum,← sum_mul,h₀,hs]
  linarith only [(abs_le.mp h₁).1]

theorem hist_ofFn (w : Fin M → ℕ) (i : Fin M) : hist (List.ofFn w) i = w i := by
  induction M with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [List.ofFn_succ]
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (w ∘ Fin.succ) i

theorem layer_exists {m w : ℕ} (hn : 4 ≤ n) (hm : 0 < m) (hm' : m ≤ n) (hw : w ≤ m) :
    Nonempty (Layer ((2:ℝ)^(-0.37:ℝ)) m w) := by
  let y := (w:ℝ)/m
  have hy : y ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold y; positivity,(div_le_one (by positivity : (0:ℝ)<m)).mpr (by exact_mod_cast hw)⟩
  let a := Parameters.schedule n 0 y (fun j => Parameters.constant 0*√(j*log n))
    hn le_rfl hy (fun _ => by simp)
  have h : a.Active m w := by
    right
    change |(w:ℝ)-m*((w:ℝ)/m)| ≤ Parameters.constant 0*√(m*log n)
    rw [mul_div_cancel₀ _ (by positivity),sub_self,abs_zero]
    unfold Parameters.constant; positivity
  let L := balanced a false hm hm' hw h
  exact ⟨⟨L.count,L.word,L.rank,L.spec,
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans L.retain⟩⟩

theorem layers_exist (hn : 4 ≤ n) (t : List ℕ) (ht : t ≠ [])
    (hl : t.sum ≤ n) (hw : ∀ w ∈ t, 0 < w) :
    Nonempty (Layers ((2:ℝ)^(-0.37:ℝ)) t) := by
  induction t with
  | nil => contradiction
  | cons w t ih =>
    by_cases he : t = []
    · subst t;exact ⟨.last w⟩
    rw [List.sum_cons] at hl
    have h₀ := hw w (by simp)
    obtain ⟨L⟩ := layer_exists hn (by omega) hl (Nat.le_add_right w t.sum)
    obtain ⟨S⟩ := ih he (by omega) (fun i hi => hw i (by simp [hi]))
    exact ⟨.more L S⟩

theorem finite_layer_map {R : ℝ} {t : List ℕ} (s : Layers R t) (hn : t.sum = n)
    (hm : t.length = M) (split : Bool) :
    ∃ f : Fin s.count.value → Fin n → Fin M, Function.Injective f ∧
      ∀ z (i : Fin M), (univ.filter (fun j => f z j = i)).card = hist t i := by
  subst M n
  exact ⟨s.encode split,s.encode_inj split,s.counts_encode split⟩

theorem type_map (w : Fin M → ℕ) (h : ∑ i, w i = n) (hn : 4 ≤ n)
    (hm : 0 < M) (hw : ∀ i, 0 < w i) {k : ℕ}
    (hk : (k:ℝ) ≤ logb 2 (multinomial (List.ofFn w))-0.37*(M-1:ℕ)) :
    ∃ f : Fin (2^k) → Fin n → Fin M, Function.Injective f ∧
      ∀ z (i : Fin M), (univ.filter (fun j => f z j = i)).card = w i := by
  have ht : (List.ofFn w).length = M := List.length_ofFn
  have hs : (List.ofFn w).sum = n := by rw [List.sum_ofFn,h]
  obtain ⟨s⟩ := layers_exist hn (List.ofFn w)
    (List.length_pos_iff.mp (by omega)) hs.le (by
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact hw i)
  have hk' := s.retained_bits le_rfl (k := k) (by rw [ht];exact hk)
  obtain ⟨f,hf,he⟩ := finite_layer_map s hs ht false
  exact ⟨fun z => f (Fin.castLE hk' z),hf.comp (Fin.castLE_injective _),
    fun z i => (he _ i).trans (hist_ofFn w i)⟩

theorem stage_map {ι : Type*} [Fintype ι] (w : ι → Fin M → ℕ)
    {k₁ k₂ : ℕ} (hc : Fintype.card ι = 2^k₁) (hi : Function.Injective w)
    (h : ∀ z, ∑ i, w z i = n) (hn : 4 ≤ n)
    (hm : 0 < M) (hw : ∀ z i, 0 < w z i)
    (hk : ∀ z, (k₂:ℝ) ≤ logb 2 (multinomial (List.ofFn (w z)))-0.37*(M-1:ℕ)) :
    ∃ f : Bits (k₁+k₂) → Fin n → Fin M, Function.Injective f ∧
      ∀ u, ∃ z, ∀ i, (univ.filter (fun j => f u j = i)).card = w z i := by
  choose g hg he using fun z => type_map (w z) (h z) hn hm (hw z) (hk z)
  have hG : Function.Injective (fun p : ι × Fin (2^k₂) => g p.1 p.2) := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h'
    change g i x = g j y at h'
    have hh : i = j := by
      apply hi
      funext a
      rw [← he i x a,← he j y a,h']
    subst j
    rw [hg i h']
  let E : Bits (k₁+k₂) ≃ ι × Fin (2^k₂) := Fintype.equivOfCardEq
    (by simp [Bits,hc,pow_add])
  exact ⟨_,hG.comp E.injective,fun u => ⟨(E u).1,he _ _⟩⟩

theorem weighted_sum (Y : Fin M → ℝ) {x : Fin n → Fin M} {w : Fin M → ℕ}
    (h : ∀ i, (univ.filter (fun j => x j = i)).card = w i) :
    total Y n x = ∑ i, (w i:ℝ)*Y i := by
  have he := sum_fiberwise_of_maps_to' (g := x) (s := univ) (t := univ)
    (fun _ _ => mem_univ _) Y
  simp only [sum_const,nsmul_eq_mul,h] at he
  exact he.symm

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.FP.Shell
end
