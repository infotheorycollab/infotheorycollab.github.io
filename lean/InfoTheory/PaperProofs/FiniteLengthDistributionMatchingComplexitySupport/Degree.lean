module

public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Unique

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open Real Finset

variable {k n : ℕ} {α β : Type*}

def heavy (H : Finset (Fin k)) (u : Bits k) := fun j : H => u j.val

def refill {H : Finset (Fin k)} (h : H → Bool) (v : Bits k) : Bits k :=
  fun i => if hi : i ∈ H then h ⟨i,hi⟩ else v i

theorem refill_heavy {H : Finset (Fin k)} (h : H → Bool) (v : Bits k) :
    heavy H (refill h v) = h := by
  funext i
  simp [heavy,refill,i.property]

theorem refill_avg (H : Finset (Fin k)) (F : Bits k → ℝ) :
    avg (fun u => avg (fun v => F (refill (heavy H u) v))) = avg F := by
  have he (u v) : refill (heavy H u) v = splice Hᶜ u v := by
    funext i
    by_cases hi : i ∈ H <;> simp [refill,heavy,splice,hi]
  simp_rw [he]
  exact splice_avg _ _

def rare (f : Bits k → Fin n → α) (g : α → ℝ) (H : Finset (Fin k)) (p : ℝ)
    (i : Fin n) (h : H → Bool) : ℝ :=
  if avg (fun v => g (f (refill h v) i)) < p/4 then 1 else 0

theorem rare_nonneg (f : Bits k → Fin n → α) (g : α → ℝ) (H : Finset (Fin k)) (p : ℝ)
    (i : Fin n) (h : H → Bool) : 0 ≤ rare f g H p i h := by
  unfold rare; split <;> norm_num

theorem rare_cost [Fintype α] {P : α → ℝ} (hp : ∀ x, 0 < P x) (hP : ∑ a, P a = 1)
    {f : Bits k → Fin n → α} (hf : Function.Injective f)
    (H : Finset (Fin k)) (I : Finset (Fin n)) {g : α → ℝ} (hg : ∀ x, g x = 0 ∨ g x = 1)
    (p : ℝ) (hm : p = expect P g) :
    p/4 * avg (fun u => ∑ i ∈ I, rare f g H p i (heavy H u)) ≤
      log 2 * (kl (out f) (joint P n) + H.card) := by
  let B (h : H → Bool) := I.filter fun i => avg (fun v => g (f (refill h v) i)) < p/4
  let F (h : H → Bool) (x : Fin n → α) := (B h).card * (p/2) - ∑ i ∈ B h, g (x i)
  have h (h : H → Bool) : expect (joint P n) (fun x => exp (F h x)) ≤ 1 := by
    exact score_product hp hP (B h) (fun i => {i}) (fun i x => g (x i))
      (fun i _ => fun x y he => congrArg g (he i (mem_singleton_self i)))
      (fun _ _ _ _ hn => by simp [hn]) (fun i _ x => hg (x i))
      (fun i _ => (hm.trans (expect_coord hP g i).symm).le)
  have hb := scored_labels hp hf (heavy H) F h
  have he : log (Fintype.card (H → Bool)) = H.card * log 2 := by
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Nat.cast_pow,log_pow]
    norm_num
  rw [he,← refill_avg H] at hb
  rw [← avg_mul]
  refine le_trans ?_ (hb.trans_eq (by ring))
  apply avg_mono
  intro u
  simp_rw [refill_heavy]
  let h := heavy H u
  have he' : ∑ i ∈ I, rare f g H p i h = (B h).card := by
    unfold B rare
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [he']
  unfold F
  rw [avg_sub,avg_const,avg_sum (B h) (fun i v => g (f (refill h v) i))]
  have hs : ∑ i ∈ B h, avg (fun v => g (f (refill h v) i)) ≤ ∑ _i ∈ B h, p/4 :=
    sum_le_sum fun i hi => (show _ < p/4 from (mem_filter.mp hi).2).le
  rw [sum_const,nsmul_eq_mul] at hs
  change _ ≤ (B h).card * (p/2) - ∑ i ∈ B h, avg (fun v => g (f (refill h v) i))
  linarith

def miss (Y : α → ℝ) (a x : α) := 1 - hit Y a x

theorem miss_binary (Y : α → ℝ) (a x : α) : miss Y a x = 0 ∨ miss Y a x = 1 := by
  unfold miss
  rcases hit_binary Y a x with h|h <;> simp [h]

theorem miss_prob [Fintype α] {P : α → ℝ} (hs : ∑ a, P a = 1) (Y : α → ℝ) (a : α) :
    1 - expect P (hit Y a) = expect P (miss Y a) := by
  unfold expect miss
  simp_rw [mul_sub,mul_one,sum_sub_distrib,hs]

theorem center_variance {f : Bits k → Fin n → α} {S : Fin n → Finset (Fin k)}
    (hs : ∀ i, On (S i) (fun u => f u i))
    {Y : α → ℝ} {a : α} {γ p : ℝ} (hg : 0 < γ) (hgap : Gap Y a γ) (hp : 0 < p) (hp' : p ≤ 1)
    {H W : Finset (Fin k)} {C : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ C) (hw : W = S i \ H) (u : Bits k) :
    (γ^2/4*(p/4))*(avg (fun v => allHit (hit Y a) C (f (splice W u v))) -
      rare f (miss Y a) H p i (heavy H u)) ≤ var (trial f Y C W u) := by
  have he (v) : f (refill (heavy H u) v) i = f (splice W u v) i := by
    apply hs
    intro j hj
    by_cases h : j ∈ H <;> simp [refill,heavy,splice,hw,hj,h]
  unfold rare
  split
  · have hh : avg (fun v => allHit (hit Y a) C (f (splice W u v))) ≤ 1 := by
      refine le_trans (avg_mono (g := fun _ => 1) ?_) (avg_const _ _).le
      intro v
      rcases allHit_binary (hit_binary Y a) C (f (splice W u v)) with h|h <;> simp [h]
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hh)).trans
      (var_nonneg _)
  rename_i h
  rw [sub_zero]
  simp_rw [he] at h
  refine variance_event _ _ _ (a := C.card*Y a) hg (by positivity) (by linarith)
    (le_of_not_gt h) ?_ ?_
  · intro v
    rcases allHit_binary (hit_binary Y a) C (f (splice W u v)) with h|h
    · exact .inl h
    · exact .inr ⟨h,cluster_low h⟩
  intro v
  by_cases h : Y (f (splice W u v) i) = Y a
  · exact .inl (by simp [miss,hit,h])
  exact .inr ⟨by simp [miss,hit,h],cluster_high hg hgap hi h⟩


theorem trial_range {Y : α → ℝ} {R : ℝ} (hR : 0 ≤ R) (h : ∀ x y, |Y x - Y y| ≤ R)
    (f : Bits k → Fin n → α) {C : Finset (Fin n)} {r : ℕ} (hc : C.card ≤ r)
    (W : Finset (Fin k)) (u : Bits k) : Fourth (r*R) (trial f Y C W u) := by
  apply fourth_range
  intro v w
  unfold trial clusterSum
  rw [← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum fun _ _ => h _ _)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hR

def twoHop (S : Fin n → Finset (Fin k)) (L : Finset (Fin k)) (i : Fin n) :=
  insert i ((S i ∩ L).biUnion (neighbors S))

theorem twoHop_iff {S : Fin n → Finset (Fin k)} {L : Finset (Fin k)} {i t : Fin n} :
    t ∈ twoHop S L i ↔ t = i ∨ ∃ j ∈ S i ∩ L, j ∈ S t := by
  simp [twoHop]

theorem twoHop_symm {S : Fin n → Finset (Fin k)} {L : Finset (Fin k)} {i t : Fin n}
    (h : t ∈ twoHop S L i) : i ∈ twoHop S L t := by
  rcases twoHop_iff.mp h with rfl|⟨j,hj,ht⟩
  · exact twoHop_iff.mpr (.inl rfl)
  exact twoHop_iff.mpr (.inr ⟨j,mem_inter.mpr ⟨ht,(mem_inter.mp hj).2⟩,(mem_inter.mp hj).1⟩)

theorem twoHop_size {S : Fin n → Finset (Fin k)} {s T : ℕ}
    (hh : ∀ i, (S i).card ≤ s) {L : Finset (Fin k)}
    (ht : ∀ j ∈ L, (neighbors S j).card ≤ T) (hr : 0 < s*T) (i : Fin n) :
    (twoHop S L i).card ≤ s*T := by
  by_cases he : (S i ∩ L).Nonempty
  · obtain ⟨j,hj⟩ := he
    rw [twoHop,insert_eq_of_mem (mem_biUnion.mpr ⟨j,hj,mem_neighbors.mpr (mem_inter.mp hj).1⟩)]
    refine card_biUnion_le.trans ((sum_le_sum (fun j hj => ht j (mem_inter.mp hj).2)).trans ?_)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_card inter_subset_left).trans (hh i))
  simpa [twoHop,not_nonempty_iff_eq_empty.mp he] using (show 1 ≤ s*T from hr)

theorem twoHop_pack {S : Fin n → Finset (Fin k)} {s T : ℕ}
    (hh : ∀ i, (S i).card ≤ s) {H B : Finset (Fin k)}
    (ht : ∀ j ∈ (H ∪ B)ᶜ, (neighbors S j).card ≤ T) (hr : 0 < s*T)
    (hb : 2*(∑ j ∈ B, (neighbors S j).card) ≤ n) :
    let W := fun i => S i ∩ (H ∪ B)ᶜ
    let C := twoHop S (H ∪ B)ᶜ
    ∃ I : Finset (Fin n), n ≤ 2*(I.card*(s*T)*(s*T)) ∧
      (I : Set (Fin n)).PairwiseDisjoint C ∧ (I : Set (Fin n)).PairwiseDisjoint W ∧
      (∀ i ∈ I, W i = S i \ H) := by
  intro W C
  let A := (B.biUnion (neighbors S))ᶜ
  have hA : n ≤ 2*A.card := by
    have h := card_biUnion_le (s := B) (t := neighbors S)
    rw [show A = _ from rfl,card_compl,Fintype.card_fin]
    omega
  have hc := twoHop_size hh ht hr
  obtain ⟨I,hi,hd,hs⟩ := pack A C (d := s*T)
    (fun i _ => ⟨i,twoHop_iff.mpr (.inl rfl)⟩)
    (fun i _ => hc i) (fun t => (card_le_card fun i hi =>
      twoHop_symm (mem_filter.mp hi).2).trans (hc t))
  refine ⟨I,by omega,hd,?_,?_⟩
  · intro i hii t hti hn
    apply disjoint_left.mpr
    intro j hj hj'
    exact disjoint_left.mp (hd hii hti hn) (twoHop_iff.mpr (.inl rfl))
      (twoHop_iff.mpr (.inr ⟨j,hj',(mem_inter.mp hj).1⟩))
  intro i hii
  ext j
  have hn (hj : j ∈ S i) : j ∉ B := fun hb =>
    mem_compl.mp (hi hii) (mem_biUnion.mpr ⟨j,hb,mem_neighbors.mpr hj⟩)
  by_cases hj : j ∈ S i
  · simp [W,hj,hn hj]
  simp [W,hj]

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open Real Finset

variable {k n : ℕ} {α β : Type*}

theorem gap_bound [Fintype α] {P : α → ℝ} (hp : ∀ x, 0 < P x) (hP : ∑ a, P a = 1)
    {Y : α → ℝ} {a : α} {γ R q : ℝ} (hg : 0 < γ) (hgap : Gap Y a γ)
    (hR : 0 ≤ R) (hy : ∀ x y, |Y x - Y y| ≤ R) (hq : q = expect P (hit Y a))
    (hq₀ : 0 < q) (hq₁ : q < 1)
    {f : Bits k → Fin n → α} (hf : Function.Injective f) {S : Fin n → Finset (Fin k)}
    (hs : ∀ i, On (S i) (fun u => f u i))
    {s T : ℕ} (hh : ∀ i, (S i).card ≤ s) {H B : Finset (Fin k)}
    (ht : ∀ j ∈ (H ∪ B)ᶜ, (neighbors S j).card ≤ T) (hr : 0 < s*T)
    (hb : 2*(∑ j ∈ B, (neighbors S j).card) ≤ n) (μ : ℝ) :
    let r : ℝ := s*T
    let L := avg (fun u => |total Y n (f u) - μ|)
    let K := kl (out f) (joint P n)
    let b := (1-q)/4
    (n:ℝ) / r^2 * q^(s*T) ≤ 4*(2*(log 2 * K + 1 + log 2 * (K + H.card)/b) +
      (8*(r*R)*L + 16*L^2)/(γ^2/4*b)) := by
  intro r L K b
  let W := fun i => S i ∩ (H ∪ B)ᶜ
  let C := twoHop S (H ∪ B)ᶜ
  obtain ⟨I,hi,hd,hw,he⟩ := twoHop_pack hh ht hr hb
  have hsh (i : Fin n) (_ : i ∈ I) : Shield S (W i) (C i) :=
    fun t j hj h => twoHop_iff.mpr (.inr ⟨j,h,hj⟩)
  have hpos : 0 < 1-q := by linarith
  have hb' : 0 < b := by unfold b; positivity
  have hc := twoHop_size hh ht hr
  let D := fun i u => rare f (miss Y a) H (1-q) i (heavy H u)
  have h := packed hp hP hf hs hd hsh hw (hit_binary Y a) (p := q^(s*T)) (by positivity)
    (fun i _ => by
      rw [← hq]
      exact pow_le_pow_of_le_one hq₀.le hq₁.le (hc i))
    (a := γ^2/4*b) (by positivity) (M := ((s*T:ℕ):ℝ)*R) (by positivity)
    (Y := Y) (fun i _ => trial_range hR hy _ (hc i) _)
    D (fun i _ _ => rare_nonneg _ _ _ _ _ _)
    (fun i hii => center_variance hs hg hgap hpos (by linarith)
      (twoHop_iff.mpr (.inl rfl)) (he i hii)) μ
  have hd' : avg (fun u => ∑ i ∈ I, D i u) ≤ log 2 * (K + H.card)/b :=
    (le_div_iff₀' hb').mpr (rare_cost hp hP hf H I (miss_binary Y a) (1-q)
      (by rw [hq,miss_prob hP]))
  have hr' : 0 < r := by unfold r; exact_mod_cast hr
  have hi' : (n:ℝ) / r^2 ≤ 2*I.card := by
    rw [div_le_iff₀ (by positivity)]
    have : (n:ℝ) ≤ 2*((I.card:ℝ)*r*r) := by unfold r; exact_mod_cast hi
    linarith
  dsimp only at h
  rw [Nat.cast_mul] at h
  apply le_trans (mul_le_mul_of_nonneg_right hi' (by positivity : 0 ≤ q^(s*T)))
  unfold L K r
  linarith only [h,hd']

theorem normalize_gap {b d a R : ℝ} (hb : 0 < b) (hd : 0 < d) (ha : 0 < a)
    (hR : 0 ≤ R) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧
    ∀ r L K h x m : ℝ, 0 ≤ r → 0 ≤ L → L ≤ d*x → K ≤ d*x → 0 ≤ h → 1 ≤ x →
    m ≤ 4*(2*(log 2 * K + 1 + log 2 * (K+h)/b) + (8*(r*R)*L + 16*L^2)/a) →
    m < A*h + C*(r*x+x^2) := by
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  let A := 8*log 2/b
  let U := 8*log 2*d + A*d
  let V := 32*R*d/a
  let Z := 64*d^2/a
  have hA : 0 < A := by unfold A; positivity
  have hU : 0 < U := by unfold U; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have hZ : 0 < Z := by unfold Z; positivity
  refine ⟨A, U+V+Z+9,hA,by positivity,fun r L K h x m hr hl hu hk _ hx hm => ?_⟩
  have hx' : 0 < x := by linarith
  have hK := mul_le_mul_of_nonneg_left hk ht.le
  have hK' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left hk h) ht.le)
    hb.le
  have hL := div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 8*(r*R)))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hu 2) (by norm_num : (0:ℝ) ≤ 16))) ha.le
  have h : m ≤ A*h + U*x + V*(r*x) + Z*x^2 + 8 := by
    unfold U V Z A
    simp only [div_eq_mul_inv] at *
    linarith only [hm,hK,hK',hL]
  have hsq : x ≤ x^2 := by nlinarith
  have hrx := mul_nonneg hr hx'.le
  linarith only [h,hx,hsq,hrx,mul_le_mul_of_nonneg_left hsq hU.le,
    mul_nonneg hU.le hrx,mul_nonneg hV (sq_nonneg x),mul_nonneg hZ.le hrx]


variable [Fintype α]

def maxMass (P : α → ℝ) : ℝ := by
  classical
  exact ∑ x, if ∀ y, P y ≤ P x then P x else 0

theorem max_info {P : α → ℝ} (hp : ∀ x, 0 < P x) (hP : ∑ a, P a = 1)
    (hv : 0 < dispersion P) :
    ∃ a, (∀ x, info P a ≤ info P x) ∧ maxMass P = expect P (hit (info P) a) := by
  classical
  obtain ⟨u,v,_⟩ := spread hP hv
  obtain ⟨a,_,ha⟩ := univ.exists_max_image P ⟨u,mem_univ _⟩
  have hm (x) : P x ≤ P a := ha x (mem_univ x)
  refine ⟨a,fun x => neg_le_neg (logb_le_logb_of_le (by norm_num) (hp x) (hm x)),?_⟩
  unfold maxMass expect
  refine sum_congr rfl fun x _ => ?_
  by_cases h : ∀ y, P y ≤ P x
  · have he : info P x = info P a := by unfold info; rw [le_antisymm (hm x) (h a)]
    simp [h,hit,he]
  have hlt : P x < P a := lt_of_le_of_ne (hm x) fun e => h (fun y => (hm y).trans_eq e.symm)
  have he : info P x ≠ info P a :=
    (neg_lt_neg (logb_lt_logb (by norm_num : (1:ℝ)<2) (hp x) hlt)).ne'
  simp [h,hit,he]

theorem maxMass_bounds {P : α → ℝ} (hp : ∀ x, 0 < P x) (hP : ∑ a, P a = 1)
    (hv : 0 < dispersion P) : 0 < maxMass P ∧ maxMass P < 1 := by
  obtain ⟨a,_,h⟩ := max_info hp hP hv
  rw [h]
  exact hit_total hp hP (spread hP hv) a

def DegreeBound (P : α → ℝ) (c A C : ℝ) :=
  ∀ {n k s T : ℕ}, 2 ≤ n → ∀ f : Bits k → Fin n → α,
    Function.Injective f → kl (out f) (joint P n) ≤ c*logb 2 n →
    ∀ S : Fin n → Finset (Fin k), (∀ i, On (S i) (fun u => f u i)) →
    (∀ i, (S i).card ≤ s) → ∀ H B : Finset (Fin k),
    (∀ j ∈ (H ∪ B)ᶜ, (neighbors S j).card ≤ T) → 0 < s*T →
    2*(∑ j ∈ B, (neighbors S j).card) ≤ n →
    (n:ℝ) / (s*T:ℝ)^2 * maxMass P^(s*T) <
      A * H.card + C*((s:ℝ)*T*logb 2 n + logb 2 n^2)

theorem degree_bound {P : α → ℝ} (hp : ∀ x, 0 < P x) (hP : ∑ a, P a = 1)
    (hv : 0 < dispersion P) (c : ℝ) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ DegreeBound P c A C := by
  obtain ⟨a,ha,hq⟩ := max_info hp hP hv
  obtain ⟨hq₀,hq₁⟩ := maxMass_bounds hp hP hv
  obtain ⟨γ,hg,hgap⟩ := gap_of_min ha
  obtain ⟨v,_,hmax⟩ := univ.exists_max_image (info P) ⟨a,mem_univ a⟩
  let R := info P v - info P a
  have hR : 0 ≤ R := sub_nonneg.mpr (ha _)
  have hy (x y) : |info P x - info P y| ≤ R := by
    rw [abs_le]; unfold R
    constructor <;> linarith [ha x,ha y,hmax x (mem_univ x),hmax y (mem_univ y)]
  obtain ⟨D,hD,hl⟩ := l1_concentration hp hP hv
  let d := |c|+2*D
  have hd : 0 < d := by unfold d; positivity
  have hb : 0 < (1-maxMass P)/4 := by linarith
  obtain ⟨A,C,hA,hC,h⟩ := normalize_gap hb hd
    (by positivity : 0 < γ^2/4*((1-maxMass P)/4)) hR
  refine ⟨A,C,hA,hC,?_⟩
  intro n k s T hn f hf hk S hs hh H B ht hr hB
  have hx : 1 ≤ logb 2 n := by
    simpa [logb_self_eq_one (by norm_num : (1:ℝ)<2)] using logb_le_logb_of_le
      (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2) (by exact_mod_cast hn : (2:ℝ) ≤ n)
  have h₁ := mul_le_mul_of_nonneg_right (le_abs_self c)
    (show 0 ≤ logb 2 n by linarith)
  exact h _ _ _ _ _ _ (by positivity) (avg_nonneg fun _ => abs_nonneg _)
    ((hl (by omega) f hf c hk).trans (by unfold d; nlinarith))
    (by unfold d; nlinarith) (by positivity) hx
    (gap_bound hp hP hg hgap hR hy hq hq₀ hq₁ hf hs hh ht hr hB (center k n))

/-- Any two sets suffice. In particular H and B may be the two consecutive
degree blocks in decreasing fan-out order. -/
theorem degree_gap {P : α → ℝ} (hp : ∀ x, 0 < P x) (hP : ∑ a, P a = 1)
    (hv : 0 < dispersion P) (c : ℝ) :
    ∃ c₀ C₃ : ℝ, 0 < c₀ ∧ 0 < C₃ ∧
    ∀ {n k s T : ℕ}, 2 ≤ n → ∀ f : Bits k → Fin n → α,
      Function.Injective f → kl (out f) (joint P n) ≤ c*logb 2 n →
      ∀ S : Fin n → Finset (Fin k), (∀ i, On (S i) (fun u => f u i)) →
      (∀ i, (S i).card ≤ s) → ∀ H B : Finset (Fin k),
      (∀ j ∈ (H ∪ B)ᶜ, (neighbors S j).card ≤ T) → 0 < s*T →
      2*(∑ j ∈ B, (neighbors S j).card) ≤ n →
      c₀ * ((n:ℝ)/(s:ℝ)^2/(T:ℝ)^2) * maxMass P^(2*s*T) <
        H.card + c*logb 2 n + C₃*((s:ℝ)*T*logb 2 n + logb 2 n^2) := by
  obtain ⟨A,C,hA,hC,h⟩ := degree_bound hp hP hv c
  obtain ⟨hq₀,hq₁⟩ := maxMass_bounds hp hP hv
  refine ⟨1/A,C/A+|c|,by positivity,by positivity,?_⟩
  intro n k s T hn f hf hk S hs hh H B ht hr hB
  have h₁ := h hn f hf hk S hs hh H B ht hr hB
  have h₂ := pow_le_pow_of_le_one hq₀.le hq₁.le
    (show s*T ≤ 2*s*T by rw [mul_assoc];omega)
  have hx : 1 ≤ logb 2 n := by
    simpa [logb_self_eq_one (by norm_num : (1:ℝ)<2)] using logb_le_logb_of_le
      (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2) (by exact_mod_cast hn : (2:ℝ) ≤ n)
  have hx' : 0 < logb 2 n := by linarith
  have h₃ : -c*logb 2 n ≤ |c| * ((s:ℝ)*T*logb 2 n+logb 2 n^2) :=
    mul_le_mul (neg_le_abs c) (by nlinarith [show 0 ≤ (s:ℝ)*T*logb 2 n by positivity])
      hx'.le (abs_nonneg _)
  rw [show (n:ℝ)/(s:ℝ)^2/(T:ℝ)^2 = n/(s*T:ℝ)^2 by ring]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have h₄ := div_lt_div_of_pos_right h₁ hA
  rw [add_div,mul_div_cancel_left₀ _ hA.ne'] at h₄
  simp only [div_eq_mul_inv] at h₄ ⊢
  linarith only [h₃,h₄]

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open Real Finset

variable {k n : ℕ} {α β : Type*}
open Filter

theorem solve_bounded {q C : ℝ} (hq : 0 < q) (hq' : q < 1) (hC : 0 < C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {x : ℝ} {r : ℕ}, 1 ≤ logb 2 x → 0 < x → 0 < r →
      x / (r:ℝ)^2 * q^r < C*(r*logb 2 x + logb 2 x^2) →
      logb 2 x - 4*logb 2 (logb 2 x) - D ≤ r*(-logb 2 q) := by
  let b := -logb 2 q
  have hb : 0 < b := neg_pos.mpr (logb_neg (by norm_num) hq hq')
  let K := C*(b⁻¹+1)*(b⁻¹)^2
  have hK : 0 < K := by unfold K; positivity
  refine ⟨max 0 (logb 2 K),le_max_left _ _,fun {x r} hx hp hr hu => ?_⟩
  let z := logb 2 x
  have hz : 0 < z := lt_of_lt_of_le zero_lt_one hx
  have hz' : 0 ≤ logb 2 z := logb_nonneg (by norm_num) hx
  by_cases h : z ≤ r*b
  · exact le_trans (sub_le_self _ (le_max_left _ _)) ((sub_le_self _ (by positivity)).trans h)
  have h' : (r:ℝ) ≤ b⁻¹*z := (le_inv_mul_iff₀' hb).mpr (not_le.mp h).le
  have h₁ : x*q^r ≤ K*z^4 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at hu
    refine hu.le.trans ?_
    have h₂ : C*(r*z + z^2)*(r:ℝ)^2 ≤ C*((b⁻¹*z)*z + z^2)*(b⁻¹*z)^2 := by gcongr
    exact h₂.trans_eq (by unfold K;ring)
  have hlog := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h₁
  rw [logb_mul hp.ne' (by positivity),logb_mul hK.ne' (by positivity),logb_pow,logb_pow] at hlog
  push_cast at hlog
  unfold z at hlog
  linarith [le_max_right (0:ℝ) (logb 2 K)]

variable [Fintype α]

theorem many_inputs {P : α → ℝ} (hp : ∀ x, 0 < P x) (hP : ∑ a, P a = 1)
    (hv : 0 < dispersion P) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} (f : Bits k → Fin n → α),
      Function.Injective f → kl (out f) (joint P n) ≤ c*logb 2 n → 0 < k := by
  have he := entropy_pos hp hP hv
  filter_upwards [input_lower hp hP hv (le_max_left (1/2) c) (half_pos he),
    eventually_gt_atTop 0,log_n_large.eventually (eventually_gt_atTop 0)] with n hn h₀ hl
  intro k f hf hk
  have h := hn f hf (hk.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hl.le))
  have hk' : 0 < (k:ℝ) := lt_of_lt_of_le (mul_pos (by positivity) (by linarith)) h
  exact_mod_cast hk'

def alphaQ (P : α → ℝ) := -logb 2 (maxMass P)

theorem alphaQ_pos {P : α → ℝ} (hp : ∀ x, 0 < P x) (hP : ∑ a, P a = 1)
    (hv : 0 < dispersion P) : 0 < alphaQ P :=
  let h := maxMass_bounds hp hP hv
  neg_pos.mpr (logb_neg (by norm_num) h.1 h.2)

theorem bounded_log {P : α → ℝ} (hp : ∀ x, 0 < P x) (hP : ∑ a, P a = 1)
    (hv : 0 < dispersion P) (c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ {k s T : ℕ} (f : Bits k → Fin n → α),
      Function.Injective f → kl (out f) (joint P n) ≤ c*logb 2 n →
      ∀ S : Fin n → Finset (Fin k), (∀ i, On (S i) (fun u => f u i)) →
      (∀ i, (S i).card ≤ s) → (∀ j, (neighbors S j).card ≤ T) →
      logb 2 n - 4*logb 2 (logb 2 n) - C ≤ s*T*alphaQ P := by
  obtain ⟨A,B,_,hB,h⟩ := degree_bound hp hP hv c
  obtain ⟨hq,hq'⟩ := maxMass_bounds hp hP hv
  obtain ⟨C,hC,hc⟩ := solve_bounded hq hq' hB
  refine ⟨C,hC,?_⟩
  filter_upwards [many_inputs hp hP hv c,eventually_ge_atTop 2,
    log_n_large.eventually (eventually_ge_atTop 1)] with n hn hn' hl
  intro k s T f hf hk S hs hh ht
  have hk' := hn f hf hk
  have hT := (card_pos.mpr (neighbors_nonempty hf hs ⟨0,hk'⟩)).trans_le (ht _)
  have hr := Nat.mul_pos (positive_locality hf hs hh hk') hT
  have h' := h hn' f hf hk S hs hh ∅ ∅ (fun j _ => ht j) hr (by simp)
  have hz : 0 < n := by omega
  simpa only [Nat.cast_mul,alphaQ] using hc hl (by positivity) hr (by simpa using h')


theorem bounded_fanout {P : α → ℝ} (hp : ∀ x, 0 < P x) (hP : ∑ a, P a = 1)
    (hv : 0 < dispersion P) (c : ℝ) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ {k s T : ℕ} (f : Bits k → Fin n → α),
      Function.Injective f → kl (out f) (joint P n) ≤ c*logb 2 n →
      ∀ S : Fin n → Finset (Fin k), (∀ i, On (S i) (fun u => f u i)) →
      (∀ i, (S i).card ≤ s) → (∀ j, (neighbors S j).card ≤ T) →
      (logb 2 n - 4*logb 2 (logb 2 n) - C)/(T*alphaQ P) ≤ s ∧
      ∀ {w D : ℕ}, 0 < w → s ≤ w*2^D →
      logb 2 (logb 2 n) - logb 2 T - logb 2 (2*alphaQ P) - logb 2 w ≤ D := by
  obtain ⟨C,_,h⟩ := bounded_log hp hP hv c
  have ha := alphaQ_pos hp hP hv
  refine ⟨C,?_⟩
  filter_upwards [h,many_inputs hp hP hv c,log_n_large.eventually (eventually_gt_atTop 0),
    log_n_large.eventually (small_logb (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<4) C)]
    with n hn h₀ hx hl
  intro k s T f hf hk S hs hh ht
  have hk' := h₀ f hf hk
  have hT := (card_pos.mpr (neighbors_nonempty hf hs ⟨0,hk'⟩)).trans_le (ht _)
  have h' := hn f hf hk S hs hh ht
  have h₁ : (logb 2 n - 4*logb 2 (logb 2 n) - C)/(T*alphaQ P) ≤ s :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨h₁,?_⟩
  intro w D hw hd
  change 4 * logb 2 (logb 2 n) + C ≤ 1/2*logb 2 n at hl
  have h₂ : (T*(2*alphaQ P))⁻¹ * logb 2 n ≤ s := by
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  have h₃ := lift_depth hw hd (by positivity) hx h₂
  rw [logb_inv,logb_mul (by positivity) (by positivity)] at h₃
  linarith

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open Real Finset

variable {k n : ℕ} {α β : Type*}

open Filter

def tower : ℕ → ℕ
| 0 => 1
| r+1 => 2^tower r

theorem tower_lt (n : ℕ) : n < tower n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih =>
    rw [tower]
    exact lt_of_le_of_lt ih (Nat.lt_two_pow_self)

theorem tower_inc : StrictMono tower :=
  strictMono_nat_of_lt_succ fun i => by rw [tower]; exact Nat.lt_two_pow_self

def star (n : ℕ) := Nat.find (show ∃ m, n ≤ tower m from ⟨n,(tower_lt n).le⟩)

theorem star_le {n m : ℕ} (h : n ≤ tower m) : star n ≤ m := Nat.find_min' _ h

theorem star_spec (n : ℕ) : n ≤ tower (star n) := Nat.find_spec (show ∃ m, n ≤ tower m from ⟨n,(tower_lt n).le⟩)

theorem star_large : Tendsto star atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop (tower m)] with n hn
  exact tower_inc.le_iff_le.mp (hn.trans (star_spec n))

def threshold (b : ℕ) : ℕ → ℕ
| 0 => b
| j+1 => 2^(threshold b j)^2

theorem threshold_inc (b : ℕ) (hb : 0 < b) : StrictMono (threshold b) := by
  have hpos (i) : 0 < threshold b i := by cases i <;> simp [threshold,hb]
  apply strictMono_nat_of_lt_succ
  intro i
  rw [threshold]
  apply lt_of_le_of_lt _ (Nat.lt_two_pow_self)
  nlinarith [hpos i]

theorem tower_quad (b : ℕ) :
    ∃ K, ∀ s j, 3*(threshold (b*s) j)^2 ≤ tower (K+s+j) := by
  let K := 3*b^2 + 5
  have hg (i : ℕ) (hi : 5 ≤ i) : 4*i ≤ 2^i := by
    induction i, hi using Nat.le_induction with
    | base => norm_num
    | succ i hi ih => rw [pow_succ]; omega
  have base (s : ℕ) : 3*(b*s)^2 ≤ tower (K+s) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [← Nat.add_assoc,tower]
      apply le_trans _ (hg _ (by have := tower_lt (K+s); unfold K at *;omega))
      by_cases h : s = 0
      · subst s; simp; have := tower_lt K; unfold K at *;omega
      have hh : b*(s+1) ≤ 2*(b*s) := by nlinarith [Nat.mul_le_mul_left b (show 1 ≤ s by omega)]
      nlinarith [Nat.pow_le_pow_left hh 2]
  refine ⟨K,fun s j => ?_⟩
  induction j with
  | zero => exact base s
  | succ j ih =>
    rw [← Nat.add_assoc,tower,threshold]
    have hlarge : 5 ≤ tower (K+s+j) := by have := tower_lt (K+s+j); unfold K at *;omega
    rw [← pow_mul]
    refine (Nat.mul_le_mul_right _ (by norm_num : 3 ≤ 2^2)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

def band (d : Fin k → ℕ) (T : ℕ → ℕ) (j : ℕ) :=
  univ.filter fun i => T j < d i ∧ d i ≤ T (j+1)

theorem small_band {s : ℕ} (hs : 0 < s) (d : Fin k → ℕ) (hd : ∑ i, d i ≤ n*s)
    (T : ℕ → ℕ) (hT : StrictMono T) :
    ∃ j < 2*s, 2*(∑ i ∈ band d T j, d i) ≤ n := by
  have hh : (range (2*s) : Set ℕ).PairwiseDisjoint (band d T) := by
    intro j _ l _ hn
    apply disjoint_left.mpr
    intro i hi hi'
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hi).2
    obtain ⟨h₃,h₄⟩ := (mem_filter.mp hi').2
    rcases lt_or_gt_of_ne hn with h|h
    · exact h₃.not_ge (h₂.trans (hT.monotone h))
    exact h₁.not_ge (h₄.trans (hT.monotone h))
  by_contra! h
  have h₀ : ∑ _j ∈ range (2*s), n < ∑ j ∈ range (2*s), 2*(∑ i ∈ band d T j, d i) :=
    sum_lt_sum_of_nonempty (by simp [hs.ne']) fun j hj => h j (mem_range.mp hj)
  rw [sum_const,smul_eq_mul,card_range,← mul_sum,← sum_biUnion hh] at h₀
  have h₁ : ∑ i ∈ (range (2*s)).biUnion (band d T), d i ≤ ∑ i, d i :=
    sum_le_sum_of_subset (subset_univ _)
  nlinarith


theorem log_cube : ∀ᶠ n : ℕ in atTop, logb 2 n ^ 3 ≤ n := by
  filter_upwards [log_n_large.eventually (small_logb (by norm_num : (0:ℝ)<1)
    (by norm_num : (0:ℝ)<3) 0),log_n_large.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with n hn hl hz
  change 0 < logb 2 n at hl
  apply (logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp
  rw [logb_pow]
  simpa using hn

theorem log_nat_le {n : ℕ} (hn : 0 < n) : logb 2 (n:ℝ) ≤ n := by
  have h : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hh := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h
  simpa [logb_pow,logb_self_eq_one (by norm_num : (1:ℝ)<2)] using hh

theorem exponential_cover {D q : ℝ} (hD : 0 < D) (hq : 0 < q) :
    ∃ b : ℕ, 0 < b ∧ ∀ {s t : ℕ}, 0 < s → b*s ≤ t →
      D*s*(s*t:ℝ)^2 ≤ q^(s*t) * ((2^(t^2) : ℕ):ℝ) := by
  obtain ⟨b,hb⟩ := exists_nat_gt (|logb 2 D| + 3 + |logb 2 q|)
  have hb' : 0 < b := by
    have h : 0 < (b:ℝ) := by linarith [abs_nonneg (logb 2 D),abs_nonneg (logb 2 q)]
    exact_mod_cast h
  refine ⟨b,hb',fun {s t} hs ht => ?_⟩
  have ht' := (Nat.mul_pos hb' hs).trans_le ht
  push_cast
  apply (logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp
  rw [logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
    logb_mul (by positivity) (by positivity),logb_pow,logb_pow,logb_pow,
    logb_self_eq_one (by norm_num)]
  have hst : 1 ≤ (s:ℝ)*t := by exact_mod_cast Nat.mul_pos hs ht'
  have hst' : (s:ℝ) ≤ (s:ℝ)*t := by exact_mod_cast Nat.le_mul_of_pos_right s ht'
  have hh : (b:ℝ)*s ≤ t := by exact_mod_cast ht
  have h₁ : logb 2 D ≤ |logb 2 D| * ((s:ℝ)*t) :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hst)
  have h₂ : logb 2 ((s:ℝ)*t) ≤ (s:ℝ)*t := by simpa using log_nat_le (Nat.mul_pos hs ht')
  push_cast
  linarith only [log_nat_le hs,hst',h₁,h₂,mul_le_mul_of_nonneg_right hb.le
    (show 0 ≤ (s:ℝ)*t by positivity),mul_le_mul_of_nonneg_right hh
    (show 0 ≤ (t:ℝ) by positivity),mul_le_mul_of_nonneg_right (neg_le_abs (logb 2 q))
    (show 0 ≤ (s:ℝ)*t by positivity)]

theorem cover_incompatible {A C q n h s r U z : ℝ}
    (hA : 0 < A) (hC : 0 < C) (hs : 1 ≤ s) (hU : 0 < U) (hr : 0 < r)
    (hu : U ≤ z) (ht : r ≤ z) (hz : z^3 ≤ n) (hh : h*U ≤ n*s)
    (he : (A+2*C)*s*r^2 ≤ q*U) : A*h + C*(r*z+z^2) ≤ n/r^2*q := by
  have hz' : 0 < z := hU.trans_le hu
  have hn : 0 ≤ n := le_trans (by positivity) hz
  have h₁ : (r*z+z^2)*U ≤ 2*n*s := by
    calc
      _ ≤ (z*z+z^2)*z := by gcongr
      _ = 2*z^3 := by ring
      _ ≤ 2*n*s := (by linarith : 2*z^3 ≤ 2*n).trans (le_mul_of_one_le_right (by positivity) hs)
  have h₂ : (A*h + C*(r*z+z^2))*U ≤ (A+2*C)*s*n := by
    linarith only [mul_le_mul_of_nonneg_left hh hA.le,mul_le_mul_of_nonneg_left h₁ hC.le]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hU
  linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg r),mul_le_mul_of_nonneg_left he hn]

theorem high_count {s U : ℕ} {d : Fin k → ℕ} (hd : ∑ i, d i ≤ n*s) :
    (univ.filter fun i => U < d i).card * U ≤ n*s := by
  let H := univ.filter fun i => U < d i
  have h : ∑ _i ∈ H, U ≤ ∑ i ∈ H, d i :=
    sum_le_sum fun i hi => (show U < d i from (mem_filter.mp hi).2).le
  rw [sum_const,smul_eq_mul] at h
  exact h.trans ((sum_le_sum_of_subset (subset_univ H)).trans hd)


variable [Fintype α]

/-- Degree bands between consecutive thresholds. There are 2s bands,
so one has total degree at most n/2. Starting at b*s avoids dependence
on the last low-degree tail and keeps only three tower levels per wire. -/
theorem universal_locality {P : α → ℝ} (hp : ∀ x, 0 < P x) (hP : ∑ a, P a = 1)
    (hv : 0 < dispersion P) (c : ℝ) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ {k s : ℕ} (f : Bits k → Fin n → α),
      Function.Injective f → kl (out f) (joint P n) ≤ c*logb 2 n → Local f s →
      star n ≤ 3*s+K := by
  obtain ⟨A,C,hA,hC,h⟩ := degree_bound hp hP hv c
  obtain ⟨hq,_⟩ := maxMass_bounds hp hP hv
  obtain ⟨b,hb,hexp⟩ := exponential_cover (show 0 < A+2*C by positivity) hq
  obtain ⟨K,hK⟩ := tower_quad b
  refine ⟨K+1,?_⟩
  filter_upwards [many_inputs hp hP hv c,log_cube,eventually_ge_atTop 2] with n hn hz hn'
  intro k s f hf hk hloc
  choose S hs using hloc
  have hh (i) : (S i).card ≤ s := (hs i).1
  have hon (i) : On (S i) (fun u => f u i) := (hs i).2
  have hs' := positive_locality hf hon hh (hn f hf hk)
  have hbs := Nat.mul_pos hb hs'
  let d := fun i => (neighbors S i).card
  have hd : ∑ i, d i ≤ n*s := total_degree hh
  let T := threshold (b*s)
  have hT : StrictMono T := threshold_inc _ hbs
  obtain ⟨j,hj,hbnd⟩ := small_band hs' d hd T hT
  let t := T j
  let U := T (j+1)
  let H := univ.filter fun i => U < d i
  let B := band d T j
  have ht : b*s ≤ t := hT.monotone (Nat.zero_le j)
  have ht' := hbs.trans_le ht
  have hu : t < U := hT (Nat.lt_succ_self j)
  have hu' := ht'.trans hu
  have he : (A+2*C)*s*(s*t:ℝ)^2 ≤ maxMass P^(s*t)*U := hexp hs' ht
  have hhigh : (H.card:ℝ)*U ≤ n*s := by exact_mod_cast high_count (U := U) hd
  have hl (i) (hi : i ∈ (H ∪ B)ᶜ) : d i ≤ t := by
    by_contra! hn
    apply mem_compl.mp hi
    rcases lt_or_ge U (d i) with hl|hl
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hl⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hn,hl⟩)
  have hgap := h hn' f hf hk S hon hh H B hl (Nat.mul_pos hs' ht') hbnd
  by_contra! hcontra
  have hsize : tower (K+s+2*s+1) < n := by
    by_contra! h'
    have := star_le h'
    omega
  rw [tower] at hsize
  have hlog : (tower (K+s+2*s):ℝ) ≤ logb 2 n := by
    have h' : (2:ℝ)^tower (K+s+2*s) ≤ n := by exact_mod_cast hsize.le
    have he' := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h'
    rwa [logb_pow,logb_self_eq_one (by norm_num),mul_one] at he'
  have hU : U ≤ tower (K+s+2*s) := by
    have h₁ : 3*U^2 ≤ tower (K+s+(j+1)) := hK s (j+1)
    have h₂ : U ≤ 3*U^2 := by nlinarith
    exact (h₂.trans h₁).trans (tower_inc.monotone (by omega))
  have hr : s*t ≤ tower (K+s+2*s) := by
    have h₁ : 3*t^2 ≤ tower (K+s+j) := hK s j
    have h₂ : s ≤ t := (Nat.le_mul_of_pos_left _ hb).trans ht
    have h₃ : s*t ≤ 3*t^2 := by nlinarith
    exact (h₃.trans h₁).trans (tower_inc.monotone (by omega))
  exact hgap.not_ge (cover_incompatible hA hC (by exact_mod_cast hs') (by positivity)
    (by positivity) (le_trans (by exact_mod_cast hU) hlog)
    (le_trans (by exact_mod_cast hr) hlog) hz hhigh he)

theorem universal_depth {P : α → ℝ} (hp : ∀ x, 0 < P x) (hP : ∑ a, P a = 1)
    (hv : 0 < dispersion P) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {k w D : ℕ} (f : Bits k → Fin n → α), Function.Injective f →
      kl (out f) (joint P n) ≤ c*logb 2 n → ∀ (encode : α → Fin w → Bool), 0 < w →
      Function.Injective encode → Realized encode f D →
      logb 2 (star n) - logb 2 4 - logb 2 w ≤ D := by
  obtain ⟨K,h⟩ := universal_locality hp hP hv c
  filter_upwards [h,star_large.eventually (eventually_gt_atTop (4*K))] with n hn hz
  intro k w D f hf hk encode hw he hd
  have h₁ := hn f hf hk (realized_local he hd)
  have h₂ : (star n:ℝ) ≤ 4*((w*2^D:ℕ):ℝ) := by exact_mod_cast (by omega :
    star n ≤ 4*(w*2^D))
  have h₃ : 0 < star n := by omega
  have h₄ := lift_depth hw (le_refl (w*2^D)) (by norm_num : (0:ℝ)<4⁻¹)
    (by positivity : 0 < (star n:ℝ)) (by linarith)
  rw [logb_inv] at h₄
  linarith

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
end
