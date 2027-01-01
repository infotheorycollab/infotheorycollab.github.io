module

public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Clusters
public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Locality

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open Real Finset

variable {k n : ℕ} {α β : Type*}

def hit (Y : α → ℝ) (a x : α) : ℝ := if Y x = Y a then 1 else 0

theorem hit_binary (Y : α → ℝ) (a x : α) : hit Y a x = 0 ∨ hit Y a x = 1 := by
  unfold hit; split <;> simp

theorem cluster_hit {Y : α → ℝ} {a : α} {C : Finset (Fin n)} {x : Fin n → α}
    (h : allHit (hit Y a) C x = 1) : ∀ i ∈ C, Y (x i) = Y a := by
  intro i hi
  by_contra hn
  have hz : allHit (hit Y a) C x = 0 := prod_eq_zero hi (by simp [hit,hn])
  linarith

theorem cluster_low {Y : α → ℝ} {a : α} {C : Finset (Fin n)} {x : Fin n → α}
    (h : allHit (hit Y a) C x = 1) : clusterSum Y C x ≤ C.card * Y a := by
  rw [clusterSum,sum_congr rfl (cluster_hit h)]
  simp

def Gap (Y : α → ℝ) (a : α) (γ : ℝ) :=
  ∀ x, Y x = Y a ∨ Y a + γ ≤ Y x

theorem cluster_high {Y : α → ℝ} {a : α} {C : Finset (Fin n)} {x : Fin n → α}
    {γ : ℝ} (hg : 0 < γ) (hy : Gap Y a γ)
    {i : Fin n} (hi : i ∈ C) (hn : Y (x i) ≠ Y a) :
    C.card * Y a + γ ≤ clusterSum Y C x := by
  have hm (b : α) : Y a ≤ Y b := by rcases hy b with h|h <;> linarith
  have hs : Y (x i) - Y a ≤ ∑ t ∈ C, (Y (x t) - Y a) :=
    single_le_sum (f := fun t => Y (x t) - Y a) (fun t _ => sub_nonneg.mpr (hm _)) hi
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hs
  unfold clusterSum
  linarith [(hy (x i)).resolve_left hn]

variable [Fintype α]

theorem gap_of_min {Y : α → ℝ} {a : α} (h : ∀ b, Y a ≤ Y b) :
    ∃ γ, 0 < γ ∧ Gap Y a γ := by
  let A := univ.filter fun x => Y x ≠ Y a
  by_cases hA : A.Nonempty
  · obtain ⟨b,hb,hmin⟩ := A.exists_min_image Y hA
    refine ⟨Y b - Y a, sub_pos.mpr (lt_of_le_of_ne (h b) (Ne.symm (mem_filter.mp hb).2)),?_⟩
    intro x
    by_cases hx : Y x = Y a
    · exact .inl hx
    exact .inr (by linarith [hmin x (mem_filter.mpr ⟨mem_univ _,hx⟩)])
  exact ⟨1,one_pos,fun x => .inl (by by_contra hx; exact hA ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩)⟩

theorem hit_total {P Y : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ a, P a = 1)
    (hv : ∃ b c, Y b ≠ Y c) (a : α) :
    0 < expect P (hit Y a) ∧ expect P (hit Y a) < 1 := by
  have h (x) : 0 ≤ P x * hit Y a x ∧ P x * hit Y a x ≤ P x := by
    rcases hit_binary Y a x with hx|hx <;> simp [hx,(hp x).le]
  refine ⟨sum_pos' (fun i _ => (h i).1) ⟨a,mem_univ _,by simp [hit,hp]⟩,?_⟩
  rw [← hs]
  apply sum_lt_sum (fun x _ => (h x).2)
  have : ∃ x, Y x ≠ Y a := by
    by_contra! hn
    obtain ⟨b,c,hbc⟩ := hv
    exact hbc ((hn b).trans (hn c).symm)
  obtain ⟨b,hb⟩ := this
  exact ⟨b,mem_univ _,by simp [hit,hb,hp]⟩

def Strict (Y : α → ℝ) (a : α) := ∀ x, x ≠ a → Y a < Y x

theorem hit_unique {P Y : α → ℝ} {a : α} (h : Strict Y a) :
    expect P (hit Y a) = P a := by
  unfold expect
  rw [sum_eq_single a]
  · simp [hit]
  · exact fun x _ hx => by simp [hit,(h x hx).ne']
  · simp

omit [Fintype α] in
theorem fair_other (j : Fin k) (b : Bool) :
    avg (fun u : Bits k => if u j = b then (0:ℝ) else 1) = 1/2 := by
  let e : Bits k ≃ Bits k := Equiv.ofBijective
    (fun u i => if i = j then !(u i) else u i)
    (Function.Involutive.bijective (by
      intro u
      funext i
      by_cases hi : i = j <;> simp [hi]))
  let g := fun u : Bits k => if u j = b then (0:ℝ) else 1
  have he (u) : g u + g (e u) = 1 := by
    simp [g,e]
    cases u j <;> cases b <;> simp
  have hav : avg (fun u => g (e u)) = avg g := by
    unfold avg
    rw [Equiv.sum_comp e g]
  have hh := avg_congr he
  rw [avg_add,hav,avg_const] at hh
  change avg g = _
  linarith

omit [Fintype α] in
theorem single_variance {f : Bits k → Fin n → α} (hf : Function.Injective f)
    {S : Fin n → Finset (Fin k)} (hs : ∀ i, On (S i) (fun u => f u i))
    {Y : α → ℝ} {a : α} (hy : Strict Y a) {γ : ℝ} (hg : 0 < γ) (hgap : Gap Y a γ)
    (j : Fin k) (u : Bits k) :
    let C := neighbors S j
    (γ^2/4*(1/2))*avg (fun v => allHit (hit Y a) C (f (splice {j} u v))) ≤
      var (trial f Y C {j} u) := by
  intro C
  let e := fun v => allHit (hit Y a) C (f (splice {j} u v))
  by_cases h : ∃ w, e w = 1
  · obtain ⟨w,hw⟩ := h
    refine variance_event _ _ _ (a := C.card * Y a) hg (by norm_num) (by norm_num)
      (fair_other j (w j)).ge ?_ ?_
    · intro v
      rcases allHit_binary (hit_binary Y a) C (f (splice {j} u v)) with h|h
      · exact .inl h
      · exact .inr ⟨h,cluster_low h⟩
    intro v
    by_cases he : v j = w j
    · exact .inl (by simp [he])
    refine .inr ⟨by simp [he],?_⟩
    have hdiff : ∃ i ∈ C, Y (f (splice {j} u v) i) ≠ Y a := by
      by_contra! h'
      have uniq (x : α) (h : Y x = Y a) : x = a :=
        by_contra fun hn => (hy x hn).ne' h
      have sh : Shield S {j} C := by
        intro t r hr h
        rw [mem_singleton.mp h] at hr
        exact mem_neighbors.mpr hr
      have eq : f (splice {j} u v) = f (splice {j} u w) := by
        funext t
        by_cases ht : t ∈ C
        · exact (uniq _ (h' t ht)).trans (uniq _ (cluster_hit hw t ht)).symm
        exact (outside hs sh ht u v).trans (outside hs sh ht u w).symm
      exact he (by simpa [splice] using congrFun (hf eq) j)
    obtain ⟨i,hi,hi'⟩ := hdiff
    exact cluster_high hg hgap hi hi'
  push Not at h
  have hz (v) : e v = 0 := (allHit_binary (hit_binary Y a) C _).resolve_right (h v)
  change _ * avg e ≤ _
  rw [avg_congr hz,avg_const,mul_zero]
  exact var_nonneg _


theorem packed_unique {P : α → ℝ} (hp : ∀ x, 0 < P x) (hP : ∑ a, P a = 1)
    {Y : α → ℝ} {a : α} (hy : Strict Y a) {γ : ℝ} (hg : 0 < γ) (hgap : Gap Y a γ)
    {f : Bits k → Fin n → α} (hf : Function.Injective f) {S : Fin n → Finset (Fin k)}
    (hs : ∀ i, On (S i) (fun u => f u i))
    {s T : ℕ} (hh : ∀ i, (S i).card ≤ s)
    (A : Finset (Fin k)) (ht : ∀ j ∈ A, (neighbors S j).card ≤ T) (μ : ℝ) :
    let L := avg (fun u => |total Y n (f u) - μ|)
    (A.card : ℝ)*P a^T ≤ (T:ℝ)*s*(4*(log 2 * kl (out f) (joint P n) + 1) +
      32*L^2/(γ^2/4*(1/2))) := by
  intro L
  obtain ⟨I,hi,hd,hc⟩ := pack_bits hf hs hh A ht
  have hpa := hp a
  have hle : P a ≤ 1 := hP ▸ (show P a ≤ ∑ x, P x from
    single_le_sum (f := P) (fun x _ => (hp x).le) (mem_univ a))
  have hsh (j : Fin k) (_ : j ∈ I) : Shield S {j} (neighbors S j) := by
    intro t r hr h
    rw [mem_singleton.mp h] at hr
    exact mem_neighbors.mpr hr
  have hw : (I : Set (Fin k)).PairwiseDisjoint (fun j => ({j} : Finset (Fin k))) :=
    fun _ _ _ _ hn => by simp [hn]
  have h := packed hp hP hf hs hd hsh hw (hit_binary Y a) (p := P a^T) (by positivity)
    (fun i hii => by
      rw [hit_unique hy]
      exact pow_le_pow_of_le_one hpa.le hle (ht i (hi hii)))
    (a := γ^2/4*(1/2)) (by positivity) (M := 0) le_rfl
    (Y := Y) (fun i _ u => fourth_bit _ _ (trial_on _ _ _ _ _))
    (fun _ _ => 0) (fun _ _ _ => le_rfl)
    (fun j _ u => by rw [sub_zero]; exact single_variance hf hs hy hg hgap j u) μ
  dsimp only at h
  simp only [sum_const_zero,avg_const,add_zero,mul_zero,zero_mul,zero_add] at h
  have h' : (A.card : ℝ) ≤ (I.card : ℝ)*T*s := by exact_mod_cast hc
  refine (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ P a^T)).trans ?_
  rw [show (I.card : ℝ)*T*s*P a^T = T*s*((I.card:ℝ)*P a^T) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold L
  rw [show 32*L^2/(γ^2/4*(1/2)) = 2*(16*L^2/(γ^2/4*(1/2))) by unfold L; ring]
  linarith only [h]

def UniqueExtreme (P : α → ℝ) (a : α) :=
  (∀ x, x ≠ a → P x < P a) ∨ (∀ x, x ≠ a → P a < P x)

omit [Fintype α] in
theorem orient {P : α → ℝ} (hp : ∀ x, 0 < P x) {a : α} (ha : UniqueExtreme P a) :
    ∃ Y : α → ℝ, Strict Y a ∧ ∀ μ, ∃ ν, ∀ (n : ℕ) (x : Fin n → α),
      |total Y n x - ν| = |total (info P) n x - μ| := by
  rcases ha with h|h
  · exact ⟨info P,fun x hx => neg_lt_neg (logb_lt_logb (by norm_num) (hp x) (h x hx)),
      fun μ => ⟨μ,fun _ _ => rfl⟩⟩
  refine ⟨fun x => -info P x,fun x hx => ?_,fun μ => ⟨-μ,fun n x => ?_⟩⟩
  · simp only [info,neg_neg]
    exact logb_lt_logb (by norm_num) (hp a) (h x hx)
  rw [total,sum_neg_distrib,neg_sub_neg,abs_sub_comm]
  rfl

def lossPower (c : ℝ) : ℕ := if c = 1/2 then 1 else 2

omit [Fintype α] in
theorem power_cost {γ C c : ℝ} (hg : 0 < γ) (hC : 0 < C) (hc : 1/2 ≤ c) :
    ∃ B : ℝ, 0 < B ∧ ∀ x L K : ℝ, 1 ≤ x → 0 ≤ L → L ≤ (c-1/2)*x + 2*C → K ≤ c*x →
      4*(log 2 * K + 1) + 32*L^2/(γ^2/4*(1/2)) ≤ B*x^(lossPower c) := by
  let d := γ^2/4*(1/2)
  have hd : 0 < d := by unfold d; positivity
  have hc' : 0 < c := by linarith
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨4*(log 2 * c + 1) + 32*(c+2*C)^2/d,by positivity,fun x L K hx hl hu hk => ?_⟩
  have hx' : 0 < x := by linarith
  rw [add_mul]
  have h₁ : x ≤ x^lossPower c := by
    unfold lossPower; split <;> nlinarith
  apply add_le_add
  · nlinarith only [mul_le_mul_of_nonneg_left hk ht.le,hx,h₁,
      mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ log 2*c)]
  conv_rhs => rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hd.le
  conv_rhs => rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold lossPower
  split
  · rename_i he
    have h : L ≤ c+2*C := by rw [he] at hu; linarith
    exact (pow_le_pow_left₀ hl h 2).trans (le_mul_of_one_le_right (sq_nonneg _) (by simpa using hx))
  rw [← mul_pow]
  exact pow_le_pow_left₀ hl (by nlinarith) 2


theorem quantile_count {P : α → ℝ} (hp : ∀ x, 0 < P x) (hP : ∑ a, P a = 1)
    (hv : 0 < dispersion P) {a : α} (ha : UniqueExtreme P a) {c : ℝ} (hc : 1/2 ≤ c) :
    ∃ B : ℝ, 0 < B ∧ ∀ {n k s T : ℕ}, 2 ≤ n → ∀ f : Bits k → Fin n → α,
      Function.Injective f → kl (out f) (joint P n) ≤ c*logb 2 n →
      ∀ S : Fin n → Finset (Fin k), (∀ i, On (S i) (fun u => f u i)) →
      (∀ i, (S i).card ≤ s) → ∀ A : Finset (Fin k), (∀ j ∈ A, (neighbors S j).card ≤ T) →
      A.card * (P a)^T ≤ T*s*(B*logb 2 n^lossPower c) := by
  obtain ⟨Y,hy,hor⟩ := orient hp ha
  have hmin (x) : Y a ≤ Y x := by
    by_cases h : x = a
    · rw [h]
    exact (hy x h).le
  obtain ⟨γ,hg,hgap⟩ := gap_of_min hmin
  obtain ⟨C,hC,hl⟩ := l1_concentration hp hP hv
  obtain ⟨B,hB,hb⟩ := power_cost hg hC hc
  refine ⟨B,hB,fun {n k s T} hn f hf hk S hs hh A ht => ?_⟩
  obtain ⟨ν,hν⟩ := hor (center k n)
  have hn' : 1 ≤ logb 2 n := by
    simpa [logb_self_eq_one (by norm_num : (1:ℝ)<2)] using logb_le_logb_of_le
      (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2) (by exact_mod_cast hn : (2:ℝ) ≤ n)
  have ht' := packed_unique hp hP hy hg hgap hf hs hh A ht ν
  dsimp only at ht'
  simp_rw [hν] at ht'
  refine ht'.trans (mul_le_mul_of_nonneg_left
    (hb _ _ _ hn' (avg_nonneg fun _ => abs_nonneg _) (hl (by omega) f hf c hk) hk) (by positivity))

open Filter

theorem small_log {ε : ℝ} (he : 0 < ε) (b : ℝ) :
    ∀ᶠ x : ℝ in atTop, log x + b ≤ ε*x := by
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop ((b-log (ε/2))/(ε/2))] with x hx hu
  rw [div_le_iff₀ (by positivity)] at hu
  have h := log_le_sub_one_of_pos (show 0 < ε/2*x by positivity)
  rw [log_mul (by positivity) hx.ne'] at h
  linarith

theorem small_logb {ε : ℝ} (he : 0 < ε) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ x : ℝ in atTop, a*logb 2 x + b ≤ ε*x := by
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  filter_upwards [small_log (by positivity : 0 < ε*log 2/a) (b*log 2/a)] with x hx
  rw [logb]
  field_simp at hx ⊢
  linarith

theorem log_n_large : Tendsto (fun n : ℕ => logb 2 n) atTop atTop :=
  (tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem input_lower {P : α → ℝ} (hp : ∀ x, 0 < P x) (hP : ∑ a, P a = 1)
    (hv : 0 < dispersion P) {c : ℝ} (hc : 1/2 ≤ c) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ}, ∀ f : Bits k → Fin n → α, Function.Injective f →
      kl (out f) (joint P n) ≤ c*logb 2 n → (n:ℝ)*(entropy P-δ) ≤ k := by
  obtain ⟨C,hC,h⟩ := input_length hp hP hv hc
  have hE := entropy_pos hp hP hv
  let d := δ/(C*entropy P)
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [eventually_gt_atTop 0,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (small_log (by positivity : 0 < d^2) 0)] with n hn hlog
  intro k f hf hk
  have h' := (le_abs_self _).trans (h hn f hf hk)
  have hs : √(log n/n) ≤ d := sqrt_le_iff.mpr ⟨hd.le,
    (div_le_iff₀ (by positivity)).mpr (by simpa using hlog)⟩
  have hu := h'.trans (mul_le_mul_of_nonneg_left hs hC.le)
  unfold d at hu
  field_simp at hu
  linarith

omit [Fintype α] in
theorem positive_locality {f : Bits k → Fin n → α} {S : Fin n → Finset (Fin k)}
    (hf : Function.Injective f) (hs : ∀ i, On (S i) (fun u => f u i))
    {s : ℕ} (hh : ∀ i, (S i).card ≤ s) (hk : 0 < k) : 0 < s := by
  obtain ⟨i,hi⟩ := neighbors_nonempty hf hs ⟨0,hk⟩
  exact (card_pos.mpr ⟨_,mem_neighbors.mp hi⟩).trans_le (hh i)

theorem quantile_log {P : α → ℝ} (hp : ∀ x, 0 < P x) (hP : ∑ a, P a = 1)
    (hv : 0 < dispersion P) {a : α} (ha : UniqueExtreme P a) {c : ℝ} (hc : 1/2 ≤ c)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ {k s T : ℕ} (f : Bits k → Fin n → α),
      Function.Injective f → kl (out f) (joint P n) ≤ c*logb 2 n →
      ∀ S : Fin n → Finset (Fin k), (∀ i, On (S i) (fun u => f u i)) →
      (∀ i, (S i).card ≤ s) → ∀ A : Finset (Fin k), (∀ j ∈ A, (neighbors S j).card ≤ T) →
      η*n ≤ A.card → logb 2 n - T*info P a - logb 2 T - lossPower c * logb 2 (logb 2 n) -
        C ≤ logb 2 s := by
  obtain ⟨B,hB,hb⟩ := quantile_count hp hP hv ha hc
  refine ⟨logb 2 B - logb 2 η,?_⟩
  filter_upwards [eventually_ge_atTop 2,log_n_large.eventually (eventually_gt_atTop 0)]
    with n hn hn'
  change 0 < logb 2 n at hn'
  have hn₀ : 0 < n := by omega
  intro k s T f hf hk S hs hh A ht hA
  have hpa := hp a
  have h := (mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ P a^T)).trans
    (hb hn f hf hk S hs hh A ht)
  have ht' : 0 < T := Nat.pos_of_ne_zero fun hz => by
    simp [hz] at h
    exact (by positivity : 0 < η*n).not_ge h
  have hs' : 0 < s := Nat.pos_of_ne_zero fun hz => by
    simp [hz] at h
    exact (by positivity : 0 < η*n*P a^T).not_ge h
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h
  rw [logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
    logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
    logb_mul (by positivity) (by positivity),logb_pow,logb_pow] at hl
  unfold info
  linarith

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open Real Finset

variable {k n : ℕ} {α β : Type*}

open Filter

theorem zlog {w s D : ℕ} (hw : 0 < w) (hs : 0 < s) (h : s ≤ w*2^D) :
    logb 2 (s : ℝ) ≤ logb 2 w + D := by
  have h' : (s:ℝ) ≤ w*(2:ℝ)^D := by exact_mod_cast h
  have hh := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h'
  rwa [logb_mul (by positivity) (by positivity),logb_pow,logb_self_eq_one (by norm_num),mul_one] at hh

theorem lift_depth {w s D : ℕ} (hw : 0 < w) (h : s ≤ w*2^D)
    {b X : ℝ} (hb : 0 < b) (hX : 0 < X) (hs : b*X ≤ s) :
    logb 2 X + logb 2 b - logb 2 w ≤ D := by
  have hs' := lt_of_lt_of_le (mul_pos hb hX) hs
  have hu := (logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hs).trans
    (zlog hw (by exact_mod_cast hs') h)
  rw [logb_mul hb.ne' hX.ne'] at hu
  linarith

variable [Fintype α]

theorem info_positive {P : α → ℝ} (hp : ∀ x, 0 < P x) (hP : ∑ a, P a = 1)
    (hv : 0 < dispersion P) (a : α) : 0 < info P a := by
  obtain ⟨x,y,hxy⟩ := spread hP hv
  classical
  have : ∃ b, b ≠ a := by
    by_contra! h
    exact hxy (by rw [h x,h y])
  obtain ⟨b,hb⟩ := this
  have hab : P a + P b ≤ ∑ i, P i := by
    simpa [hb,hb.symm] using (sum_le_sum_of_subset_of_nonneg
      (f := P) (subset_univ ({a,b} : Finset α)) (fun i _ _ => (hp i).le))
  exact neg_pos.mpr (logb_neg (by norm_num) (hp a) (by linarith [hp b]))

theorem quantile_depth {P : α → ℝ} (hp : ∀ x, 0 < P x) (hP : ∑ a, P a = 1)
    (hv : 0 < dispersion P) {a : α} (ha : UniqueExtreme P a) {c : ℝ} (hc : 1/2 ≤ c)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ {k s T w D : ℕ} (f : Bits k → Fin n → α),
      Function.Injective f → kl (out f) (joint P n) ≤ c*logb 2 n →
      ∀ S : Fin n → Finset (Fin k), (∀ i, On (S i) (fun u => f u i)) →
      (∀ i, (S i).card ≤ s) → ∀ A : Finset (Fin k), (∀ j ∈ A, (neighbors S j).card ≤ T) →
      η*k ≤ A.card → 0 < w → s ≤ w*2^D →
      logb 2 n - T*info P a - logb 2 T - lossPower c * logb 2 (logb 2 n) -
        C - logb 2 w ≤ D := by
  have he := entropy_pos hp hP hv
  obtain ⟨C,h⟩ := quantile_log hp hP hv ha hc (by positivity : 0 < η*(entropy P/2))
  refine ⟨C,?_⟩
  filter_upwards [h,input_lower hp hP hv hc (half_pos he),eventually_gt_atTop 0] with n hn hl hn'
  intro k s T w D f hf hk S hs hh A ht hA hw hd
  have h₀ := hl f hf hk
  have h₁ : (n:ℝ)*(entropy P/2) ≤ k := by linarith
  have hk' : 0 < (k:ℝ) := lt_of_lt_of_le (by positivity) h₁
  have h₂ := hn f hf hk S hs hh A ht (by nlinarith [mul_le_mul_of_nonneg_left h₁ hη.le])
  have h₃ := zlog hw (positive_locality hf hs hh (by exact_mod_cast hk')) hd
  linarith

omit [Fintype α] in
theorem markov_degree {S : Fin n → Finset (Fin k)} {s : ℕ} (hh : ∀ i, (S i).card ≤ s)
    (x : ℝ) :
    let A := univ.filter fun j => (neighbors S j).card ≤ ⌊x⌋₊
    ((k:ℝ)-A.card)*x ≤ n*s := by
  intro A
  have hu : ∑ j, ((neighbors S j).card : ℝ) ≤ (n:ℝ)*s := by exact_mod_cast total_degree hh
  have h : ∑ _j ∈ univ \ A, x ≤ ∑ j, ((neighbors S j).card : ℝ) := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ \ A))
      (fun i _ _ => by positivity))
    refine sum_le_sum fun j hj => ?_
    have hn : ¬(neighbors S j).card ≤ ⌊x⌋₊ :=
      fun ht => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ j,ht⟩)
    exact (Nat.lt_of_floor_lt (lt_of_not_ge hn)).le
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset (subset_univ A),
    card_univ,Nat.cast_sub (card_le_univ A),Fintype.card_fin] at h
  exact h.trans hu

theorem quantile_threshold {H L r C : ℝ} (hH : 0 < H) (hL : 0 < L)
    (hr : 0 < r) (hr' : r ≤ 1/4) (m : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ {s T : ℕ}, 0 < s → 0 < T → (T:ℝ) ≤ (1-r)/L*x →
      x - T*L - logb 2 T - m * logb 2 x - C ≤ logb 2 s →
      H/L*x ≤ s := by
  have hR : 0 < (1-r)/L := div_pos (by linarith) hL
  filter_upwards [eventually_gt_atTop 0,small_logb (half_pos hr)
    (show 0 < (m:ℝ)+2 by positivity) (C+logb 2 ((1-r)/L)+logb 2 (H/L))] with x hx h
  intro s T hs ht hT hu
  by_contra! hn
  have hs' := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hn.le
  have ht' := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hT
  rw [logb_mul (by positivity) hx.ne'] at hs' ht'
  have he := mul_le_mul_of_nonneg_right hT hL.le
  rw [mul_right_comm,div_mul_cancel₀ _ hL.ne'] at he
  linarith [mul_pos hr hx]


theorem unique_locality {P : α → ℝ} (hp : ∀ x, 0 < P x) (hP : ∑ a, P a = 1)
    (hv : 0 < dispersion P) {a : α} (ha : UniqueExtreme P a) {c : ℝ} (hc : 1/2 ≤ c)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {k s : ℕ} (f : Bits k → Fin n → α),
      Function.Injective f → kl (out f) (joint P n) ≤ c*logb 2 n → Local f s →
      (entropy P/info P a - ε)*logb 2 n ≤ s := by
  let H := entropy P
  let L := info P a
  have hH : 0 < H := entropy_pos hp hP hv
  have hL : 0 < L := info_positive hp hP hv a
  let r := min (1/4) (ε*L/(3*H))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1/4 := min_le_left _ _
  have hε : r * (3*H) ≤ ε*L := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hR : 0 < (1-r)/L := div_pos (by linarith) hL
  obtain ⟨C,h⟩ := quantile_log hp hP hv ha hc (show 0 < r*H by positivity)
  filter_upwards [h,input_lower hp hP hv hc (show 0 < r*H by positivity),
    log_n_large.eventually (quantile_threshold (C := C) hH hL hr hr' (lossPower c)),
    log_n_large.eventually (eventually_ge_atTop (1 / ((1-r)/L))),
    eventually_gt_atTop 0] with n hn hl hq hlarge hn'
  change 1 / ((1-r)/L) ≤ logb 2 n at hlarge
  have hx : 0 < logb 2 n := lt_of_lt_of_le (by positivity) hlarge
  let x := (1-r)/L * logb 2 n
  have hx' : 1 ≤ x := (div_le_iff₀' hR).mp hlarge
  intro k s f hf hk hloc
  choose S hs using hloc
  have hh (i) : (S i).card ≤ s := (hs i).1
  have hon (i) : On (S i) (fun u => f u i) := (hs i).2
  have hk' : (n:ℝ)*(H-r*H) ≤ k := hl f hf hk
  have hb : 0 < H-r*H := by nlinarith
  have hk'' : 0 < (k:ℝ) := lt_of_lt_of_le (by positivity) hk'
  let A := univ.filter fun j => (neighbors S j).card ≤ ⌊x⌋₊
  by_cases hA : r*H*n ≤ A.card
  · have hT : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx'
    have h₁ := hn f hf hk S hon hh A (T := ⌊x⌋₊) (fun j hj => (mem_filter.mp hj).2) hA
    have h₂ := hq (positive_locality hf hon hh (by exact_mod_cast hk'')) hT
      (Nat.floor_le (by linarith : 0 ≤ x)) h₁
    exact le_trans (mul_le_mul_of_nonneg_right (sub_le_self _ he.le) hx.le) h₂
  have h₁ : ((n:ℝ)*((1-2*r)*H))*x ≤ n*s := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith : 0 ≤ x)) (markov_degree hh x)
    change _ ≤ (k:ℝ) - A.card
    linarith
  have h₂ : H/L - ε ≤ ((1-2*r)*H) * ((1-r)/L) := by
    field_simp
    linarith [mul_nonneg (sq_nonneg r) hH.le]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ hx.le)
    (by positivity : 0 ≤ (n:ℝ))) ?_
  unfold x at h₁
  linarith only [h₁]

theorem unique_depth {P : α → ℝ} (hp : ∀ x, 0 < P x) (hP : ∑ a, P a = 1)
    (hv : 0 < dispersion P) {a : α} (ha : UniqueExtreme P a) {c : ℝ} (hc : 1/2 ≤ c) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ {k w D : ℕ} (f : Bits k → Fin n → α),
      Function.Injective f → kl (out f) (joint P n) ≤ c*logb 2 n →
      ∀ (encode : α → Fin w → Bool), 0 < w → Function.Injective encode →
      Realized encode f D → logb 2 (logb 2 n) - C - logb 2 w ≤ D := by
  have hR := div_pos (entropy_pos hp hP hv) (info_positive hp hP hv a)
  let R := entropy P / info P a
  refine ⟨-logb 2 (R-R/2),?_⟩
  filter_upwards [unique_locality hp hP hv ha hc (half_pos hR),
    log_n_large.eventually (eventually_gt_atTop 0)] with n hn hx
  intro k w D f hf hk encode hw he hd
  rw [sub_neg_eq_add]
  exact lift_depth hw le_rfl (by unfold R; linarith) hx (hn f hf hk (realized_local he hd))

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
end
