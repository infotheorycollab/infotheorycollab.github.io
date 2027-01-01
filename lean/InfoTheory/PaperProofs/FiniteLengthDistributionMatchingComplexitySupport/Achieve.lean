module

public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Geometry
public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Frontier

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.FP.Shell
open Real Finset Filter Topology
open InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite

variable {M n : ℕ}

def radiusFactor (M : ℕ) (K : ℝ) := 3 + 2*M*(1+K)
def overhead (M : ℕ) (K p g : ℝ) :=
  g + M*(1+(radiusFactor M K)^2/p)/log 2 + 0.37*(M-1:ℕ)

theorem side_length {L : ℕ} (hn : 4 ≤ n) (hL : L = 2^⌊logb 2 n/2⌋₊)
    {K : ℝ} (hk : 0 ≤ K) :
    (L+1:ℝ)+M*(L+1:ℝ)*(1+K)+1 ≤ radiusFactor M K * √n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h₀ : (0:ℝ) ≤ logb 2 n := logb_nonneg (by norm_num) hn'
  have h : (L:ℝ) ≤ √n := by
    rw [hL,Nat.cast_pow,Nat.cast_ofNat,← rpow_natCast]
    apply le_trans (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (Nat.floor_le (by positivity : 0 ≤ logb 2 n / 2)))
    rw [div_eq_mul_one_div,rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      rpow_logb (by norm_num) (by norm_num) (by positivity),sqrt_eq_rpow]
  have h₁ : (L+1:ℝ) ≤ 2*√n := by linarith [one_le_sqrt.mpr hn']
  unfold radiusFactor
  linarith only [h₁,one_le_sqrt.mpr hn',
    mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ M*(1+K))]

theorem center_cost {P Q : Fin M → ℝ} (hp : ∀ i, 0 < P i) (hq : ∀ i, 0 < Q i) :
    ∑ i, Q i * info P i = entropy Q + kl Q P := by
  rw [entropy,kl,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [logb_div (hq i).ne' (hp i).ne']
  unfold info
  ring

theorem log_payload {P Q : Fin M → ℝ} {a b : Fin M} {p K : ℝ}
    {w : Fin M → ℕ} (hn : 0 < n) (h : ∑ i, w i = n) (hw : ∀ i, 0 < w i)
    (hp : 0 < p) (hq : ∀ i, p ≤ Q i) (hs : ∑ i, Q i = 1)
    (hd : ∀ i, |(w i:ℝ)-n*Q i| ≤ radiusFactor M K * √n)
    {r s : ℝ} (hr : |r| ≤ 1) (hY : ∀ i, info Q i = r*info P i+s)
    (he : |∑ i, (w i:ℝ)*info P i - n*∑ i, Q i*info P i| ≤ |info P a-info P b|) :
    n*entropy Q - ((M:ℝ)-1)/2*logb 2 n - overhead M K p |info P a-info P b| ≤
      logb 2 (multinomial (List.ofFn w))-0.37*(M-1:ℕ) := by
  have hd' (i) : ((w i:ℝ)-n*Q i)^2 ≤ n*(radiusFactor M K)^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
    rwa [sq_abs,mul_pow,sq_sqrt (by positivity),mul_comm ((radiusFactor M K)^2)] at hh
  have hh := shell_log hn h hw hp hq hs hd'
  have hl := shell_bound hr hY h hs he
  unfold overhead
  linarith only [hh,hl]

theorem shell_kl {P Q : Fin M → ℝ} (hp : ∀ i, 0 < P i) (hq : ∀ i, 0 < Q i)
    {k : ℕ} {f : Bits k → Fin n → Fin M} (hf : Function.Injective f)
    {g : ℝ} (he : ∀ u, |total (info P) n (f u) - n*∑ i, Q i*info P i| ≤ g) :
    kl (out f) (joint P n) ≤ n*kl Q P + (n*entropy Q-k) + g := by
  have hh : avg (fun u => total (info P) n (f u)) ≤ n*(entropy Q + kl Q P) + g := by
    apply le_trans _ (avg_const k _).le
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro u _
    have h := (abs_le.mp (he u)).2
    rw [center_cost hp hq] at h
    linarith
  rw [kl_identity hp hf]
  linarith

theorem bit_accounting {k ℓ : ℕ} {A H L : ℝ} (hm : 2 ≤ M) (hl : 0 ≤ L)
    (hℓ : ℓ = ⌊L/2⌋₊) (hh : 0 ≤ H-((M:ℝ)-1)/2*L-A)
    (hk : k = ⌊H-((M:ℝ)-1)/2*L-A⌋₊) :
    H-L/2-(A+M) ≤ (((M-2)*ℓ+k:ℕ):ℝ) ∧ (((M-2)*ℓ+k:ℕ):ℝ) ≤ H-L/2-A := by
  have hl' : (ℓ:ℝ) ≤ L/2 := hℓ ▸ Nat.floor_le (by positivity)
  have hu : L/2 < (ℓ:ℝ)+1 := hℓ ▸ Nat.lt_floor_add_one _
  have hk' : (k:ℝ) ≤ H-((M:ℝ)-1)/2*L-A := hk ▸ Nat.floor_le hh
  have hk'' : H-((M:ℝ)-1)/2*L-A < (k:ℝ)+1 := hk ▸ Nat.lt_floor_add_one _
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hm,Nat.cast_ofNat]
  have hm' : (0:ℝ) ≤ M-2 := sub_nonneg.mpr (by exact_mod_cast hm)
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hl' hm',
    mul_le_mul_of_nonneg_left hu.le hm',hk',hk'']

theorem finite_box {P Q : Fin M → ℝ} (hp : ∀ i, 0 < P i) (hs : ∑ i, Q i = 1)
    {p : ℝ} (hp' : 0 < p) (hq : ∀ i, p ≤ Q i)
    (hm : 2 ≤ M) (hn : 4 ≤ n) {a b : Fin M} (hy : info P a ≠ info P b)
    {K : ℝ} (hk : 0 ≤ K) (hY : ∀ i ∈ free a b, |info P i-info P b| ≤ K*|info P a-info P b|)
    {r s : ℝ} (hr : |r| ≤ 1) (hQ : ∀ i, info Q i = r*info P i+s)
    (hd : radiusFactor M K*√n < n*p)
    (hh : 0 ≤ n*entropy Q-((M:ℝ)-1)/2*logb 2 n-overhead M K p |info P a-info P b|) :
    let A := overhead M K p |info P a-info P b|
    ∃ (k : ℕ) (f : Bits k → Fin n → Fin M), Function.Injective f ∧
      n*entropy Q-logb 2 n/2-(A+M) ≤ k ∧ (k:ℝ) ≤ n*entropy Q-logb 2 n/2-A ∧
      kl (out f) (joint P n) ≤ n*kl Q P+logb 2 n/2+(A+M+|info P a-info P b|) := by
  let A := overhead M K p |info P a-info P b|
  let ℓ := ⌊logb 2 n/2⌋₊
  let L := 2^ℓ
  let w := fun z : Index a b L => composition n (info P) Q z
  let k := ⌊n*entropy Q-((M:ℝ)-1)/2*logb 2 n-A⌋₊
  have hL := side_length (M:=M) hn (L:=L) rfl hk
  have h₀ (i) := hL.trans_lt (hd.trans_le (mul_le_mul_of_nonneg_left (hq i) (by positivity)))
  have hw (z : Index a b L) := composition_spec hy hs hk hY h₀ z
  have hi : Function.Injective w := composition_inj fun i => by
    linarith [h₀ i,show 0 ≤ M*(L+1:ℝ)*(1+K) by positivity]
  have ht (z : Index a b L) :
      (k:ℝ) ≤ logb 2 (multinomial (List.ofFn (w z)))-0.37*(M-1:ℕ) := by
    apply le_trans (Nat.floor_le hh)
    exact log_payload (by omega) (hw z).1 (fun i => ((hw z).2.1 i).1) hp' hq hs
      (fun i => ((hw z).2.1 i).2.trans hL) hr hQ (hw z).2.2
  obtain ⟨f,hf,he⟩ := stage_map w (index_card (fun h => hy (congrArg (info P) h)) ℓ)
    hi (fun z => (hw z).1) hn (by omega) (fun z i => ((hw z).2.1 i).1) ht
  have h₁ := bit_accounting hm
    (logb_nonneg (by norm_num : (1:ℝ)<2) (by exact_mod_cast (by omega : 1≤n))) rfl hh rfl
  have h₂ := shell_kl hp (fun i => hp'.trans_le (hq i)) hf (g := |info P a-info P b|) (by
    intro u
    obtain ⟨z,hz⟩ := he u
    rw [weighted_sum _ hz]
    exact (hw z).2.2)
  refine ⟨_,f,hf,h₁.1,h₁.2,?_⟩
  linarith only [h₁.1,h₂]


/-- Uniform version of the finite construction for every nearby center with
affine self-information. All constants are independent of Q and n. -/
theorem uniform_box {P : Fin M → ℝ} (hp : ∀ i, 0 < P i) (hs : ∑ i, P i = 1)
    (hv : 0 < dispersion P) {p : ℝ} (hp' : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ Q : Fin M → ℝ, (∑ i, Q i = 1) → (∀ i, p ≤ Q i) → entropy P/2 ≤ entropy Q →
      ∀ r s : ℝ, |r| ≤ 1 → (∀ i, info Q i = r*info P i+s) →
      ∃ (k : ℕ) (f : Bits k → Fin n → Fin M), Function.Injective f ∧
        n*entropy Q-logb 2 n/2-C ≤ k ∧ (k:ℝ) ≤ n*entropy Q-logb 2 n/2+C ∧
        kl (out f) (joint P n) ≤ n*kl Q P+logb 2 n/2+C := by
  obtain ⟨a,b,hy⟩ := spread hs hv
  have hab : a ≠ b := fun h => hy (congrArg (info P) h)
  have hm : 2 ≤ M := by
    have hh := card_le_univ ({a,b} : Finset (Fin M))
    simpa [hab] using hh
  let g := |info P a-info P b|
  have hg : 0 < g := abs_pos.mpr (sub_ne_zero.mpr hy)
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun i => |info P i-info P b|/g) ⟨a,mem_univ a⟩
  let K := |info P i-info P b|/g
  have hk : 0 ≤ K := by unfold K; positivity
  have hY (j) (_ : j ∈ free a b) : |info P j-info P b| ≤ K*g :=
    (div_le_iff₀ hg).mp (hi j (mem_univ _))
  let A := overhead M K p g
  let C := A+M+g
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have ha : 0 ≤ A := by unfold A overhead; positivity
  have hH := entropy_pos hp hs hv
  have hm' : (0:ℝ) < M-1 := by
    have h' : (2:ℝ) ≤ M := by exact_mod_cast hm
    linarith
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [eventually_ge_atTop 4,
    (tendsto_sqrt_atTop.comp ht).eventually (eventually_gt_atTop (radiusFactor M K / p)),
    ht.eventually (small_logb (by positivity : 0 < entropy P/2)
      (by positivity : 0 < ((M:ℝ)-1)/2) A)] with n hn hrad hlog
  intro Q hQ hq hq' r s hr hY'
  have hd : radiusFactor M K*√n < n*p := by
    have hl := (div_lt_iff₀ hp').mp (show radiusFactor M K / p < √(n:ℝ) from hrad)
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right hl (by positivity : 0 < √(n:ℝ)))
    rw [mul_right_comm,←sq,sq_sqrt (by positivity)]
  have h₀ : 0 ≤ n*entropy Q-((M:ℝ)-1)/2*logb 2 n-A := by
    linarith only [hlog,mul_le_mul_of_nonneg_left hq' (show 0 ≤ (n:ℝ) by positivity)]
  obtain ⟨k,f,hf,h₁,h₃,h₄⟩ := finite_box hp hQ hp' hq hm hn hy hk hY hr hY' hd h₀
  refine ⟨k,f,hf,?_,?_,h₄⟩
  · unfold C
    change n*entropy Q-logb 2 n/2-(A+M) ≤ (k:ℝ) at h₁
    linarith
  unfold C
  change (k:ℝ) ≤ n*entropy Q-logb 2 n/2-A at h₃
  linarith [Nat.cast_nonneg (α := ℝ) M]

theorem probability_floor {P : Fin M → ℝ} (hp : ∀ i, 0 < P i) (hs : ∑ i, P i = 1)
    (hv : 0 < dispersion P) :
    ∃ p : ℝ, 0 < p ∧ (∀ i, p ≤ P i) ∧ ∀ᶠ δ in 𝓝 (0:ℝ),
      (∀ i, p ≤ Frontier.Q P δ i) ∧ entropy P/2 ≤ entropy (Frontier.Q P δ) ∧ δ ≤ 1 := by
  obtain ⟨a,_,_⟩ := spread hs hv
  obtain ⟨i,_,hi⟩ := univ.exists_min_image P ⟨a,mem_univ _⟩
  have h (j) : P i/2 < P j := (half_lt_self (hp i)).trans_le (hi j (mem_univ _))
  have hH : Tendsto (fun δ => entropy (Frontier.Q P δ)) (𝓝 0) (𝓝 (entropy P)) := by
    unfold entropy
    apply tendsto_finsetSum
    intro j _
    exact (Frontier.Q_limit hs j).mul ((Frontier.Q_limit hs j).logb (hp j).ne').neg
  have he : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ j, P i/2 < Frontier.Q P δ j :=
    eventually_all.mpr (fun j => (Frontier.Q_limit hs j).eventually (lt_mem_nhds (h j)))
  refine ⟨P i/2,half_pos (hp i),fun j => (h j).le,?_⟩
  filter_upwards [he,hH.eventually (lt_mem_nhds (half_lt_self (entropy_pos hp hs hv))),
    gt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with δ hδ hh hd
  exact ⟨fun i => (hδ i).le,hh.le,hd.le⟩

/-- Both first-order offsets in the fixed-law shell construction, plus
the matching injective lower bound on unnormalized divergence. -/
theorem fixed_center {P : Fin M → ℝ} (hp : ∀ i, 0 < P i) (hs : ∑ i, P i = 1)
    (hv : 0 < dispersion P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (k : ℕ) (f : Bits k → Fin n → Fin M), Function.Injective f ∧
        |(k:ℝ)-(n*entropy P-logb 2 n/2)| ≤ C ∧
        |kl (out f) (joint P n)-logb 2 n/2| ≤ C := by
  obtain ⟨a,b,hy⟩ := spread hs hv
  obtain ⟨p,hp',hh,_⟩ := probability_floor hp hs hv
  obtain ⟨C,hc,he⟩ := uniform_box hp hs hv hp'
  let B := 4 * Frontier.smoothing P a b
  refine ⟨max C B,le_max_of_le_left hc,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with n hn hn'
  obtain ⟨k,f,hf,h₁,h₂,h₃⟩ := hn P hs hh (by linarith [entropy_pos hp hs hv]) 1 0
    (by norm_num) (fun i => by ring)
  have h₀ : kl P P = 0 := by
    unfold kl
    simp [div_self (hp _).ne']
  rw [h₀,mul_zero,zero_add] at h₃
  have h₄ : logb 2 n/2-B ≤ kl (out f) (joint P n) := Frontier.kl_floor hp hs hy hn' hf
  refine ⟨k,f,hf,abs_le.mpr ?_,abs_le.mpr ?_⟩ <;>
    constructor <;> linarith only [h₁,h₂,h₃,h₄,le_max_left C B,le_max_right C B]

/-- The sharp excess-rate coefficient with the O(1/sqrt(n log n))
remainder. This is a finite-code achievability result with no circuit claim. -/
theorem tilted_matcher {P : Fin M → ℝ} (hp : ∀ i, 0 < P i) (hs : ∑ i, P i = 1)
    (hv : 0 < dispersion P) {c : ℝ} (hc : 1/2 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (k : ℕ) (f : Bits k → Fin n → Fin M), Function.Injective f ∧
      kl (out f) (joint P n) ≤ c*logb 2 n ∧
      entropy P+√(2*log 2*dispersion P*(c-1/2))*√(logb 2 n/n)-K/√(n*logb 2 n) ≤ k/(n:ℝ) := by
  obtain ⟨p,hp',_,hg⟩ := probability_floor hp hs hv
  obtain ⟨C,hC,he⟩ := uniform_box hp hs hv hp'
  obtain ⟨K,hK,ht⟩ := Frontier.tilted_center hp hs hv hc hC _ hg
  refine ⟨K,hK,?_⟩
  filter_upwards [he,ht,eventually_gt_atTop 0] with n hn h hn'
  obtain ⟨δ,hd,⟨hq,hH,h₁⟩,h₂,h₃⟩ := h
  have hq' := Frontier.Q_sum hp hs δ
  obtain ⟨k,f,hf,h₄,_,h₅⟩ := hn _ hq' hq hH _ _
    (show |1-δ| ≤ 1 from abs_le.mpr ⟨by linarith,by linarith⟩) (Frontier.Q_info hp hs δ)
  refine ⟨k,f,hf,h₅.trans h₂,h₃.trans ?_⟩
  rw [le_div_iff₀ (by positivity)]
  field_simp
  linarith only [h₄]

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.FP.Shell
end
