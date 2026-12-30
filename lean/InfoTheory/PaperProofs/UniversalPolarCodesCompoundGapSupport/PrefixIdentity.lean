import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.NoiseEntropy
import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.FlagRigidity
import InfoTheory.Known.Entropy
import InfoTheory.Bridge.ContinuityAndShearer

/-!
# The prefix identity (eq. (prefix-identity))

For a channel presented by reliability labels and a kernel with inverse map
`K` (`u = x K`), let `C_k = {x : (x K)_{<k} = 0}`. This file proves

`H(X_{C_k} | Y) = ℓ H(W) - Σ_{i<k} H_i(W)` (up to the factor `ln 2` between
nats and bits), where the left side is the code entropy `condEnt` of the
code model. It also records the linear algebra of the prefix flag.
-/

open scoped BigOperators
open Real (negMulLog)

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
namespace PrefixIdentity

open InfoTheory.Solutions.PolarCodeScalingExponent InfoTheory.Bridge
open CodeModel Interp NoiseEntropy Classical

variable {ℓ : ℕ} {L : Type} [Fintype L]

/-- The reliability `1 - 2 q` of a label with crossover `q`. -/
noncomputable def relOf (R : ReliabilityLabels L) (l : L) : ℝ := 1 - 2 * R.crossover l

theorem relOf_ok (R : ReliabilityLabels L) : RelOK (relOf R) := fun l => by
  unfold relOf
  constructor <;> linarith [R.crossover_nonneg l, R.crossover_le_half l]

theorem lawOf_ok (R : ReliabilityLabels L) : LawOK R.law.pmf := ⟨R.law.nonneg, R.law.sum_one⟩

theorem noise_eq_bsw (R : ReliabilityLabels L) (l : L) (b : ZMod 2) :
    (R.noise l).pmf b = bsw (relOf R l) b := by
  rcases zmod2_cases b with rfl | rfl
  · rw [ReliabilityLabels.noise_zero]; simp [bsw, relOf, sgn_zero]; ring
  · rw [ReliabilityLabels.noise_one]; simp [bsw, relOf, sgn_one]

/-- An observation word from its labels and received bits. -/
def obs (ls : Fin ℓ → L) (y : Word ℓ) : Obs ℓ L := fun k => (ls k, y k)

theorem lik_obs (R : ReliabilityLabels L) (ls : Fin ℓ → L) (y x : Word ℓ) :
    lik (relOf R) ∅ (obs ls y) x = (R.physicalNoise ls).pmf (y + x) := by
  unfold lik ReliabilityLabels.physicalNoise piProdDist
  dsimp only
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [noise_eq_bsw]
  simp [rel, obs]

/-! ### Fibres of a surjective linear map -/

variable {B : Type} [AddCommGroup B] [Module (ZMod 2) B] [Fintype B]

/-- The mass of the fibre through `y` is the sum over the kernel coset. -/
theorem sum_fibre (π : Word ℓ →ₗ[ZMod 2] B) (φ : Word ℓ → ℝ) (y : Word ℓ) :
    (∑ z, if π z = π y then φ z else 0) = ∑ c : LinearMap.ker π, φ (y + c) := by
  have h : ∀ z : Word ℓ, (if z ∈ LinearMap.ker π then φ (y + z) else 0) =
      (fun z => if π z = π y then φ z else 0) ((Equiv.addLeft y) z) := by
    intro z
    simp only [Equiv.coe_addLeft, map_add, add_eq_left, LinearMap.mem_ker]
  rw [← Equiv.sum_comp (Equiv.addLeft y) (fun z => if π z = π y then φ z else 0),
    ← Finset.sum_congr rfl fun z _ => h z, ← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun z => by simp) fun z => φ (y + z))

/-- Averaging a function of a surjective linear image. -/
theorem sum_comp_surj (π : Word ℓ →ₗ[ZMod 2] B) (hπ : Function.Surjective π) (g : B → ℝ) :
    ∑ y, g (π y) = Fintype.card (LinearMap.ker π) * ∑ w, g w := by
  have h : ∀ y : Word ℓ, g (π y) = ∑ w, if π y = w then g w else 0 := fun y => by simp
  rw [Finset.sum_congr rfl fun y _ => h y, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  obtain ⟨y₀, rfl⟩ := hπ w
  have h2 := sum_fibre π (fun _ => g (π y₀)) y₀
  rw [h2]
  simp

theorem map_pmf (P : ProbDist (Word ℓ)) (π : Word ℓ →ₗ[ZMod 2] B) (y : Word ℓ) :
    (P.map π).pmf (π y) = ∑ c : LinearMap.ker π, P.pmf (y + c) := by
  classical
  rw [← sum_fibre]
  unfold ProbDist.map
  dsimp only

theorem entropy_mul_log {α : Type*} [Fintype α] (P : ProbDist α) :
    shannonEntropy P * Real.log 2 = ∑ a, negMulLog (P.pmf a) := by
  rw [Known.shannonEntropy_eq_sum_negMulLog, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']

/-- Entropy of the codeword for fixed labels:
`Σ_y cent(y) = (H(Z) - H(π Z)) ln 2` for the code `ker π`. -/
theorem sum_cent (R : ReliabilityLabels L) (ls : Fin ℓ → L) (π : Word ℓ →ₗ[ZMod 2] B)
    (hπ : Function.Surjective π) :
    ∑ y, cent (relOf R) (LinearMap.ker π) (obs ls y) =
      (shannonEntropy (R.physicalNoise ls) - shannonEntropy ((R.physicalNoise ls).map π)) *
        Real.log 2 := by
  classical
  set P := R.physicalNoise ls
  have hcard : (0 : ℝ) < Fintype.card (LinearMap.ker π) := card_code_pos _
  rw [sub_mul, entropy_mul_log, entropy_mul_log]
  unfold cent mass
  simp_rw [lik_obs]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  have h1 : ∑ y : Word ℓ, ∑ c : LinearMap.ker π, negMulLog (P.pmf (y + c)) =
      Fintype.card (LinearMap.ker π) * ∑ y, negMulLog (P.pmf y) := by
    rw [Finset.sum_comm]
    have : ∀ c : LinearMap.ker π, ∑ y : Word ℓ, negMulLog (P.pmf (y + c)) =
        ∑ y, negMulLog (P.pmf y) := fun c =>
      Equiv.sum_comp (Equiv.addRight (c : Word ℓ)) fun y => negMulLog (P.pmf y)
    simp [this]
  have h2 : ∑ y : Word ℓ, negMulLog (∑ c : LinearMap.ker π, P.pmf (y + c)) =
      Fintype.card (LinearMap.ker π) * ∑ w, negMulLog ((P.map π).pmf w) := by
    rw [← sum_comp_surj π hπ]
    exact Finset.sum_congr rfl fun y _ => by rw [map_pmf]
  rw [h1, h2]
  field_simp

/-- Splitting observation words into labels and received bits. -/
def obsEquiv : ((Fin ℓ → L) × Word ℓ) ≃ Obs ℓ L where
  toFun z := obs z.1 z.2
  invFun ω := (fun k => (ω k).1, fun k => (ω k).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Prefix identity, coset form.** For a surjective linear map `π`, the code
`ker π` has `H(X | Y) = ℓ H(W) - H(π Z | labels)` (left side in nats). -/
theorem condEnt_ker (R : ReliabilityLabels L) (π : Word ℓ →ₗ[ZMod 2] B)
    (hπ : Function.Surjective π) :
    condEnt R.law.pmf (relOf R) (LinearMap.ker π) =
      (ℓ * R.channel.entropy - Hc R π) * Real.log 2 := by
  classical
  unfold condEnt
  rw [← (obsEquiv (ℓ := ℓ) (L := L)).sum_comp, Fintype.sum_prod_type]
  have h : ∀ ls : Fin ℓ → L, ∑ y : Word ℓ, lw R.law.pmf (obsEquiv (ls, y)) *
      cent (relOf R) (LinearMap.ker π) (obsEquiv (ls, y)) =
      (R.labelWordLaw ℓ).pmf ls * (shannonEntropy (R.physicalNoise ls) -
        shannonEntropy ((R.physicalNoise ls).map π)) * Real.log 2 := by
    intro ls
    rw [mul_assoc, ← sum_cent R ls π hπ, Finset.mul_sum]
    rfl
  rw [Finset.sum_congr rfl fun ls _ => h ls, ← Finset.sum_mul]
  congr 1
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Hc_id]
  congr 1
  unfold Hc
  refine Finset.sum_congr rfl fun ls _ => ?_
  congr 1
  exact (InfoTheory.Bridge.shannonEntropy_map_injective _ Function.injective_id).symm

/-! ### The prefix flag of a kernel -/

/-- The prefix code `C_k = {x : (x K)_i = 0 for i < k}`. -/
def prefixCode (K : Fin ℓ → Fin ℓ → ZMod 2) (k : ℕ) : Submodule (ZMod 2) (Word ℓ) where
  carrier := {x | ∀ a : Fin ℓ, a.val < k → kernelWord K x a = 0}
  zero_mem' := fun a _ => by simp [kernelWord]
  add_mem' := fun {x y} hx hy a ha => by
    rw [kernelWord_additive, Pi.add_apply, hx a ha, hy a ha, add_zero]
  smul_mem' := fun c x hx a ha => by
    have := hx a ha
    unfold kernelWord at this ⊢
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, this, mul_zero]

theorem mem_prefixCode {K : Fin ℓ → Fin ℓ → ZMod 2} {k : ℕ} {x : Word ℓ} :
    x ∈ prefixCode K k ↔ ∀ a : Fin ℓ, a.val < k → kernelWord K x a = 0 := Iff.rfl

/-- The prefix map `x ↦ (x K)_{<k}`. -/
def prefixMap (K : Fin ℓ → Fin ℓ → ZMod 2) {k : ℕ} (hk : k ≤ ℓ) :
    Word ℓ →ₗ[ZMod 2] (Fin k → ZMod 2) where
  toFun z := restrictWord hk (kernelWord K z)
  map_add' x y := by rw [kernelWord_additive]; rfl
  map_smul' c x := by
    funext i
    simp only [restrictWord, kernelWord, Pi.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, RingHom.id_apply]

theorem ker_prefixMap (K : Fin ℓ → Fin ℓ → ZMod 2) {k : ℕ} (hk : k ≤ ℓ) :
    LinearMap.ker (prefixMap K hk) = prefixCode K k := by
  ext x
  rw [LinearMap.mem_ker, mem_prefixCode]
  constructor
  · intro h a ha; exact congrFun h ⟨a, ha⟩
  · intro h; funext i; exact h (Fin.castLE hk i) i.2

theorem prefixMap_surjective {G K : Fin ℓ → Fin ℓ → ZMod 2}
    (hK : Function.LeftInverse (kernelWord K) (kernelWord G)) {k : ℕ} (hk : k ≤ ℓ) :
    Function.Surjective (prefixMap K hk) := by
  intro w
  let v : Word ℓ := fun a => if h : a.val < k then w ⟨a, h⟩ else 0
  refine ⟨kernelWord G v, ?_⟩
  change restrictWord hk (kernelWord K (kernelWord G v)) = w
  rw [hK v]
  funext i
  simp [restrictWord, v]

/-- **Prefix identity.** `H(X_{C_k} | Y) = ℓ H(W) - Σ_{i<k} H_i(W)`, with the
left side in nats and the first-level entropies `H_i(W)` in bits. -/
theorem condEnt_prefixCode (R : ReliabilityLabels L) {G K : Fin ℓ → Fin ℓ → ZMod 2}
    (hK : Function.LeftInverse (kernelWord K) (kernelWord G)) {k : ℕ} (hk : k ≤ ℓ) :
    condEnt R.law.pmf (relOf R) (prefixCode K k) =
      (ℓ * R.channel.entropy - ∑ a : Fin k, (R.channel.child G (Fin.castLE hk a)).entropy) *
        Real.log 2 := by
  rw [← ker_prefixMap K hk, condEnt_ker R _ (prefixMap_surjective hK hk),
    ← ReliabilityLabels.labelPrefixEntropy_eq_child_sum R G K hK hk, labelPrefixEntropy_eq_Hc]
  rfl

theorem prefixCode_zero (K : Fin ℓ → Fin ℓ → ZMod 2) : prefixCode K 0 = ⊤ :=
  eq_top_iff.mpr fun _ _ _ ha => absurd ha (Nat.not_lt_zero _)

theorem prefixCode_le (K : Fin ℓ → Fin ℓ → ZMod 2) (k : ℕ) : prefixCode K (k + 1) ≤ prefixCode K k :=
  fun _ hx a ha => hx a (by omega)

theorem finrank_prefixCode {G K : Fin ℓ → Fin ℓ → ZMod 2}
    (hK : Function.LeftInverse (kernelWord K) (kernelWord G)) {k : ℕ} (hk : k ≤ ℓ) :
    Module.finrank (ZMod 2) (prefixCode K k) = ℓ - k := by
  have h := LinearMap.finrank_range_add_finrank_ker (prefixMap K hk)
  rw [LinearMap.range_eq_top.mpr (prefixMap_surjective hK hk), ker_prefixMap, finrank_top,
    Module.finrank_fin_fun, Module.finrank_fin_fun] at h
  omega

/-! ### Trivial flags -/

/-- For a coordinate code, the prefix entropy is `|S|` times the channel entropy. -/
theorem prefix_sum_of_isCoord (R : ReliabilityLabels L) {G K : Fin ℓ → Fin ℓ → ZMod 2}
    (hK : Function.LeftInverse (kernelWord K) (kernelWord G)) {k : ℕ} (hk : k ≤ ℓ)
    {S : Finset (Fin ℓ)} (hS : ∀ x, x ∈ prefixCode K k ↔ ∀ i ∈ S, x i = 0) :
    ∑ a : Fin k, (R.channel.child G (Fin.castLE hk a)).entropy = S.card * R.channel.entropy := by
  rw [← ReliabilityLabels.labelPrefixEntropy_eq_child_sum R G K hK hk, labelPrefixEntropy_eq_Hc,
    ← Hc_res]
  refine Hc_congr R fun a a' => ?_
  have h1 : restrictWord hk (kernelWord K a) = restrictWord hk (kernelWord K a') ↔
      a - a' ∈ LinearMap.ker (prefixMap K hk) := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; rfl
  rw [h1, ker_prefixMap, hS, res_eq_iff]
  simp only [Pi.sub_apply, sub_eq_zero]

/-- The number of fixed coordinates of a coordinate prefix code is `k`. -/
theorem card_of_isCoord {G K : Fin ℓ → Fin ℓ → ZMod 2}
    (hK : Function.LeftInverse (kernelWord K) (kernelWord G)) {k : ℕ} (hk : k ≤ ℓ)
    {S : Finset (Fin ℓ)} (hS : ∀ x, x ∈ prefixCode K k ↔ ∀ i ∈ S, x i = 0) : S.card = k := by
  -- evaluate at the useless channel, where every synthetic channel is useless
  let U : ReliabilityLabels Unit :=
    { law := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
      crossover := fun _ => 1 / 2
      crossover_nonneg := fun _ => by norm_num
      crossover_le_half := fun _ => le_rfl }
  have hU : U.channel.entropy = 1 := by
    rw [ReliabilityLabels.entropy_channel]
    have h12 : binaryEntropy (1 / 2) = 1 := by
      rw [Known.binaryEntropy_eq_binEntropy (by norm_num) (by norm_num), one_div,
        Real.binEntropy_two_inv, div_self (Real.log_pos (by norm_num)).ne']
    rw [one_div] at h12
    simp [U, h12]
  have hall : ∑ a, (U.channel.child G a).entropy = ℓ := by
    rw [FiniteBMS.child_entropy_sum G K hK, hU, mul_one]
  have hone : ∀ a, (U.channel.child G a).entropy = 1 := by
    have h0 : ∑ a, (1 - (U.channel.child G a).entropy) = 0 := by
      rw [Finset.sum_sub_distrib, hall]; simp
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      sub_nonneg.mpr (FiniteBMS.entropy_mem_Icc (U.channel.child G a)).2).1 h0
    intro a
    linarith [h1 a (Finset.mem_univ a)]
  have h := prefix_sum_of_isCoord U hK hk hS
  rw [hU] at h
  simp only [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h.symm

/-- **Trivial flag.** If every prefix code is a coordinate subspace, every
first-level synthetic channel has the entropy of the channel itself. -/
theorem child_entropy_of_trivial (R : ReliabilityLabels L) {G K : Fin ℓ → Fin ℓ → ZMod 2}
    (hK : Function.LeftInverse (kernelWord K) (kernelWord G))
    (ht : ∀ k ≤ ℓ, FlagRigidity.IsCoord (prefixCode K k)) (a : Fin ℓ) :
    (R.channel.child G a).entropy = R.channel.entropy := by
  obtain ⟨S, hS⟩ := ht a.val a.isLt.le
  obtain ⟨S', hS'⟩ := ht (a.val + 1) a.isLt
  have h := prefix_sum_of_isCoord R hK a.isLt.le hS
  have h' := prefix_sum_of_isCoord R hK (k := a.val + 1) a.isLt hS'
  rw [card_of_isCoord hK a.isLt.le hS] at h
  rw [card_of_isCoord hK (k := a.val + 1) a.isLt hS', Fin.sum_univ_castSucc] at h'
  have e1 : ∑ i : Fin a.val, (R.channel.child G (Fin.castLE a.isLt i.castSucc)).entropy =
      ∑ i : Fin a.val, (R.channel.child G (Fin.castLE a.isLt.le i)).entropy :=
    Finset.sum_congr rfl fun i _ => rfl
  have e2 : Fin.castLE a.isLt (Fin.last a.val) = a := Fin.ext rfl
  rw [e1, h, e2] at h'
  push_cast at h'
  linarith

end PrefixIdentity
end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
