import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.TwoLayer
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.PeelEngine

/-!
# One-Layer Majority Peeling

The identity (maj3-1layer) of Theorem 6 as a peeling rule: with input noise only, a majority gate
with three fresh parents is replaced by a single parent with weight `p₁ = ρ(1-ρ²)/2` each, or by the
whole triple with weight `t₁ = ρ⁶/(1-3p₁)`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-- Expected output spin of a majority-type gate with independent input flips and one output flip. -/
lemma ex_noisyOut1 {κ : Type*} [Fintype κ] [DecidableEq κ] (θ : κ → ℝ) (h0 : ∀ k, 0 ≤ θ k)
    (h1 : ∀ k, θ k ≤ 1) {φ : (Fin 3 → Bool) → Bool} {a : Fin 3 → Bool} {b : Bool}
    (h : ∀ u, φ u = xor (maj3Fn (fun j => xor (u j) (a j))) b) (e : Fin 3 → κ) (c₁ : κ)
    (hinj : Function.Injective e) (h₁ : ∀ k, e k ≠ c₁)
    {r r₁ : ℝ} (hr : ∀ k, 1 - 2 * θ (e k) = r) (hr₁ : 1 - 2 * θ c₁ = r₁)
    (y : Fin 3 → Bool) :
    ∑ ω, (prodBern θ h0 h1).pmf ω * sp (xor (φ (fun k => xor (y k) (ω (e k)))) (ω c₁)) =
      r₁ * (-sp b * ((r * (sp (xor (y 0) (a 0)) + sp (xor (y 1) (a 1)) + sp (xor (y 2) (a 2))) -
        r ^ 3 * (sp (xor (y 0) (a 0)) * sp (xor (y 1) (a 1)) * sp (xor (y 2) (a 2)))) / 2)) := by
  have e01 : e 0 ≠ e 1 := fun hh => absurd (hinj hh) (by decide)
  have e02 : e 0 ≠ e 2 := fun hh => absurd (hinj hh) (by decide)
  have e12 : e 1 ≠ e 2 := fun hh => absurd (hinj hh) (by decide)
  have hx : ∀ k (ω : κ → Bool), sp (xor (xor (y k) (ω (e k))) (a k)) = sp (xor (y k) (a k)) * nu (e k) ω := by
    intro k ω
    rw [Bool.xor_assoc, Bool.xor_comm (ω (e k)) (a k), ← Bool.xor_assoc, sp_xor_nu]
  have p1 : ∀ k, ∑ ω, (prodBern θ h0 h1).pmf ω * (nu c₁ ω * nu (e k) ω) = r₁ * r := by
    intro k
    have := ex_prod_nu θ h0 h1 {c₁, e k}
    rw [Finset.prod_insert (by simp [(h₁ k).symm]), Finset.prod_singleton, hr₁, hr] at this
    rw [← this]
    apply Finset.sum_congr rfl; intro ω _
    rw [Finset.prod_insert (by simp [(h₁ k).symm]), Finset.prod_singleton]
  have p3 : ∑ ω, (prodBern θ h0 h1).pmf ω * (nu c₁ ω * (nu (e 0) ω * nu (e 1) ω * nu (e 2) ω)) =
      r₁ * r ^ 3 := by
    have := ex_prod_nu θ h0 h1 {c₁, e 0, e 1, e 2}
    rw [Finset.prod_insert (by simp [(h₁ _).symm]),
      Finset.prod_insert (by simp [e01, e02]), Finset.prod_insert (by simp [e12]),
      Finset.prod_singleton, hr₁, hr, hr, hr] at this
    rw [show r₁ * r ^ 3 = r₁ * (r * (r * r)) by ring, ← this]
    apply Finset.sum_congr rfl; intro ω _
    rw [Finset.prod_insert (by simp [(h₁ _).symm]),
      Finset.prod_insert (by simp [e01, e02]), Finset.prod_insert (by simp [e12]),
      Finset.prod_singleton]; ring
  set t0 := sp (xor (y 0) (a 0))
  set t1 := sp (xor (y 1) (a 1))
  set t2 := sp (xor (y 2) (a 2))
  have hterm : ∀ ω, (prodBern θ h0 h1).pmf ω * sp (xor (φ (fun k => xor (y k) (ω (e k)))) (ω c₁)) =
      (-sp b / 2 * t0) * ((prodBern θ h0 h1).pmf ω * (nu c₁ ω * nu (e 0) ω)) +
      (-sp b / 2 * t1) * ((prodBern θ h0 h1).pmf ω * (nu c₁ ω * nu (e 1) ω)) +
      (-sp b / 2 * t2) * ((prodBern θ h0 h1).pmf ω * (nu c₁ ω * nu (e 2) ω)) -
      (-sp b / 2 * (t0 * t1 * t2)) * ((prodBern θ h0 h1).pmf ω *
        (nu c₁ ω * (nu (e 0) ω * nu (e 1) ω * nu (e 2) ω))) := by
    intro ω
    rw [sp_xor_nu, sp_isMaj h]
    simp only [hx]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, p1, p1, p1, p3]
  ring

/-- Subset attached to a one-layer branch: a single slot, or all slots. -/
def oneSupp : Option (Fin 3) → Finset (Fin 3)
  | some j => {j}
  | none => Finset.univ

/-- One-layer weights: `p₁` on each singleton and `t₁` on the triple. -/
def oneWt (p₁ t₁ : ℝ) : Option (Fin 3) → ℝ
  | some _ => p₁
  | none => t₁

/-- One-layer majority inequality with all three inputs fresh and `d₁ = 0`. -/
theorem maj_one_layer (s : NoiseSplit) (hd₁ : s.d₁ = 0) {φ : (Fin 3 → Bool) → Bool} (hφ : IsMaj φ)
    {p₁ t₁ : ℝ} (hp₁ : p₁ = (1 - 2 * s.d₂) * (1 - (1 - 2 * s.d₂) ^ 2) / 2)
    (ht₁ : t₁ = (1 - 2 * s.d₂) ^ 6 / (1 - 3 * p₁)) (hle : (1 - 2 * s.d₂) ^ 3 ≤ 1 - 3 * p₁) :
    FamilySdpi (effectiveGateChannel φ Finset.univ s.d₁ s.d₂ s.h10 s.h11' s.h20 s.h21')
      (oneWt p₁ t₁) (fun i => restrictTuple (U := fun _ : Fin 3 => Bool) (oneSupp i)) := by
  obtain ⟨a, b, hφ⟩ := hφ
  set ρ := 1 - 2 * s.d₂ with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ]; linarith [s.h21]
  have hρ1 : ρ ≤ 1 := by rw [hρ]; linarith [s.h20]
  have hp0 : 0 ≤ p₁ := by
    rw [hp₁]
    have : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0 hρ1
    have := mul_nonneg hρ0 (by linarith : 0 ≤ 1 - ρ ^ 2)
    linarith
  let p : Option (Fin 3) → ℝ := fun i => match i with | some _ => p₁ | none => ρ ^ 3
  let q : Option (Fin 3) → ℝ := fun i => match i with | some _ => p₁ | none => 1 - 3 * p₁
  let F : Option (Fin 3) → (Fin 3 → Bool) → Bool := fun i y => match i with
    | some j => xor (xor (y j) (a j)) b
    | none => φ y
  have h := familySdpi_of_mixture (effectiveGateChannel φ Finset.univ s.d₁ s.d₂ s.h10 s.h11' s.h20 s.h21')
    p q F (fun i => restrictTuple (U := fun _ : Fin 3 => Bool) (oneSupp i)) ?_ ?_ ?_ ?_ ?_
  · convert h using 1
    funext i
    rcases i with _ | j
    · simp only [oneWt, p, q, ht₁]; rw [← pow_mul]
    · simp only [oneWt, p, q]
      by_cases hz : p₁ = 0
      · simp [hz]
      · field_simp
  · intro i y y' hy
    rcases i with _ | j
    · have : y = y' := funext fun j => congrFun hy ⟨j, Finset.mem_univ j⟩
      rw [this]
    · have := congrFun hy ⟨j, Finset.mem_singleton_self j⟩
      simp only [restrictTuple] at this
      simp only [F, this]
  · intro i
    rcases i with _ | j
    · exact pow_nonneg hρ0 3
    · exact hp0
  · intro i
    rcases i with _ | j
    · exact hle
    · exact le_rfl
  · rw [Fintype.sum_option, Fin.sum_univ_three]; simp only [q]; ring
  · intro y
    unfold bias
    rw [effectiveGateChannel_eq_map, bias_map,
      ex_noisyOut1 (gateθ Finset.univ s.d₁ s.d₂) _ _ hφ some none (Option.some_injective _)
        (fun k => Option.some_ne_none k) (r := ρ) (r₁ := 1) (fun k => by simp [gateθ, hρ])
        (by simp [gateθ, hd₁]) y,
      Fintype.sum_option, Fin.sum_univ_three]
    simp only [p, F]
    rw [sp_isMaj hφ]
    simp only [sp_xor _ b]
    rw [hp₁]
    ring

/-! ## Replacement states -/

/-- The state in which `v ∈ A` is replaced by the gates `P`. -/
def brSt {n G : ℕ} (σ : FrontierState n G) (v : Fin G) (P : Finset (Fin G)) : FrontierState n G :=
  ⟨σ.A.erase v ∪ P, σ.B, σ.I⟩

lemma dropSt_eq_brSt {n G : ℕ} (σ : FrontierState n G) (v : Fin G) : dropSt σ v = brSt σ v ∅ := by
  unfold dropSt brSt; rw [Finset.union_empty]

lemma gateParentsOn_eq_image {n K G : ℕ} {C : BoolCircuit n K G} {v : Fin G} {u : Fin K → Fin G}
    {S : Finset (Fin K)} (hu : ∀ j ∈ S, pw C v j = gw (u j)) : gateParentsOn C v S = S.image u := by
  ext g
  rw [mem_gateParentsOn, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, h⟩; exact ⟨j, hj, gw_inj ((hu j hj).symm.trans h)⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, hu j hj⟩

lemma gateParentsOn_empty {n K G : ℕ} (C : BoolCircuit n K G) (v : Fin G) :
    gateParentsOn C v ∅ = ∅ :=
  Finset.eq_empty_of_forall_notMem (fun g hg => by
    obtain ⟨j, hj, -⟩ := mem_gateParentsOn.mp hg; exact absurd hj (Finset.notMem_empty j))

lemma primParentsOn_empty {n K G : ℕ} (C : BoolCircuit n K G) (v : Fin G) :
    primParentsOn C v ∅ = ∅ :=
  Finset.eq_empty_of_forall_notMem (fun g hg => by
    obtain ⟨j, hj, -⟩ := mem_primParentsOn.mp hg; exact absurd hj (Finset.notMem_empty j))

lemma freshSt_of_subset {n K G : ℕ} {C : BoolCircuit n K G} (σ : FrontierState n G) {v : Fin G}
    {u : Fin K → Fin G} {F S : Finset (Fin K)} (hS : S ⊆ F) (hu : ∀ j ∈ F, pw C v j = gw (u j)) :
    freshSt C σ v F S = brSt σ v (S.image u) := by
  unfold freshSt brSt
  rw [Finset.inter_eq_left.mpr hS, Finset.sdiff_eq_empty_iff_subset.mpr hS, gateParentsOn_empty,
    primParentsOn_empty, Finset.union_empty, Finset.union_empty,
    gateParentsOn_eq_image (fun j hj => hu j (hS hj))]

/-- **One-layer majority peeling on the circuit.** -/
theorem tM_maj_fresh {n G : ℕ} (s : NoiseSplit) (hd₁ : s.d₁ = 0) (C : BoolCircuit n 3 G)
    (x : Fin n → Bool) {σ : FrontierState n G} {v : Fin G} (hv : v ∈ σ.A) (hvB : v ∉ σ.B)
    (hmax : ∀ w ∈ σ.A ∪ σ.B, ¬ ProperAnc C v w) {u : Fin 3 → Fin G}
    (hF : FreshSlots C σ v Finset.univ u) (hM : IsMaj (C.gateFn v))
    {p₁ t₁ : ℝ} (hp₁ : p₁ = (1 - 2 * s.d₂) * (1 - (1 - 2 * s.d₂) ^ 2) / 2) (hp0 : 0 ≤ p₁)
    (ht0 : 0 ≤ t₁)
    (ht₁ : t₁ = (1 - 2 * s.d₂) ^ 6 / (1 - 3 * p₁)) (hle : (1 - 2 * s.d₂) ^ 3 ≤ 1 - 3 * p₁) :
    tM s C x σ ≤ (1 - 3 * p₁ - t₁) * tM s C x (brSt σ v ∅) +
      (p₁ * tM s C x (brSt σ v {u 0}) + p₁ * tM s C x (brSt σ v {u 1}) +
        p₁ * tM s C x (brSt σ v {u 2}) + t₁ * tM s C x (brSt σ v (Finset.univ.image u))) := by
  have hw : ∀ i, 0 ≤ oneWt p₁ t₁ i := by rintro (_ | j); exacts [ht0, hp0]
  have hsd := (maj_one_layer s hd₁ hM hp₁ ht₁ hle).collect
  have h := tM_fresh s C x hv hvB hmax Finset.univ ∅ u hF (fun _ _ => Finset.notMem_empty _)
    (fun j hj => absurd hj (Finset.notMem_empty j))
    (fun S => ∑ i, if oneSupp i = S then oneWt p₁ t₁ i else 0)
    (fun S => Finset.sum_nonneg fun i _ => by split_ifs; exacts [hw i, le_rfl])
    (fun c => by simpa only [Finset.notMem_empty, if_false] using hsd)
  have e1 := sum_collect (oneWt p₁ t₁) oneSupp (fun _ => (1 : ℝ))
  simp only [mul_one] at e1
  have hst : ∀ S : Finset (Fin 3), (⟨σ.A.erase v ∪ gateParentsOn C v (S ∩ Finset.univ),
      σ.B ∪ gateParentsOn C v (S \ Finset.univ), σ.I ∪ primParentsOn C v (S \ Finset.univ)⟩ :
        FrontierState n G) = brSt σ v (S.image u) :=
    fun S => freshSt_of_subset σ (Finset.subset_univ S) hF.wire
  simp_rw [hst] at h
  rw [e1, sum_collect (oneWt p₁ t₁) oneSupp (fun S => tM s C x (brSt σ v (S.image u))),
    Fintype.sum_option, Fintype.sum_option, Fin.sum_univ_three, Fin.sum_univ_three] at h
  simp only [oneWt, oneSupp, Finset.image_singleton] at h
  have e2 : (⟨σ.A.erase v, σ.B, σ.I⟩ : FrontierState n G) = brSt σ v ∅ := dropSt_eq_brSt σ v
  rw [e2] at h
  refine h.trans (le_of_eq ?_)
  ring

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
