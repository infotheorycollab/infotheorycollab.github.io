import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.PeelEngine

/-!
# Transport of Local Certificates Along Gate Symmetries

`FamilySdpi.transfer` transports a channel inequality along an input relabelling and an output
postprocessing, and `LocalCert.npn` applies it to permutations and negations of gate inputs and
negation of the gate output.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

lemma FamilySdpi.transfer {𝒴 𝒴' 𝒱 𝒱' ι ι' : Type*} [Fintype 𝒴] [Fintype 𝒴'] [Fintype 𝒱]
    [Fintype 𝒱'] [Fintype ι] [Fintype ι'] {𝒲 : ι → Type*} [∀ k, Fintype (𝒲 k)]
    {𝒲' : ι' → Type*} [∀ k, Fintype (𝒲' k)] {T : Channel 𝒴 𝒱} {T' : Channel 𝒴' 𝒱'}
    {α : ι → ℝ} {f : (k : ι) → 𝒴 → 𝒲 k} (H : FamilySdpi T α f) (hα0 : ∀ k, 0 ≤ α k)
    (g : 𝒴' → 𝒴) (h : 𝒱 → 𝒱') (hT : ∀ y, T' y = (T (g y)).map h) (e : ι' ≃ ι)
    {f' : (k : ι') → 𝒴' → 𝒲' k}
    (hf : ∀ k y y', f' k y = f' k y' → f (e k) (g y) = f (e k) (g y')) :
    FamilySdpi T' (fun k => α (e k)) f' := by
  classical
  intro X _ Q
  have hjoint : jointWithChannel Q T' =
      (jointWithChannel (Q.map (fun xy => (xy.1, g xy.2))) T).map (fun xv => (xv.1, h xv.2)) := by
    apply probDist_ext; rintro ⟨x, v'⟩
    rw [map_pmf]
    simp only [jointWithChannel, hT, map_pmf]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · have h1 : ∀ v : 𝒱, (if ((x, h v) : X × 𝒱') = (x, v') then
          ∑ y, (∑ a : X × 𝒴', if (a.1, g a.2) = (x, y) then Q.pmf a else 0) * (T y).pmf v else 0) =
          ∑ y', Q.pmf (x, y') * (if h v = v' then (T (g y')).pmf v else 0) := by
        intro v
        by_cases hv : h v = v'
        · simp only [hv, ↓reduceIte]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_eq_single x]
          · apply Finset.sum_congr rfl; intro y' _
            rw [Finset.sum_eq_single (g y')] <;> simp
            intro b hb hb'; exact absurd hb'.symm hb
          · intro b _ hb
            apply Finset.sum_eq_zero; intro y' _
            apply Finset.sum_eq_zero; intro y _
            simp [hb]
          · intro hx; exact absurd (Finset.mem_univ _) hx
        · simp [hv]
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y' _
      rw [Finset.mul_sum]
    · intro b _ hb
      apply Finset.sum_eq_zero; intro v _
      simp [hb]
    · intro hx; exact absurd (Finset.mem_univ _) hx
  have key : ∀ Q' : ProbDist (X × 𝒴),
      miNats ((jointWithChannel Q' T).map (fun xv => (xv.1, h xv.2))) ≤
        ∑ k, α k * miNats (Q'.map (fun xy => (xy.1, f k xy.2))) := by
    intro Q'
    refine le_trans ?_ (H X Q')
    have h1 : miRV (jointWithChannel Q' T) Prod.fst (fun xv => h xv.2) ≤
        miRV (jointWithChannel Q' T) Prod.fst Prod.snd :=
      miRV_mono _ _ (fun ω ω' hω => congrArg h hω)
    have hid : (jointWithChannel Q' T).map (fun xv => (xv.1, xv.2)) = jointWithChannel Q' T := by
      apply probDist_ext; intro b; rw [map_pmf]; simp
    unfold miRV at h1
    rwa [hid] at h1
  rw [hjoint]
  refine (key _).trans ?_
  rw [← e.sum_comp]
  apply Finset.sum_le_sum; intro k _
  apply mul_le_mul_of_nonneg_left _ (hα0 _)
  rw [map_map]
  exact miRV_mono Q Prod.fst (Z := fun xy => f (e k) (g xy.2)) (Z' := fun xy => f' k xy.2)
    (fun ω ω' hω => hf k _ _ hω)

/-- The gate obtained from `φ` by permuting inputs, negating inputs and negating the output. -/
def npnGate {K : ℕ} (φ : (Fin K → Bool) → Bool) (σ : Equiv.Perm (Fin K)) (a : Fin K → Bool)
    (b : Bool) : (Fin K → Bool) → Bool :=
  fun u => xor (φ (fun j => xor (u (σ j)) (a j))) b

lemma effectiveGateChannel_npn {K : ℕ} (φ : (Fin K → Bool) → Bool) (σ : Equiv.Perm (Fin K))
    (a : Fin K → Bool) (b : Bool) (F : Finset (Fin K)) {d₁ d₂ : ℝ} (h10 : 0 ≤ d₁) (h11 : d₁ ≤ 1)
    (h20 : 0 ≤ d₂) (h21 : d₂ ≤ 1) (y : Fin K → Bool) :
    effectiveGateChannel (npnGate φ σ a b) (F.map σ.toEmbedding) d₁ d₂ h10 h11 h20 h21 y =
      (effectiveGateChannel φ F d₁ d₂ h10 h11 h20 h21 (fun j => xor (y (σ j)) (a j))).map
        (fun r => xor r b) := by
  rw [effectiveGateChannel_eq_map, effectiveGateChannel_eq_map, map_map]
  refine prodBern_map_match (S := Option (Fin K)) _ _ _ _ _ _ (Option.map σ) id
    (Option.map_injective σ.injective) Function.injective_id ?_ _ _
    (fun e => xor (xor (φ (fun j => xor (xor (y (σ j)) (a j)) (e (some j)))) (e none)) b) ?_ ?_
  · rintro (_ | j)
    · rfl
    · simp [gateθ]
  · intro ω _
    simp only [npnGate, Option.map_some, Option.map_none]
    have : (fun j => xor (xor (y (σ j)) (ω (some (σ j)))) (a j)) =
        fun j => xor (xor (y (σ j)) (a j)) (ω (some (σ j))) := by
      funext j; cases y (σ j) <;> cases a j <;> cases ω (some (σ j)) <;> rfl
    rw [this]
    generalize φ _ = p
    cases p <;> cases b <;> cases ω none <;> rfl
  · intro ω _; rfl

/-- Local certificates are invariant under NPN symmetries, with the fresh set permuted. -/
theorem LocalCert.npn {K : ℕ} {s : NoiseSplit} {φ : (Fin K → Bool) → Bool} {F : Finset (Fin K)}
    {γ : ℝ} (h : LocalCert s φ F γ) (σ : Equiv.Perm (Fin K)) (a : Fin K → Bool) (b : Bool) :
    LocalCert s (npnGate φ σ a b) (F.map σ.toEmbedding) γ := by
  obtain ⟨α, h0, h1, h2, h3⟩ := h
  obtain ⟨e, hmem⟩ : ∃ e : Finset (Fin K) ≃ Finset (Fin K), ∀ S j, j ∈ e S ↔ σ j ∈ S :=
    ⟨σ.symm.finsetCongr, fun S j => by simp [Finset.mem_map_equiv]⟩
  refine ⟨fun S => α (e S), fun S => h0 _, ?_, ?_, ?_⟩
  · exact (e.sum_comp α).trans_le h1
  · refine le_trans (le_of_eq ?_) h2
    refine Eq.trans ?_ (e.sum_comp (fun S => α S * (((S ∩ F).card : ℝ) + s.η₂ * ((S \ F).card : ℝ))))
    apply Finset.sum_congr rfl; intro S _
    have c1 : S ∩ F.map σ.toEmbedding = (e S ∩ F).map σ.toEmbedding := by
      ext j
      rw [Finset.mem_map_equiv, Finset.mem_inter, Finset.mem_inter, Finset.mem_map_equiv, hmem,
        Equiv.apply_symm_apply]
    have c2 : S \ F.map σ.toEmbedding = (e S \ F).map σ.toEmbedding := by
      ext j
      rw [Finset.mem_map_equiv, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_map_equiv, hmem,
        Equiv.apply_symm_apply]
    rw [c1, c2, Finset.card_map, Finset.card_map]
  · have hT : ∀ y : Fin K → Bool, effectiveGateChannel (npnGate φ σ a b) (F.map σ.toEmbedding)
        s.d₁ s.d₂ s.h10 s.h11' s.h20 s.h21' y =
        (effectiveGateChannel φ F s.d₁ s.d₂ s.h10 s.h11' s.h20 s.h21'
          (fun j => xor (y (σ j)) (a j))).map (fun r => xor r b) :=
      fun y => effectiveGateChannel_npn φ σ a b F s.h10 s.h11' s.h20 s.h21' y
    have hf : ∀ (S : Finset (Fin K)) (y y' : Fin K → Bool),
        restrictTuple (U := fun _ : Fin K => Bool) S y = restrictTuple S y' →
        restrictTuple (U := fun _ : Fin K => Bool) (e S) (fun j => xor (y (σ j)) (a j)) =
          restrictTuple (e S) (fun j => xor (y' (σ j)) (a j)) := by
      intro S y y' hy
      funext ⟨j, hj⟩
      have hj' := congrFun hy ⟨σ j, (hmem S j).mp hj⟩
      simp only [restrictTuple] at hj' ⊢
      rw [hj']
    exact FamilySdpi.transfer (𝒲 := fun S : Finset (Fin K) => ((_ : S) → Bool))
      (𝒲' := fun S : Finset (Fin K) => ((_ : S) → Bool))
      (f := fun S => restrictTuple (U := fun _ : Fin K => Bool) S)
      (f' := fun S => restrictTuple (U := fun _ : Fin K => Bool) S)
      h3 h0 (fun (y : Fin K → Bool) j => xor (y (σ j)) (a j)) (fun r => xor r b) hT e hf

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
