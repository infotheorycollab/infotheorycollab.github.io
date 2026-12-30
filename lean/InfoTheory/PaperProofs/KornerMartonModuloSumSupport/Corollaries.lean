import InfoTheory.PaperProofs.KornerMartonModuloSumSupport.OperationalGap

/-!
# Single-letter form and short-block form of the no-gain theorem
-/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known Real
open InfoTheory.Problems.KornerMartonModuloSum

namespace InfoTheory.PaperProofs.KornerMartonModuloSum

attribute [local instance] boolAddGroup

variable (P : ProbDist (Bool × Bool))

/-- The objective as a combination of entropies of the joint law. -/
lemma ahObj_eq_ent {G U V : Type*} [Fintype G] [Fintype U] [Fintype V] (op : G → G → G)
    (p : ProbDist (G × G)) (L : G → ProbDist U) (M : G → ProbDist V) :
    ahObj op p L M = ent (coreJoint p L M) (fun t => t.1) - ent (coreJoint p L M) (fun t => t) +
      2 * ent (coreJoint p L M) (fun t => (op t.1.1 t.1.2, t.2)) -
      ent (coreJoint p L M) (fun t => t.2) := by
  unfold ahObj condEntropy mutualInfo
  rw [snd_eq_map ((coreJoint p L M).map _), map_comp_eq, fst_eq_map, snd_eq_map, ent_id]
  unfold ent
  simp only [Function.comp_def]
  have e1 : (coreJoint p L M).map Prod.fst = (coreJoint p L M).map (fun t => t.1) := rfl
  have e2 : (coreJoint p L M).map Prod.snd = (coreJoint p L M).map (fun t => t.2) := rfl
  rw [e1, e2]; ring

/-- The one-letter rate computed directly on `(X, Y)`. -/
lemma ahRate_one {U V : Type*} [Fintype U] [Fintype V] (L : Bool → ProbDist U)
    (M : Bool → ProbDist V) :
    ahRate P (m := 1) (fun x => L (x 0)) (fun y => M (y 0)) = ahObj xor P L M := by
  have hJ : coreJoint P L M = (coreJoint (wordLaw P 1) (fun x => L (x 0)) (fun y => M (y 0))).map
      (fun t => ((t.1.1 0, t.1.2 0), t.2)) := by
    refine (map_eq_of_expect fun φ => ?_).symm
    let c : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
    refine (Fintype.sum_equiv ((c.prodCongr c).prodCongr (Equiv.refl (U × V))) _ _ fun t => ?_).symm
    obtain ⟨⟨x, y⟩, u⟩ := t
    simp only [coreJoint, kprod, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, wordLaw_pmf,
      Fin.prod_univ_one]
    rfl
  have ext1 : ∀ x : Fin 1 → Bool, (fun _ => x 0) = x := fun x => by
    funext i; rw [Subsingleton.elim i 0]
  unfold ahRate
  rw [Nat.cast_one, div_one, ahObj_eq_ent, ahObj_eq_ent, hJ, ent_map, ent_map, ent_map, ent_map]
  set J := coreJoint (wordLaw P 1) (fun x => L (x 0)) (fun y => M (y 0))
  have h1 : ent J ((fun t : (Bool × Bool) × (U × V) => t.1) ∘
      fun t => ((t.1.1 0, t.1.2 0), t.2)) = ent J (fun t => t.1) :=
    ent_eq_of_fun _ _ _ (fun s => (fun _ => s.1, fun _ => s.2)) (fun s => (s.1 0, s.2 0))
      (fun t => by simp [ext1]) (fun t => rfl)
  have h2 : ent J ((fun t : (Bool × Bool) × (U × V) => t) ∘
      fun t => ((t.1.1 0, t.1.2 0), t.2)) = ent J (fun t => t) :=
    ent_eq_of_fun _ _ _ (fun s => ((fun _ => s.1.1, fun _ => s.1.2), s.2))
      (fun s => ((s.1.1 0, s.1.2 0), s.2)) (fun t => by simp [ext1]) (fun t => rfl)
  have h3 : ent J ((fun t : (Bool × Bool) × (U × V) => (xor t.1.1 t.1.2, t.2)) ∘
      fun t => ((t.1.1 0, t.1.2 0), t.2)) = ent J (fun t => (xorWord t.1.1 t.1.2, t.2)) :=
    ent_eq_of_fun _ _ _ (fun s => (fun _ => s.1, s.2)) (fun s => (s.1 0, s.2))
      (fun t => by
        refine Prod.ext ?_ rfl
        funext i; rw [Subsingleton.elim i 0]; rfl) (fun t => rfl)
  rw [h1, h2, h3]; rfl

/-- **The Sefidgaran–Gohari–Aref inequality near symmetric sources.** If every cell is at least `l`
and `μ_X² + μ_Y² ≤ 2^(-22) l³ ρ²`, the one-letter Ahlswede–Han sum rate is at least
`2 H(Z) ≥ min (H(X,Y)) (2 H(Z))`. -/
theorem sga_near_symmetric {l : ℝ} (hl : 0 < l) (hP : ∀ s, l ≤ P.pmf s) (hρ : rhoZ P ≠ 0)
    (hnear : muX P ^ 2 + muY P ^ 2 ≤ l ^ 3 * rhoZ P ^ 2 / 2 ^ 22)
    {U V : Type*} [Fintype U] [Fintype V] (L : Bool → ProbDist U) (M : Bool → ProbDist V) :
    min (entXY P) (2 * entZ P) ≤ ahObj xor P L M ∧ 2 * entZ P ≤ ahObj xor P L M := by
  have h := (ahRate_ge_near_symmetric P 1 hl hP hρ le_rfl (by
    refine hnear.trans (le_of_eq ?_); ring) (fun x => L (x 0)) (fun y => M (y 0))).1
  rw [ahRate_one] at h
  exact ⟨(min_le_right _ _).trans h, h⟩

/-- **Short blocks.** At such a source every code of block length `n`, linear or not, uses at least
`2 n H(Z) - 2 (1 + n P_e)` bits in total. -/
theorem short_block_converse {l : ℝ} (hl : 0 < l) (hP : ∀ s, l ≤ P.pmf s) (hρ : rhoZ P ≠ 0)
    {n : ℕ} (hn : 1 ≤ n)
    (hnear : muX P ^ 2 + muY P ^ 2 ≤ l ^ 2 * (l * rhoZ P ^ 2 / 16) ^ n / 2 ^ 18)
    {M₁ M₂ : ℕ} (enc₁ : (Fin n → Bool) → Fin M₁) (enc₂ : (Fin n → Bool) → Fin M₂)
    (dec : Fin M₁ × Fin M₂ → Fin n → Bool) :
    n * (2 * entZ P) - 2 * (1 + n * moduloSumError P n M₁ M₂ enc₁ enc₂ dec) ≤
      log2 M₁ + log2 M₂ := by
  have h := (ahRate_ge_near_symmetric P n hl hP hρ hn hnear (fun x => pointLaw (enc₁ x))
    (fun y => pointLaw (enc₂ y))).1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold ahRate at h
  rw [le_div_iff₀ hn0, ahObj_point] at h
  have hF := fano_code P enc₁ enc₂ dec
  have h4 := ent_subadd (wordLaw P n) (fun t => enc₁ t.1) (fun t => enc₂ t.2)
  have h5 := ent_le_log_card (wordLaw P n) (fun t => enc₁ t.1)
  have h6 := ent_le_log_card (wordLaw P n) (fun t => enc₂ t.2)
  linarith

/-- Körner–Marton coding bounds the optimal sum rate of every binary source. -/
theorem minSumRate_le_two_entZ : moduloSumMinSumRate P ≤ 2 * entZ P :=
  csInf_le (InfoTheory.Known.Certificates.KornerMartonModuloSum.moduloSumSet_bddBelow P)
    ⟨_, _, by ring, achievable_entZ P⟩

variable {P} in
/-- One-letter strong data processing for the channel that simulates `Z` from `Y`. -/
theorem one_letter_sdpi (h : SimRegion P) (Q Q' : ProbDist Bool)
    (hQ' : ∀ z, Q'.pmf z = ∑ y, simT P z y * Q.pmf y) :
    klDivergence Q' (zLaw P) ≤ zetaX P * klDivergence Q P.snd := by
  have hR : ∀ b, 0 < P.snd.pmf b := fun b => by
    simp only [ProbDist.snd]; exact Finset.sum_pos (fun x _ => h.pos _) ⟨b, Finset.mem_univ b⟩
  have hR' : ∀ b, 0 < (zLaw P).pmf b := fun b => by
    rw [zLaw_pmf bool_add_self]; exact Finset.sum_pos (fun x _ => h.pos _) ⟨b, Finset.mem_univ b⟩
  have hRR : ∀ b, (zLaw P).pmf b = simT P b false * P.snd.pmf false +
      simT P b true * P.snd.pmf true := fun b => by
    rw [zLaw_pmf bool_add_self]
    simp_rw [← simT_apply h]
    rw [Finset.sum_comm, Fintype.sum_bool]
    simp only [← Finset.mul_sum, ProbDist.snd]; ring
  have hz : min 1 ((simT P true true - simT P true false) ^ 2 /
      (2 * ((zLaw P).pmf false * (zLaw P).pmf true))) ≤ zetaX P := by
    unfold zetaX
    refine min_le_min le_rfl (le_of_eq ?_)
    have e1 : simT P true true - simT P true false = slopeX P := by
      unfold simT; simp [sgn]; ring
    have e2 : 2 * ((zLaw P).pmf false * (zLaw P).pmf true) = (1 - rhoZ P ^ 2) / 2 := by
      rw [zLaw_bool_pmf, zLaw_bool_pmf]; simp [sgn]; ring
    rw [e1, e2]
    have h3 : 1 - rhoZ P ^ 2 ≠ 0 := by
      have := rho_lt_one h.pos
      rw [← sq_abs]; nlinarith [abs_nonneg (rhoZ P)]
    field_simp
  have key := pair_contract (simT P) h.simT_nonneg simT_sum P.snd (zLaw P) hR hR' hRR hz
    (Q.pmf false) (Q.pmf true) (Q.nonneg _) (Q.nonneg _)
  have o : ∀ z, simT P z false * Q.pmf false + simT P z true * Q.pmf true = Q'.pmf z := fun z => by
    rw [hQ', Fintype.sum_bool]; ring
  rw [o, o, pairF_eq_kl Q' _ hR', pairF_eq_kl Q _ hR] at key
  refine le_of_mul_le_mul_left ?_ log_two_pos
  linarith

end InfoTheory.PaperProofs.KornerMartonModuloSum
