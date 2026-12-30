import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.NearBellOps

/-!
# Quantum union bound for the per-copy Bell projectors (proof of Theorem 5)

For a vector `ψ` indexed by `(f, g, j)` (reference string `f`, output string `g`, environment `j`),
`pc i` is the Bell projector `|Φ₂⟩⟨Φ₂|` on the `i`-th reference/output pair and `pB` the Bell
projector `|Φ_d⟩⟨Φ_d|` on the whole string. We prove
`‖ψ - pB ψ‖² ≤ ∑ᵢ (‖ψ‖² - Re⟨pc i ψ, ψ⟩)`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Matrix
open scoped Matrix ComplexOrder ComplexConjugate BigOperators

/-- The one-pair Bell projection on the leading pair. -/
def bellB {T : Type} (χ : Fin 2 × Fin 2 × T → ℂ) : Fin 2 × Fin 2 × T → ℂ :=
  fun x => if x.1 = x.2.1 then (χ (0, 0, x.2.2) + χ (1, 1, x.2.2)) / 2 else 0

/-- The Bell projector on the `i`-th pair of a `k`-copy vector. -/
def pc {k : ℕ} {J : Type} (i : Fin k) (ψ : (Fin k → Fin 2) × (Fin k → Fin 2) × J → ℂ) :
    (Fin k → Fin 2) × (Fin k → Fin 2) × J → ℂ :=
  fun x => if x.1 i = x.2.1 i then
    (∑ c : Fin 2, ψ (Function.update x.1 i c, Function.update x.2.1 i c, x.2.2)) / 2 else 0

/-- The Bell projector `|Φ_d⟩⟨Φ_d| ⊗ I` on `R × R × J`. -/
def pB {R J : Type} [Fintype R] [DecidableEq R] (ψ : R × R × J → ℂ) : R × R × J → ℂ :=
  fun x => if x.1 = x.2.1 then (∑ c : R, ψ (c, c, x.2.2)) / (Fintype.card R : ℂ) else 0

section Basic

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem nsq_comp_equiv (e : κ ≃ ι) (Φ : ι → ℂ) : nsq (Φ ∘ e) = nsq Φ := by
  unfold nsq; exact e.sum_comp (fun x => ‖Φ x‖ ^ 2)

theorem ip_comp_equiv (e : κ ≃ ι) (Φ Ψ : ι → ℂ) : ip (Φ ∘ e) (Ψ ∘ e) = ip Φ Ψ := by
  rw [ip_apply, ip_apply]; exact e.sum_comp (fun x => star (Φ x) * Ψ x)

/-- If `⟨u - P u, P v⟩ = 0` for all `v` (orthogonal projection), the Pythagorean split holds. -/
theorem nsq_split (u Pu : ι → ℂ) (h : ip Pu (u - Pu) = 0) :
    nsq u = nsq Pu + nsq (u - Pu) ∧ (ip Pu u).re = nsq Pu := by
  have e : u = Pu + (u - Pu) := by abel
  constructor
  · conv_lhs => rw [e]
    rw [nsq_add, h]; simp
  · conv_lhs => rw [e]
    rw [ip_apply] at h ⊢
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h, add_zero]
    rw [← ip_apply, ip_self, Complex.ofReal_re]

end Basic

section Bell

variable {T : Type} [Fintype T] [DecidableEq T]

theorem bellB_00 (χ : Fin 2 × Fin 2 × T → ℂ) (t : T) :
    bellB χ (0, 0, t) = (χ (0, 0, t) + χ (1, 1, t)) / 2 := if_pos rfl
theorem bellB_11 (χ : Fin 2 × Fin 2 × T → ℂ) (t : T) :
    bellB χ (1, 1, t) = (χ (0, 0, t) + χ (1, 1, t)) / 2 := if_pos rfl
theorem bellB_01 (χ : Fin 2 × Fin 2 × T → ℂ) (t : T) : bellB χ (0, 1, t) = 0 :=
  if_neg (show ¬((0 : Fin 2) = 1) by decide)
theorem bellB_10 (χ : Fin 2 × Fin 2 × T → ℂ) (t : T) : bellB χ (1, 0, t) = 0 :=
  if_neg (show ¬((1 : Fin 2) = 0) by decide)

theorem bellB_sub (χ φ : Fin 2 × Fin 2 × T → ℂ) : bellB (χ - φ) = bellB χ - bellB φ := by
  funext x; simp only [bellB, Pi.sub_apply]; split_ifs <;> ring

theorem sum_F22 (F : Fin 2 × Fin 2 × T → ℂ) :
    ∑ x, F x = ∑ t, (F (0, 0, t) + F (0, 1, t) + F (1, 0, t) + F (1, 1, t)) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]
  ring

theorem ip_bellB_sub (χ φ : Fin 2 × Fin 2 × T → ℂ) : ip (bellB φ) (χ - bellB χ) = 0 := by
  rw [ip_apply, sum_F22]
  apply Finset.sum_eq_zero
  intro t _
  simp only [bellB_00, bellB_11, bellB_01, bellB_10, Pi.sub_apply, star_zero, zero_mul]
  ring

theorem nsq_bellB_le (φ : Fin 2 × Fin 2 × T → ℂ) : nsq (bellB φ) ≤ nsq φ := by
  have := (nsq_split φ (bellB φ) (ip_bellB_sub φ φ)).1
  linarith [nsq_nonneg (φ - bellB φ)]

/-- `‖ψ - B x‖² ≤ ‖ψ - B ψ‖² + ‖ψ - x‖²`. -/
theorem bellB_step (ψ x : Fin 2 × Fin 2 × T → ℂ) :
    nsq (ψ - bellB x) ≤ nsq (ψ - bellB ψ) + nsq (ψ - x) := by
  have e : ψ - bellB x = (ψ - bellB ψ) + bellB (ψ - x) := by rw [bellB_sub]; abel
  have h0 : ip (ψ - bellB ψ) (bellB (ψ - x)) = 0 := by
    have := ip_bellB_sub ψ (ψ - x)
    rw [ip_apply] at this ⊢
    have h2 := congrArg star this
    rw [star_sum, star_zero] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul', star_star, mul_comm]
  rw [e, nsq_add, h0, Complex.zero_re, mul_zero, add_zero]
  linarith [nsq_bellB_le (ψ - x)]

theorem nsq_sub_bellB (χ : Fin 2 × Fin 2 × T → ℂ) :
    nsq (χ - bellB χ) = nsq χ - (ip (bellB χ) χ).re := by
  obtain ⟨h1, h2⟩ := nsq_split χ (bellB χ) (ip_bellB_sub χ χ)
  rw [h2]; linarith

end Bell

section PB

variable {R J : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]

theorem ip_pB_sub (ψ : R × R × J → ℂ) (hR : 0 < Fintype.card R) :
    ip (pB ψ) (ψ - pB ψ) = 0 := by
  have hd : (Fintype.card R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  rw [ip_apply]
  simp only [Fintype.sum_prod_type]
  have hg : ∀ f : R, ∑ g : R, ∑ j : J, star (pB ψ (f, g, j)) * (ψ - pB ψ) (f, g, j) =
      ∑ j, star (pB ψ (f, f, j)) * (ψ - pB ψ) (f, f, j) := by
    intro f
    rw [Finset.sum_eq_single f]
    · intro g _ hgf
      apply Finset.sum_eq_zero; intro j _
      simp [pB, Ne.symm hgf]
    · intro h; exact absurd (Finset.mem_univ f) h
  simp only [hg]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have e : ∀ f : R, pB ψ (f, f, j) = (∑ c : R, ψ (c, c, j)) / (Fintype.card R : ℂ) :=
    fun f => if_pos rfl
  simp only [Pi.sub_apply, e]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ hd, sub_self, mul_zero]

theorem nsq_sub_pB (ψ : R × R × J → ℂ) (hR : 0 < Fintype.card R) :
    nsq (ψ - pB ψ) = nsq ψ - (ip (pB ψ) ψ).re := by
  obtain ⟨h1, h2⟩ := nsq_split ψ (pB ψ) (ip_pB_sub ψ hR)
  rw [h2]; linarith

end PB

section Union

/-- Reindexing `(a, b, (f', g', j)) ↦ (cons a f', cons b g', j)`. -/
def eLead (k : ℕ) (J : Type) :
    Fin 2 × Fin 2 × ((Fin k → Fin 2) × (Fin k → Fin 2) × J) ≃
      (Fin (k + 1) → Fin 2) × (Fin (k + 1) → Fin 2) × J where
  toFun z := (Fin.cons z.1 z.2.2.1, Fin.cons z.2.1 z.2.2.2.1, z.2.2.2.2)
  invFun x := (x.1 0, x.2.1 0, Fin.tail x.1, Fin.tail x.2.1, x.2.2)
  left_inv z := by simp
  right_inv x := by simp [Fin.cons_self_tail]

/-- Reindexing `(f', g', (a, b, j)) ↦ (cons a f', cons b g', j)`. -/
def eTail (k : ℕ) (J : Type) :
    (Fin k → Fin 2) × (Fin k → Fin 2) × (Fin 2 × Fin 2 × J) ≃
      (Fin (k + 1) → Fin 2) × (Fin (k + 1) → Fin 2) × J where
  toFun y := (Fin.cons y.2.2.1 y.1, Fin.cons y.2.2.2.1 y.2.1, y.2.2.2.2)
  invFun x := (Fin.tail x.1, Fin.tail x.2.1, x.1 0, x.2.1 0, x.2.2)
  left_inv y := by simp
  right_inv x := by simp [Fin.cons_self_tail]

theorem sum_cons_split {k : ℕ} (F : (Fin (k + 1) → Fin 2) → ℂ) :
    ∑ c, F c = ∑ c' : Fin k → Fin 2, F (Fin.cons 0 c') + ∑ c' : Fin k → Fin 2, F (Fin.cons 1 c') := by
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin 2)).sum_comp, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  rfl

theorem card_fun2 (k : ℕ) : (Fintype.card (Fin k → Fin 2) : ℂ) = 2 ^ k := by
  simp [Fintype.card_fun]

variable {J : Type} [Fintype J] [DecidableEq J]

theorem pc_zero_lead {k : ℕ} (ψ : (Fin (k + 1) → Fin 2) × (Fin (k + 1) → Fin 2) × J → ℂ) :
    pc 0 ψ ∘ eLead k J = bellB (ψ ∘ eLead k J) := by
  funext z
  obtain ⟨a, b, f', g', j⟩ := z
  simp only [Function.comp, eLead, Equiv.coe_fn_mk, pc, bellB, Fin.cons_zero,
    Fin.update_cons_zero, Fin.sum_univ_two]

theorem pc_succ_tail {k : ℕ} (ψ : (Fin (k + 1) → Fin 2) × (Fin (k + 1) → Fin 2) × J → ℂ)
    (i : Fin k) : pc i.succ ψ ∘ eTail k J = pc i (ψ ∘ eTail k J) := by
  funext y
  obtain ⟨f', g', a, b, j⟩ := y
  simp only [Function.comp, eTail, Equiv.coe_fn_mk, pc, Fin.cons_succ, ← Fin.cons_update]

theorem pB_lead {k : ℕ} (ψ : (Fin (k + 1) → Fin 2) × (Fin (k + 1) → Fin 2) × J → ℂ) :
    pB ψ ∘ eLead k J = bellB ((pB (ψ ∘ eTail k J)) ∘ (eTail k J).symm ∘ eLead k J) := by
  funext z
  obtain ⟨a, b, f', g', j⟩ := z
  simp only [Function.comp, eLead, eTail, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, pB, bellB,
    Fin.tail_cons, Fin.cons_zero, Fin.cons_inj, card_fun2]
  by_cases hab : a = b
  · by_cases hfg : f' = g'
    · simp only [hab, hfg, and_self, if_true]
      rw [sum_cons_split, pow_succ]
      ring
    · simp [hab, hfg]
  · simp [hab]

/-- **Quantum union bound.** -/
theorem union_bound : ∀ (k : ℕ) (J : Type) [Fintype J] [DecidableEq J]
    (ψ : (Fin k → Fin 2) × (Fin k → Fin 2) × J → ℂ),
    nsq (ψ - pB ψ) ≤ ∑ i, (nsq ψ - (ip (pc i ψ) ψ).re) := by
  intro k
  induction k with
  | zero =>
    intro J _ _ ψ
    have h : pB ψ = ψ := by
      funext x
      obtain ⟨f, g, j⟩ := x
      have hfg : f = g := Subsingleton.elim _ _
      subst hfg
      have hd : (default : Fin 0 → Fin 2) = f := Subsingleton.elim _ _
      simp [pB, card_fun2, Fintype.sum_unique] <;>
        exact congrArg (fun g => ψ (g, g, j)) (Subsingleton.elim _ _)
    rw [h, sub_self]
    simp [nsq]
  | succ k ih =>
    intro J _ _ ψ
    have h1 : nsq (ψ - pB ψ) = nsq (ψ ∘ eLead k J -
        bellB ((pB (ψ ∘ eTail k J) ∘ (eTail k J).symm) ∘ eLead k J)) := by
      rw [← nsq_comp_equiv (eLead k J)]
      congr 1
      funext z
      have := congrFun (pB_lead ψ) z
      simp only [Function.comp_apply, Pi.sub_apply] at this ⊢
      rw [this]; rfl
    have h2 := bellB_step (ψ ∘ eLead k J) ((pB (ψ ∘ eTail k J) ∘ (eTail k J).symm) ∘ eLead k J)
    have h3 : nsq (ψ ∘ eLead k J - bellB (ψ ∘ eLead k J)) = nsq ψ - (ip (pc 0 ψ) ψ).re := by
      rw [nsq_sub_bellB, ← pc_zero_lead, ip_comp_equiv, nsq_comp_equiv]
    have h4 : nsq (ψ ∘ eLead k J - (pB (ψ ∘ eTail k J) ∘ (eTail k J).symm) ∘ eLead k J) =
        nsq (ψ ∘ eTail k J - pB (ψ ∘ eTail k J)) := by
      rw [show ψ ∘ eLead k J - (pB (ψ ∘ eTail k J) ∘ (eTail k J).symm) ∘ eLead k J =
        (ψ - pB (ψ ∘ eTail k J) ∘ (eTail k J).symm) ∘ eLead k J from rfl, nsq_comp_equiv,
        ← nsq_comp_equiv (eTail k J)]
      congr 1
    have h5 := ih (Fin 2 × Fin 2 × J) (ψ ∘ eTail k J)
    have h6 : ∀ i : Fin k, nsq (ψ ∘ eTail k J) - (ip (pc i (ψ ∘ eTail k J)) (ψ ∘ eTail k J)).re =
        nsq ψ - (ip (pc i.succ ψ) ψ).re := by
      intro i
      rw [← pc_succ_tail, ip_comp_equiv, nsq_comp_equiv]
    rw [Fin.sum_univ_succ]
    simp only [h6] at h5
    linarith

end Union

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
