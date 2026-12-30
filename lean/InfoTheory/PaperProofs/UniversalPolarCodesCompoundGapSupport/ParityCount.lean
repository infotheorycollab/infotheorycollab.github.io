import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.Concentration
import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.ParityTable

/-!
# Parity-counting obstruction (Lemma 4(2))

Let `D ⊂ C` be binary linear codes with `C = D ∪ (c* + D)` (one parity
revealed), and fix two coordinates `i ≠ j`. At the common test channel
`W_{1/2}` write `a_k(C) = E[m_k²]` for the extrinsic second moments. If
`a_i(C), a_j(C) ≤ ε` and `a_i(D), a_j(D) ≥ 1 - ε` with
`ε ≤ min(t²/128, (1-u)/32)`, we reach a contradiction (`parity_step`).

The proof works slice by slice, given the outputs `V = Y_{-i,-j}`:

* the pair table of `C` is the table of `D` plus the table of the coset,
  which is the table of `D` at the shifted outputs (`cellT_split`);
* small `a_i(C), a_j(C)` make the pair law of `C` nearly uniform in `χ²`
  (`secMom_ge`), so two cells carry mass at most `5/8 + 1/16`
  (`ParityTable.two_tables`);
* large `a_i(D), a_j(D)` make the unnormalized MAP errors of `X_i`, `X_j`
  given `V` small, after dropping `Y_j` at the cost `1/(1-u)`
  (`errI_le`); the coset has the same errors by translation.

Comparing gives `15/16 ≤ 11/16`. This replaces the entropy argument of the
first draft with a `χ²` and MAP-pair argument.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
namespace ParityCount

open CodeModel Interp LocalPair PairSlice Charge Concentration ParityTable Classical

variable {ℓ : ℕ} {K : Type} [Fintype K]

set_option linter.unusedSectionVars false

variable {r ν : K → ℝ} {i j : Fin ℓ}

/-- The extrinsic second moment `a_i = E[m_i²]`. -/
noncomputable def secMom (ν r : K → ℝ) (C : Submodule (ZMod 2) (Word ℓ)) (i : Fin ℓ) : ℝ :=
  expect ν r C (fun ω => ext r C i ω ^ 2)

/-- The unnormalized pair table of `(X_i, X_j)` given the outputs off `{i, j}`. -/
noncomputable def cellT (r : K → ℝ) (C : Submodule (ZMod 2) (Word ℓ)) (i j : Fin ℓ)
    (ω : Obs ℓ K) : Tab :=
  fun x => ∑ c : C, if ((c : Word ℓ) i, (c : Word ℓ) j) = x then lik2 r i j ω c else 0

theorem cellT_nonneg (hr : RelOK r) (C : Submodule (ZMod 2) (Word ℓ)) (ω : Obs ℓ K) :
    Nonneg (cellT r C i j ω) := fun x =>
  Finset.sum_nonneg fun c _ => by
    split_ifs
    · exact lik2_nonneg hr ω c
    · exact le_refl 0

theorem mom_eq_tab (C : Submodule (ZMod 2) (Word ℓ)) (φ : ZMod 2 → ZMod 2 → ℝ) (ω : Obs ℓ K) :
    mom r C i j φ ω = ∑ x, φ x.1 x.2 * cellT r C i j ω x := by
  unfold mom cellT
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

theorem mZ_eq (C : Submodule (ZMod 2) (Word ℓ)) (ω : Obs ℓ K) :
    mZ r C i j ω = tZ (cellT r C i j ω) := by
  rw [mZ, mom_eq_tab]; simp [tZ]

theorem mI_eq (C : Submodule (ZMod 2) (Word ℓ)) (ω : Obs ℓ K) :
    mI r C i j ω = tI (cellT r C i j ω) := by
  rw [mI, mom_eq_tab]; rfl

theorem mJ_eq (C : Submodule (ZMod 2) (Word ℓ)) (ω : Obs ℓ K) :
    mJ r C i j ω = tJ (cellT r C i j ω) := by
  rw [mJ, mom_eq_tab]; rfl

theorem mIJ_eq (C : Submodule (ZMod 2) (Word ℓ)) (ω : Obs ℓ K) :
    mIJ r C i j ω = tIJ (cellT r C i j ω) := by
  rw [mIJ, mom_eq_tab]; rfl

/-! ### Blindness, shifts and the swap of `i` and `j` -/

theorem lik2_update_i (r : K → ℝ) (ω : Obs ℓ K) (o : K × ZMod 2) (x : Word ℓ) :
    lik2 r i j (Function.update ω i o) x = lik2 r i j ω x := by
  unfold lik2
  refine Finset.prod_congr rfl fun k hk => ?_
  have hk' := (mem_rest2.mp hk).2
  simp [rel, Function.update_of_ne hk']

theorem lik2_update_j (r : K → ℝ) (ω : Obs ℓ K) (o : K × ZMod 2) (x : Word ℓ) :
    lik2 r i j (Function.update ω j o) x = lik2 r i j ω x := by
  unfold lik2
  refine Finset.prod_congr rfl fun k hk => ?_
  have hk' := (mem_rest2.mp hk).1
  simp [rel, Function.update_of_ne hk']

theorem cellT_update_i (C : Submodule (ZMod 2) (Word ℓ)) (ω : Obs ℓ K) (o : K × ZMod 2) :
    cellT r C i j (Function.update ω i o) = cellT r C i j ω := by
  funext x; unfold cellT; simp_rw [lik2_update_i]

theorem cellT_update_j (C : Submodule (ZMod 2) (Word ℓ)) (ω : Obs ℓ K) (o : K × ZMod 2) :
    cellT r C i j (Function.update ω j o) = cellT r C i j ω := by
  funext x; unfold cellT; simp_rw [lik2_update_j]

theorem lik2_shift (r : K → ℝ) (x : Word ℓ) (ω : Obs ℓ K) (c : Word ℓ) :
    lik2 r i j (shift x ω) c = lik2 r i j ω (c + x) := by
  unfold lik2
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [rel, shift, Pi.add_apply]
  congr 1
  ring

theorem shift_update (x : Word ℓ) (ω : Obs ℓ K) (k : Fin ℓ) (o : K × ZMod 2) :
    shift x (Function.update ω k o) = Function.update (shift x ω) k (o.1, o.2 + x k) := by
  funext m
  by_cases h : m = k
  · subst h; simp [shift]
  · simp [shift, Function.update_of_ne h]

theorem rest2_comm : rest2 i j = rest2 j i := by
  ext k; simp only [mem_rest2]; tauto

theorem lik2_comm (r : K → ℝ) (ω : Obs ℓ K) (x : Word ℓ) : lik2 r j i ω x = lik2 r i j ω x := by
  unfold lik2; rw [rest2_comm]

theorem lw2_comm (ν : K → ℝ) (ω : Obs ℓ K) : lw2 ν j i ω = lw2 ν i j ω := by
  unfold lw2; rw [rest2_comm]

theorem cellT_swap (C : Submodule (ZMod 2) (Word ℓ)) (ω : Obs ℓ K) :
    cellT r C j i ω = swapT (cellT r C i j ω) := by
  funext x
  unfold cellT swapT
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [lik2_comm]
  congr 1
  apply propext
  constructor
  · intro h; rw [← h]
  · intro h; rw [Prod.ext_iff] at h ⊢; exact ⟨h.2, h.1⟩

theorem tZ_swap (T : Tab) : tZ (swapT T) = tZ T := by
  rw [tZ_eq, tZ_eq]; simp only [swapT]; ring

theorem tI_swap (T : Tab) : tI (swapT T) = tJ T := by
  rw [tI_eq, tJ_eq]; simp only [swapT]; ring

/-! ### Splitting a code along one parity -/

/-- `C = D ∪ (c* + D)` with `c* ∉ D`. -/
structure Index2 (C D : Submodule (ZMod 2) (Word ℓ)) (cs : Word ℓ) : Prop where
  le : D ≤ C
  mem : cs ∈ C
  not_mem : cs ∉ D
  cover : ∀ x ∈ C, x ∉ D → x + cs ∈ D

theorem sum_code (C : Submodule (ZMod 2) (Word ℓ)) (f : Word ℓ → ℝ) :
    ∑ c : C, f c = ∑ x, if x ∈ C then f x else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter (· ∈ C)) (by simp) f).symm

theorem add_add_cancel' (x y : Word ℓ) : x + (x + y) = y := by
  rw [← add_assoc, word_add_self, zero_add]

theorem add_cancel_right' (x y : Word ℓ) : x + y + y = x := by
  rw [add_assoc, word_add_self, add_zero]

theorem Index2.ind {C D : Submodule (ZMod 2) (Word ℓ)} {cs : Word ℓ} (h : Index2 C D cs)
    (x : Word ℓ) (a : ℝ) :
    (if x ∈ C then a else 0) = (if x ∈ D then a else 0) + (if x + cs ∈ D then a else 0) := by
  by_cases hx : x ∈ D
  · have h1 : x + cs ∉ D := fun h' => h.not_mem (by
      have := D.add_mem hx h'; rwa [add_add_cancel'] at this)
    simp [hx, h.le hx, h1]
  · by_cases hC : x ∈ C
    · simp [hx, hC, h.cover x hC hx]
    · have h1 : x + cs ∉ D := fun h' => hC (by
        have := C.add_mem (h.le h') h.mem; rwa [add_cancel_right'] at this)
      simp [hx, hC, h1]

theorem zmod2_add_eq_iff (a b c : ZMod 2) : a + c = b ↔ a = b + c := by
  constructor <;> intro h
  · rw [← h, add_assoc, zmod2_add_self, add_zero]
  · rw [h, add_assoc, zmod2_add_self, add_zero]

/-- **Parity split of the pair table.** -/
theorem cellT_split {C D : Submodule (ZMod 2) (Word ℓ)} {cs : Word ℓ} (h : Index2 C D cs)
    (ω : Obs ℓ K) :
    cellT r C i j ω = cellT r D i j ω + relab (cellT r D i j (shift cs ω)) (cs i) (cs j) := by
  funext x
  simp only [Pi.add_apply, cellT, relab]
  have s1 := sum_code C (fun w => if (w i, w j) = x then lik2 r i j ω w else 0)
  have s2 := sum_code D (fun w => if (w i, w j) = x then lik2 r i j ω w else 0)
  have s3 := sum_code D (fun w => if (w i, w j) = (x.1 + cs i, x.2 + cs j) then
    lik2 r i j (shift cs ω) w else 0)
  rw [s1, s2, s3]
  simp only [h.ind]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight cs)]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Equiv.coe_addRight, add_cancel_right']
  by_cases hz : z ∈ D
  · rw [if_pos hz, if_pos hz, lik2_shift]
    congr 1
    apply propext
    simp only [Pi.add_apply, Prod.ext_iff]
    rw [zmod2_add_eq_iff, zmod2_add_eq_iff]
  · rw [if_neg hz, if_neg hz]

/-! ### Full-sum averages -/

/-- The average `E_C[Φ]/4` of a function blind at `i` and `j`, over the
label law only. -/
noncomputable def FS (ν : K → ℝ) (C : Submodule (ZMod 2) (Word ℓ)) (Φ : Obs ℓ K → ℝ) : ℝ :=
  (∑ ω, lw ν ω * Φ ω) / (4 * Fintype.card C)

theorem sum_nu_obs (hν : LawOK ν) : ∑ o : K × ZMod 2, ν o.1 = 2 := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [← Finset.mul_sum, hν.2]; norm_num

theorem blind_upd2 {Φ : Obs ℓ K → ℝ} (hi : Blind i Φ) (hj : Blind j Φ) (ω : Obs ℓ K)
    (oi oj : K × ZMod 2) : Φ (upd2 ω i j oi oj) = Φ ω := by
  unfold upd2; rw [hj, hi]

/-- Slice sums with the reference output `o₀` at `i, j` are full sums. -/
theorem slice_eq_FS (hij : i ≠ j) (hν : LawOK ν) (o₀ : K × ZMod 2)
    (C : Submodule (ZMod 2) (Word ℓ)) {Φ : Obs ℓ K → ℝ} (hi : Blind i Φ) (hj : Blind j Φ) :
    ∑ ω, (if ω i = o₀ ∧ ω j = o₀ then lw2 ν i j ω / Fintype.card C * Φ ω else 0) =
      FS ν C Φ := by
  unfold FS
  rw [sum_pair_split hij o₀ (fun ω => lw ν ω * Φ ω), Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs
  · have e : ∑ oi : K × ZMod 2, ∑ oj : K × ZMod 2,
        lw ν (upd2 ω i j oi oj) * Φ (upd2 ω i j oi oj) =
          (∑ oi : K × ZMod 2, ν oi.1) * (∑ oj : K × ZMod 2, ν oj.1) * (lw2 ν i j ω * Φ ω) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun oi _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun oj _ => ?_
      rw [lw_upd2 hij, blind_upd2 hi hj]
      ring
    rw [e, sum_nu_obs hν]
    have := (card_code_pos C).ne'
    field_simp
    ring
  · simp

theorem FS_add (ν : K → ℝ) (C : Submodule (ZMod 2) (Word ℓ)) (Φ Ψ : Obs ℓ K → ℝ) :
    FS ν C (fun ω => Φ ω + Ψ ω) = FS ν C Φ + FS ν C Ψ := by
  unfold FS; rw [← add_div, ← Finset.sum_add_distrib]; simp_rw [mul_add]

theorem FS_smul (ν : K → ℝ) (C : Submodule (ZMod 2) (Word ℓ)) (a : ℝ) (Φ : Obs ℓ K → ℝ) :
    FS ν C (fun ω => a * Φ ω) = a * FS ν C Φ := by
  unfold FS; rw [mul_div_assoc', Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun ω _ => by ring

theorem FS_sub (ν : K → ℝ) (C : Submodule (ZMod 2) (Word ℓ)) (Φ Ψ : Obs ℓ K → ℝ) :
    FS ν C (fun ω => Φ ω - Ψ ω) = FS ν C Φ - FS ν C Ψ := by
  unfold FS; rw [← sub_div, ← Finset.sum_sub_distrib]; simp_rw [mul_sub]

theorem FS_mono (hν : LawOK ν) (C : Submodule (ZMod 2) (Word ℓ)) {Φ Ψ : Obs ℓ K → ℝ}
    (h : ∀ ω, Φ ω ≤ Ψ ω) : FS ν C Φ ≤ FS ν C Ψ := by
  unfold FS
  refine div_le_div_of_nonneg_right ?_ (by have := card_code_pos C; positivity)
  exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (lw_nonneg hν ω)

theorem FS_nonneg (hν : LawOK ν) (C : Submodule (ZMod 2) (Word ℓ)) {Φ : Obs ℓ K → ℝ}
    (h : ∀ ω, 0 ≤ Φ ω) : 0 ≤ FS ν C Φ := by
  have := FS_mono hν C (Φ := fun _ => 0) h
  unfold FS at this ⊢; simpa using this

/-- A smaller code puts more weight on each word. -/
theorem FS_le_of_le (hν : LawOK ν) {C D : Submodule (ZMod 2) (Word ℓ)} (hDC : D ≤ C)
    {Φ : Obs ℓ K → ℝ} (h : ∀ ω, 0 ≤ Φ ω) : FS ν C Φ ≤ FS ν D Φ := by
  unfold FS
  have hcard : (Fintype.card D : ℝ) ≤ Fintype.card C := by
    exact_mod_cast Fintype.card_le_of_injective (Submodule.inclusion hDC)
      (Submodule.inclusion_injective hDC)
  have hs : 0 ≤ ∑ ω, lw ν ω * Φ ω :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (lw_nonneg hν ω) (h ω)
  have hD := card_code_pos D
  exact div_le_div_of_nonneg_left hs (by positivity) (by linarith)

/-- Translation invariance of the label average. -/
theorem FS_shift (ν : K → ℝ) (C : Submodule (ZMod 2) (Word ℓ)) (x : Word ℓ)
    (Φ : Obs ℓ K → ℝ) : FS ν C (fun ω => Φ (shift x ω)) = FS ν C Φ := by
  unfold FS
  congr 1
  calc ∑ ω, lw ν ω * Φ (shift x ω) = ∑ ω, lw ν (shift x ω) * Φ (shift x ω) := by
        simp only [lw_shift]
    _ = ∑ ω, lw ν ω * Φ ω := (shiftEquiv x).sum_comp (fun ω => lw ν ω * Φ ω)

theorem tab_blind_i (C : Submodule (ZMod 2) (Word ℓ)) (g : Tab → ℝ) :
    Blind i (fun ω : Obs ℓ K => g (cellT r C i j ω)) := fun ω o => by
  simp only [cellT_update_i]

theorem tab_blind_j (C : Submodule (ZMod 2) (Word ℓ)) (g : Tab → ℝ) :
    Blind j (fun ω : Obs ℓ K => g (cellT r C i j ω)) := fun ω o => by
  simp only [cellT_update_j]

/-! ### Slice formulas -/

theorem sr_abs_le (hr : RelOK r) (o : K × ZMod 2) : |sr r o| ≤ 1 := by
  unfold sr; rw [abs_mul, abs_sgn, mul_one, abs_of_nonneg (hr _).1]; exact (hr _).2

theorem half_mass_sum (hν : LawOK ν) (Z X : ℝ) :
    ∑ o : K × ZMod 2, ν o.1 * ((Z + sr r o * X) / 2) = Z := by
  rw [sum_obs]
  have h (a : K) : ∑ s : ZMod 2, ν (a, s).1 * ((Z + sr r (a, s) * X) / 2) = ν a * Z := by
    rw [zmod2_sum]; simp only [sr, sgn_zero, sgn_one]; ring
  rw [Finset.sum_congr rfl fun a _ => h a, ← Finset.sum_mul, hν.2, one_mul]

/-- **Normalization:** the pair tables of `C` have total weight one. -/
theorem FS_mass (hij : i ≠ j) (hν : LawOK ν) (C : Submodule (ZMod 2) (Word ℓ)) :
    FS ν C (fun ω => tZ (cellT r C i j ω)) = 1 := by
  obtain ⟨o₀⟩ := nonempty_obs hν
  rw [← slice_eq_FS hij hν o₀ C (tab_blind_i C tZ) (tab_blind_j C tZ), ← expect_one (r := r) hν C,
    expect_pair hij C o₀]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs
  · congr 1
    rw [inner_blind_i (r := r) ν hν.2 _ _ _ _ (fun _ => 1), mZ_eq]
    simp only [mul_one]
    rw [half_mass_sum hν]
  · rfl

theorem varAt_ge {α β E ρ : ℝ} (h : Cells α β E) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ρ ^ 2 * (E - α * β) ^ 2 ≤ varAt α β E ρ := by
  have hb := h.abs_beta; rw [abs_le] at hb
  have hp0 : 0 < 1 + ρ * β := by nlinarith
  have hm0 : 0 < 1 - ρ * β := by nlinarith
  have e : varAt α β E ρ = ρ ^ 2 * (E - α * β) ^ 2 / ((1 + ρ * β) * (1 - ρ * β)) := by
    unfold varAt; field_simp; ring
  rw [e, le_div_iff₀ (mul_pos hp0 hm0)]
  have hn : 0 ≤ ρ ^ 2 * (E - α * β) ^ 2 := by positivity
  nlinarith [sq_nonneg (ρ * β)]

/-- The covariance term of a table, `Z k²`. -/
noncomputable def tCov (T : Tab) : ℝ := tZ T * (tIJ T / tZ T - tI T / tZ T * (tJ T / tZ T)) ^ 2

theorem tCov_nonneg {T : Tab} (h : Nonneg T) : 0 ≤ tCov T :=
  mul_nonneg (tZ_nonneg h) (sq_nonneg _)

theorem tI_sq_div_nonneg (T : Tab) (h : Nonneg T) : 0 ≤ tI T ^ 2 / tZ T :=
  div_nonneg (sq_nonneg _) (tZ_nonneg h)

/-- **Small second moment ⇒ small local mean and covariance.**
`E[Z α²] + ν(a₀) t² E[Z k²] ≤ a_i`, when label `a₀` has reliability `t`. -/
theorem secMom_ge (hij : i ≠ j) (hν : LawOK ν) (hr : RelOK r) {u : ℝ} (hu : u < 1)
    (hsupp : ∀ a, ν a ≠ 0 → r a ≤ u) {a₀ : K} {t : ℝ} (ht : r a₀ = t)
    (C : Submodule (ZMod 2) (Word ℓ)) :
    FS ν C (fun ω => tI (cellT r C i j ω) ^ 2 / tZ (cellT r C i j ω) +
      ν a₀ * t ^ 2 * tCov (cellT r C i j ω)) ≤ secMom ν r C i := by
  obtain ⟨o₀⟩ := nonempty_obs hν
  have hs := slice_eq_FS hij hν o₀ C
    (Φ := fun ω => tI (cellT r C i j ω) ^ 2 / tZ (cellT r C i j ω) +
      ν a₀ * t ^ 2 * tCov (cellT r C i j ω))
    (tab_blind_i C (fun T => tI T ^ 2 / tZ T + ν a₀ * t ^ 2 * tCov T))
    (tab_blind_j C (fun T => tI T ^ 2 / tZ T + ν a₀ * t ^ 2 * tCov T))
  rw [← hs, secMom, expect_pair hij C o₀]
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with hω
  swap
  · exact le_refl 0
  refine mul_le_mul_of_nonneg_left ?_ (slice_weight_nonneg hν C ω)
  rw [← mZ_eq, ← mI_eq, tCov, ← mZ_eq, ← mI_eq, ← mJ_eq, ← mIJ_eq]
  set Z := mZ r C i j ω
  set XI := mI r C i j ω
  set XJ := mJ r C i j ω
  set XIJ := mIJ r C i j ω
  have hF : ∀ oi oj : K × ZMod 2, ext r C i (upd2 ω i j oi oj) ^ 2 =
      ((XI + sr r oj * XIJ) / (Z + sr r oj * XJ)) ^ 2 := by
    intro oi oj; rw [ext_i_upd2 hij]
  simp_rw [hF]
  rw [inner_blind_i (r := r) ν hν.2 Z XI XJ XIJ (fun oj => ((XI + sr r oj * XIJ) /
    (Z + sr r oj * XJ)) ^ 2), sum_obs]
  have hZ0 : 0 ≤ Z := mZ_nonneg hr C ω
  rcases hZ0.lt_or_eq with hZ | hZ
  · have hc := cells_of_mom hZ (fun σ₁ σ₂ h₁ h₂ => mom_cells (i := i) (j := j) hr C ω σ₁ σ₂ h₁ h₂)
    change Cells (XI / Z) (XJ / Z) (XIJ / Z) at hc
    have hterm : ∀ a, ν a * (Z * (XI / Z) ^ 2) +
        (if a = a₀ then ν a * (t ^ 2 * (Z * (XIJ / Z - XI / Z * (XJ / Z)) ^ 2)) else 0) ≤
        ∑ s : ZMod 2, ν (a, s).1 * ((Z + sr r (a, s) * XJ) / 2) *
          ((XI + sr r (a, s) * XIJ) / (Z + sr r (a, s) * XJ)) ^ 2 := by
      intro a
      have e : ∑ s : ZMod 2, ν (a, s).1 * ((Z + sr r (a, s) * XJ) / 2) *
          ((XI + sr r (a, s) * XIJ) / (Z + sr r (a, s) * XJ)) ^ 2 =
          ν a * ∑ s : ZMod 2, (Z + r a * sgn s * XJ) / 2 *
            ((XI + r a * sgn s * XIJ) / (Z + r a * sgn s * XJ)) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by simp only [sr]; ring
      rw [e]
      by_cases ha : ν a = 0
      · simp [ha]
      · have hra := (hsupp a ha).trans_lt hu
        rw [label_second hZ (r a) hc (hr a).1 hra]
        have hv := varAt_ge hc (hr a).1 hra
        have hv0 := varAt_nonneg hc (hr a).1 hra
        have hνa : 0 ≤ ν a := hν.1 a
        split_ifs with h
        · subst h
          rw [ht] at hv ⊢
          nlinarith [mul_le_mul_of_nonneg_left hv (mul_nonneg hνa hZ.le)]
        · nlinarith [mul_nonneg (mul_nonneg hνa hZ.le) hv0]
    have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hterm a
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hν.2, one_mul, Finset.sum_ite_eq'] at hsum
    simp only [Finset.mem_univ, if_true] at hsum
    have e1 : XI ^ 2 / Z = Z * (XI / Z) ^ 2 := by field_simp
    rw [e1]
    linarith
  · have hXI : XI = 0 := (mom_zero (i := i) (j := j) hr C ω hZ.symm).1
    have hXJ : XJ = 0 := (mom_zero (i := i) (j := j) hr C ω hZ.symm).2
    rw [← hZ, hXI, hXJ]
    simp only [mul_zero, add_zero, zero_div, div_zero, zero_add, zero_mul, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_zero]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun s _ => by
      have := hν.1 a; positivity

theorem half_var_lower {A B : ℝ} (hp : 0 ≤ A + B) (hm : 0 ≤ A - B) :
    min (A + B) (A - B) / 4 ≤ A / 2 * (1 - (B / A) ^ 2) / 2 := by
  rcases (show 0 ≤ A by linarith).lt_or_eq with hA | hA
  · have e : A / 2 * (1 - (B / A) ^ 2) / 2 = (A + B) * (A - B) / (4 * A) := by
      field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    rcases le_total 0 B with hB | hB
    · rw [min_eq_right (by linarith)]; nlinarith
    · rw [min_eq_left (by linarith)]; nlinarith
  · have hB : B = 0 := by linarith
    subst hB; rw [← hA]; simp

/-- **Dropping `Y_j` costs `1/(1-u)`:** the unnormalized MAP error of `X_i`
given `V` is at most the one given `(V, Y_j)` divided by `1 - u`, and the
latter is at most `(1 - a_i)/2`. -/
theorem errI_le (hij : i ≠ j) (hν : LawOK ν) (hr : RelOK r) {u : ℝ} (hu : u < 1)
    (hsupp : ∀ a, ν a ≠ 0 → r a ≤ u) (D : Submodule (ZMod 2) (Word ℓ)) :
    (1 - u) * FS ν D (fun ω => errI (cellT r D i j ω)) ≤ (1 - secMom ν r D i) / 2 := by
  obtain ⟨o₀⟩ := nonempty_obs hν
  have hlin : (1 - secMom ν r D i) / 2 = expect ν r D (fun ω => (1 - ext r D i ω ^ 2) / 2) := by
    have h1 := expect_one (r := r) hν D
    unfold secMom expect at *
    have e : ∑ ω, lw ν ω * (mass r ∅ D ω / Fintype.card D) * ((1 - ext r D i ω ^ 2) / 2) =
        ((∑ ω, lw ν ω * (mass r ∅ D ω / Fintype.card D) * 1) -
          ∑ ω, lw ν ω * (mass r ∅ D ω / Fintype.card D) * ext r D i ω ^ 2) / 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [e, h1]
  rw [hlin, ← FS_smul, ← slice_eq_FS hij hν o₀ D (tab_blind_i D (fun T => (1 - u) * errI T))
    (tab_blind_j D (fun T => (1 - u) * errI T)), expect_pair hij D o₀]
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with hω
  swap
  · exact le_refl 0
  refine mul_le_mul_of_nonneg_left ?_ (slice_weight_nonneg hν D ω)
  set T := cellT r D i j ω
  have hT := cellT_nonneg (i := i) (j := j) hr D ω
  have hF : ∀ oi oj : K × ZMod 2, (1 - ext r D i (upd2 ω i j oi oj) ^ 2) / 2 =
      (1 - ((tI T + sr r oj * tIJ T) / (tZ T + sr r oj * tJ T)) ^ 2) / 2 := by
    intro oi oj; rw [ext_i_upd2 hij, mZ_eq, mI_eq, mJ_eq, mIJ_eq]
  simp_rw [hF]
  rw [inner_blind_i (r := r) ν hν.2 _ _ _ _ (fun oj => (1 - ((tI T + sr r oj * tIJ T) /
    (tZ T + sr r oj * tJ T)) ^ 2) / 2), ← mZ_eq, ← mJ_eq, mZ_eq, mJ_eq]
  have hterm : ∀ o : K × ZMod 2, ν o.1 * ((1 - u) / 2 * errI T) ≤
      ν o.1 * ((tZ T + sr r o * tJ T) / 2) *
        ((1 - ((tI T + sr r o * tIJ T) / (tZ T + sr r o * tJ T)) ^ 2) / 2) := by
    intro o
    by_cases ho : ν o.1 = 0
    · simp [ho]
    have hs : |sr r o| ≤ u := by
      unfold sr; rw [abs_mul, abs_sgn, mul_one, abs_of_nonneg (hr _).1]; exact hsupp _ ho
    have hs' := abs_le.mp hs
    rw [tZ_eq, tI_eq, tJ_eq, tIJ_eq]
    set s := sr r o
    set A := T (0, 0) + T (0, 1) + T (1, 0) + T (1, 1) + s * (T (0, 0) - T (0, 1) + T (1, 0) - T (1, 1))
    set B := T (0, 0) + T (0, 1) - T (1, 0) - T (1, 1) + s * (T (0, 0) - T (0, 1) - T (1, 0) + T (1, 1))
    have h00 := hT (0, 0); have h01 := hT (0, 1); have h10 := hT (1, 0); have h11 := hT (1, 1)
    have hAB1 : 2 * (1 - u) * (T (0, 0) + T (0, 1)) ≤ A + B := by
      have : A + B = 2 * ((1 + s) * T (0, 0) + (1 - s) * T (0, 1)) := by simp only [A, B]; ring
      rw [this]; nlinarith
    have hAB2 : 2 * (1 - u) * (T (1, 0) + T (1, 1)) ≤ A - B := by
      have : A - B = 2 * ((1 + s) * T (1, 0) + (1 - s) * T (1, 1)) := by simp only [A, B]; ring
      rw [this]; nlinarith
    have hu0 : 0 ≤ 1 - u := by linarith
    have hmin : 2 * (1 - u) * errI T ≤ min (A + B) (A - B) := by
      unfold errI
      rw [mul_min_of_nonneg _ _ (by linarith)]
      exact min_le_min hAB1 hAB2
    have hlow := half_var_lower (A := A) (B := B) (by nlinarith) (by nlinarith)
    have hν0 := hν.1 o.1
    have : (1 - u) / 2 * errI T ≤ A / 2 * ((1 - (B / A) ^ 2) / 2) := by
      have e : A / 2 * ((1 - (B / A) ^ 2) / 2) = A / 2 * (1 - (B / A) ^ 2) / 2 := by ring
      rw [e]; linarith
    calc ν o.1 * ((1 - u) / 2 * errI T) ≤ ν o.1 * (A / 2 * ((1 - (B / A) ^ 2) / 2)) :=
          mul_le_mul_of_nonneg_left this hν0
      _ = _ := by ring
  have hsum := Finset.sum_le_sum fun o (_ : o ∈ Finset.univ) => hterm o
  rw [← Finset.sum_mul, sum_nu_obs hν] at hsum
  linarith

/-! ### The contradiction -/

variable {t u : ℝ}

/-- The paper's threshold `ε = min(t²/128, (1-u)/32)`. -/
noncomputable def epsC (t u : ℝ) : ℝ := min (t ^ 2 / 128) ((1 - u) / 32)

theorem lawW_half_zero : lawW t u (1 / 2) 0 = 1 / 2 := by rw [lawW_zero]; norm_num

theorem rel4_zero : rel4 t u 0 = t := rfl

/-- **Lemma 4(2).** Passing from `C` to the parity subcode `D`, at most one
coordinate turns from unknown (`a < ε`) to known (`a > 1 - ε`): two such
coordinates are impossible. Stated at the test channel `W_{1/2}`. -/
theorem parity_step (hp : Params t u) {C D : Submodule (ZMod 2) (Word ℓ)} {cs : Word ℓ}
    (hCD : Index2 C D cs) (hij : i ≠ j) {ε : ℝ} (hε : ε ≤ epsC t u)
    (hai : secMom (lawW t u (1 / 2)) (rel4 t u) C i ≤ ε)
    (haj : secMom (lawW t u (1 / 2)) (rel4 t u) C j ≤ ε)
    (hbi : 1 - ε ≤ secMom (lawW t u (1 / 2)) (rel4 t u) D i)
    (hbj : 1 - ε ≤ secMom (lawW t u (1 / 2)) (rel4 t u) D j) : False := by
  set ν := lawW t u (1 / 2)
  set R := rel4 t u
  have hθ : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hν : LawOK ν := lawW_ok hp hθ
  have hr : RelOK R := rel4_ok hp
  have hu : u < 1 := hp.u_lt_one
  have hsupp : ∀ a, ν a ≠ 0 → R a ≤ u := supp_lawW hp (1 / 2)
  have hν0 : ν 0 = 1 / 2 := lawW_half_zero
  have hR0 : R 0 = t := rel4_zero
  have ht0 := hp.t_pos
  have ht1 : t < 1 := hp.t_lt_u.trans hu
  have hε1 : ε ≤ t ^ 2 / 128 := hε.trans (min_le_left _ _)
  have hε2 : ε ≤ (1 - u) / 32 := hε.trans (min_le_right _ _)
  have hu0 : 0 < 1 - u := by linarith
  -- the pointwise inequality
  have key : ∀ ω : Obs ℓ (Fin 4), tZ (cellT R C i j ω) ≤ 5 / 8 * tZ (cellT R C i j ω) +
      (3 * (tI (cellT R C i j ω) ^ 2 / tZ (cellT R C i j ω)) +
        tJ (cellT R C i j ω) ^ 2 / tZ (cellT R C i j ω) + 2 * tCov (cellT R C i j ω)) +
      (errI (cellT R D i j ω) + errI (cellT R D j i ω) + errI (cellT R D i j (shift cs ω)) +
        errI (cellT R D j i (shift cs ω))) := by
    intro ω
    have h1 := two_tables (cellT_nonneg (i := i) (j := j) hr D ω)
      (relab_nonneg (cellT_nonneg (i := i) (j := j) hr D (shift cs ω)) (cs i) (cs j))
    have h2 := tQ_div_le (cellT_nonneg (i := i) (j := j) hr C ω)
    rw [← cellT_split hCD ω] at h1
    have e1 : errJ (cellT R D i j ω) = errI (cellT R D j i ω) := by
      rw [cellT_swap (i := i) (j := j) D ω, errI_swap]
    have e2 : errI (relab (cellT R D i j (shift cs ω)) (cs i) (cs j)) =
        errI (cellT R D i j (shift cs ω)) := errI_relab _ _ _
    have e3 : errJ (relab (cellT R D i j (shift cs ω)) (cs i) (cs j)) =
        errI (cellT R D j i (shift cs ω)) := by
      rw [errJ_relab, cellT_swap (i := i) (j := j) D (shift cs ω), errI_swap]
    rw [e1, e2, e3] at h1
    unfold tCov
    linarith
  have hF := FS_mono hν C key
  simp only [FS_add, FS_smul] at hF
  rw [FS_mass hij hν C] at hF
  -- the χ² part
  have hI := secMom_ge hij hν hr hu hsupp (a₀ := 0) hR0 C
  have hJ := secMom_ge hij.symm hν hr hu hsupp (a₀ := 0) hR0 C
  simp only [FS_add, FS_smul] at hI hJ
  simp only [cellT_swap (i := i) (j := j) C, tI_swap, tZ_swap] at hJ
  rw [hν0] at hI hJ
  have nV : 0 ≤ FS ν C (fun ω => tCov (cellT R C i j ω)) :=
    FS_nonneg hν C fun ω => tCov_nonneg (cellT_nonneg hr C ω)
  have nV' : 0 ≤ FS ν C (fun ω => tCov (swapT (cellT R C i j ω))) :=
    FS_nonneg hν C fun ω => tCov_nonneg fun x => cellT_nonneg hr C ω _
  have ht2 : 0 < t ^ 2 := by positivity
  have ht21 : t ^ 2 < 1 := by nlinarith
  have hε0 : ε ≤ 1 / 128 := by nlinarith
  have p1 : 0 ≤ 1 / 2 * t ^ 2 * FS ν C (fun ω => tCov (cellT R C i j ω)) := by positivity
  have p2 : 0 ≤ 1 / 2 * t ^ 2 * FS ν C (fun ω => tCov (swapT (cellT R C i j ω))) := by
    positivity
  have bI : FS ν C (fun ω => tI (cellT R C i j ω) ^ 2 / tZ (cellT R C i j ω)) ≤ 1 / 128 := by
    linarith
  have bJ : FS ν C (fun ω => tJ (cellT R C i j ω) ^ 2 / tZ (cellT R C i j ω)) ≤ 1 / 128 := by
    linarith
  have bV : FS ν C (fun ω => tCov (cellT R C i j ω)) ≤ 1 / 64 := by
    have nI : 0 ≤ FS ν C (fun ω => tI (cellT R C i j ω) ^ 2 / tZ (cellT R C i j ω)) :=
      FS_nonneg hν C fun ω => tI_sq_div_nonneg _ (cellT_nonneg hr C ω)
    have h1 : 1 / 2 * t ^ 2 * FS ν C (fun ω => tCov (cellT R C i j ω)) ≤ t ^ 2 / 128 := by
      linarith
    by_contra hc
    push_neg at hc
    nlinarith [mul_lt_mul_of_pos_left hc ht2]
  -- the error part
  have err (a b : Fin ℓ) (hab : a ≠ b) (hb : 1 - ε ≤ secMom ν R D a) :
      FS ν C (fun ω => errI (cellT R D a b ω)) ≤ 1 / 64 := by
    have h1 := errI_le hab hν hr hu hsupp D (i := a) (j := b)
    have h2 := FS_le_of_le hν hCD.le (Φ := fun ω => errI (cellT R D a b ω))
      fun ω => errI_nonneg (cellT_nonneg hr D ω)
    have h3 : (1 - u) * FS ν D (fun ω => errI (cellT R D a b ω)) ≤ (1 - u) / 64 := by
      linarith
    have h4 : FS ν D (fun ω => errI (cellT R D a b ω)) ≤ 1 / 64 := by
      by_contra hc; push_neg at hc; nlinarith [mul_lt_mul_of_pos_left hc hu0]
    linarith
  have e1 := err i j hij hbi
  have e2 := err j i hij.symm hbj
  have s3 := FS_shift ν C cs (fun ω => errI (cellT R D i j ω))
  have s4 := FS_shift ν C cs (fun ω => errI (cellT R D j i ω))
  linarith

end ParityCount
end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
