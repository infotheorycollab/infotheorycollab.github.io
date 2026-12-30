import InfoTheory.PaperProofs.MrdAgreementProcessSupport.Grassmannian

/-!
# Fourier Analysis on MRD Codes and Lemma 1 (`lem:energy`)

Establishes:
- Explicit trace pairing on rectangular linear maps, cyclicity, and nondegeneracy.
- Existence of nontrivial additive characters on any finite field `F` and orthogonality.
- Character vanishing for MRD codes on test maps of rank `1 ≤ rank D ≤ k` (eq. `eq:zero`).
- Output uniformity: for any surjection `J₀ : F^m →ₗ F^k`, `J₀ ∘ B` is uniform on `Hom(F^n, F^k)`.
- **Lemma 1** (`lem:energy`): vanishing of `b_P(F)` for `0 < rank P < t` and injective `F`,
  max second-moment bound `M_P ≤ q^{-nk}`, and total energy bound `∑_{rank P = t} M_P ≤ Q - 1`.
-/

namespace InfoTheory.PaperProofs.MrdAgreementProcess

open scoped BigOperators
open Classical

section TraceAndCharacters

variable {F : Type*} [Field F]

/-- Trace of an endomorphism `A : F^n →ₗ F^n`, defined as `∑ i, A(e_i)_i`. -/
def linTrace {n : ℕ} (A : LinMap F n n) : F :=
  ∑ i : Fin n, A (Pi.single i 1) i

lemma linTrace_zero {n : ℕ} : linTrace (0 : LinMap F n n) = 0 := by
  simp [linTrace]

lemma linTrace_add {n : ℕ} (A B : LinMap F n n) :
    linTrace (A + B) = linTrace A + linTrace B := by
  simp [linTrace, Finset.sum_add_distrib]

lemma linTrace_neg {n : ℕ} (A : LinMap F n n) :
    linTrace (-A) = -linTrace A := by
  simp [linTrace]

lemma linTrace_sub {n : ℕ} (A B : LinMap F n n) :
    linTrace (A - B) = linTrace A - linTrace B := by
  simp [linTrace, Finset.sum_sub_distrib]

lemma linTrace_smul {n : ℕ} (c : F) (A : LinMap F n n) :
    linTrace (c • A) = c * linTrace A := by
  simp [linTrace, Finset.mul_sum]

/-- Cyclicity of trace: `tr(A ∘ B) = tr(B ∘ A)` for rectangular maps `A : F^m →ₗ F^n`, `B : F^n →ₗ F^m`. -/
lemma linTrace_comp_comm {n m : ℕ} (A : LinMap F m n) (B : LinMap F n m) :
    linTrace (A.comp B) = linTrace (B.comp A) := by
  unfold linTrace
  have hL : ∀ i : Fin n, (A.comp B) (Pi.single i 1) i =
      ∑ j : Fin m, B (Pi.single i 1) j * A (Pi.single j 1) i := by
    intro i
    have hv : B (Pi.single i 1) = ∑ j : Fin m, B (Pi.single i 1) j • Pi.single j 1 := by
      ext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [Pi.single_eq_of_ne (Ne.symm hjk)]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    change A (B (Pi.single i 1)) i = _
    conv_lhs => rw [hv, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [map_smul, Pi.smul_apply, smul_eq_mul]
  have hR : ∀ j : Fin m, (B.comp A) (Pi.single j 1) j =
      ∑ i : Fin n, A (Pi.single j 1) i * B (Pi.single i 1) j := by
    intro j
    have hv : A (Pi.single j 1) = ∑ i : Fin n, A (Pi.single j 1) i • Pi.single i 1 := by
      ext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        simp [Pi.single_eq_of_ne (Ne.symm hik)]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    change B (A (Pi.single j 1)) j = _
    conv_lhs => rw [hv, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [map_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Nondegeneracy of the trace pairing: if `D : F^m →ₗ F^n` is nonzero, there exists
`B : F^n →ₗ F^m` with `tr(D ∘ B) ≠ 0`. -/
lemma exists_linTrace_comp_ne_zero {n m : ℕ} {D : LinMap F m n} (hD : D ≠ 0) :
    ∃ B : LinMap F n m, linTrace (D.comp B) ≠ 0 := by
  have hex : ∃ (j₀ : Fin m) (i₀ : Fin n), D (Pi.single j₀ 1) i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hD
    apply LinearMap.ext
    intro y
    have hy : y = ∑ j : Fin m, y j • Pi.single j 1 := by
      ext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hy, map_sum]
    ext i
    rw [Finset.sum_apply]
    simp [map_smul, hall]
  obtain ⟨j₀, i₀, hne⟩ := hex
  let B : LinMap F n m :=
    { toFun := fun x => x i₀ • Pi.single j₀ 1
      map_add' := fun x y => by simp [add_smul]
      map_smul' := fun c x => by simp [mul_smul] }
  refine ⟨B, ?_⟩
  have htr : linTrace (D.comp B) = D (Pi.single j₀ 1) i₀ := by
    unfold linTrace
    rw [Finset.sum_eq_single i₀]
    · simp [B]
    · intro i _ hii₀
      have h0 : (Pi.single i (1 : F) : Fin n → F) i₀ = 0 :=
        Pi.single_eq_of_ne (Ne.symm hii₀) 1
      simp [B, h0]
    · intro hi₀
      exact absurd (Finset.mem_univ i₀) hi₀
  rw [htr]
  exact hne

/-- Any additive character `χ : AddChar F ℂ` on a finite field takes values on the unit circle. -/
lemma addChar_norm_eq_one [Fintype F] (χ : AddChar F ℂ) (x : F) : ‖χ x‖ = 1 := by
  have hpow : (χ x) ^ (Fintype.card F) = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
  have hnorm : ‖χ x‖ ^ (Fintype.card F) = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < Fintype.card F := Fintype.card_pos
  have hnn : 0 ≤ ‖χ x‖ := norm_nonneg _
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖χ x‖ ^ (Fintype.card F) < 1 ^ (Fintype.card F) :=
      pow_lt_pow_left₀ hlt hnn (by omega)
    rw [one_pow] at this
    linarith
  · have : 1 ^ (Fintype.card F) < ‖χ x‖ ^ (Fintype.card F) :=
      pow_lt_pow_left₀ hgt (by norm_num) (by omega)
    rw [one_pow] at this
    linarith

lemma addChar_star_eq_neg [Fintype F] (χ : AddChar F ℂ) (x : F) :
    starRingEnd ℂ (χ x) = χ (-x) := by
  have hmul : χ x * χ (-x) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hnorm : ‖χ x‖ = 1 := addChar_norm_eq_one χ x
  have hmul' : χ x * starRingEnd ℂ (χ x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hne : χ x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  exact mul_left_cancel₀ hne (hmul'.trans hmul.symm)

/-- Orthogonality of a nontrivial additive character composed with a nonzero linear functional. -/
lemma sum_addChar_linearMap_eq_zero [Fintype F] {M : Type*} [AddCommGroup M] [Module F M]
    [Fintype M] (χ : AddChar F ℂ) (hχ : ∃ a : F, χ a ≠ 1)
    (φ : M →ₗ[F] F) (hφ : φ ≠ 0) :
    ∑ x : M, χ (φ x) = 0 := by
  obtain ⟨a, ha⟩ := hχ
  have hex : ∃ x₀ : M, φ x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hφ (LinearMap.ext hall)
  obtain ⟨x₀, hx₀⟩ := hex
  let y : M := (a * (φ x₀)⁻¹) • x₀
  have hφy : φ y = a := by
    simp [y, map_smul, smul_eq_mul, inv_mul_cancel_right₀ hx₀]
  have hshift : χ a * ∑ x : M, χ (φ x) = ∑ x : M, χ (φ x) := by
    rw [Finset.mul_sum]
    have h1 : ∑ x : M, χ a * χ (φ x) = ∑ x : M, χ (φ (y + x)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_add, hφy, AddChar.map_add_eq_mul]
    rw [h1]
    exact Fintype.sum_equiv (Equiv.addLeft y) _ _ (fun _ => rfl)
  have hmul0 : (χ a - 1) * ∑ x : M, χ (φ x) = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr ha)

/-- Orthogonality of trace characters on `LinMap F m n`:
`∑ D : F^m →ₗ F^n, χ(tr(D ∘ B)) = |Hom(F^m, F^n)|` if `B = 0`, else `0`. -/
lemma sum_addChar_linTrace [Fintype F] {n m : ℕ} (χ : AddChar F ℂ) (hχ : ∃ a : F, χ a ≠ 1)
    (B : LinMap F n m) :
    ∑ D : LinMap F m n, χ (linTrace (D.comp B)) =
      if B = 0 then (Fintype.card (LinMap F m n) : ℂ) else 0 := by
  by_cases hB : B = 0
  · simp [hB, linTrace_zero]
  · simp only [hB, ↓reduceIte]
    let φ : LinMap F m n →ₗ[F] F :=
      { toFun := fun D => linTrace (D.comp B)
        map_add' := fun D₁ D₂ => by
          change linTrace ((D₁ + D₂).comp B) = _
          rw [LinearMap.add_comp, linTrace_add]
        map_smul' := fun c D => by
          change linTrace ((c • D).comp B) = _
          rw [LinearMap.smul_comp, linTrace_smul]
          rfl }
    have hφ : φ ≠ 0 := by
      obtain ⟨D, hD⟩ := exists_linTrace_comp_ne_zero hB
      intro h0
      have := LinearMap.congr_fun h0 D
      change linTrace (D.comp B) = 0 at this
      rw [linTrace_comp_comm] at this
      exact hD this
    exact sum_addChar_linearMap_eq_zero χ hχ φ hφ

/-- Existence of a nontrivial additive character on any finite field `F` (via `ZMod (ringChar F)`
and a nonzero `F_p`-linear functional `F → ZMod p`). -/
lemma exists_nontrivial_addChar [Fintype F] : ∃ χ : AddChar F ℂ, ∃ a : F, χ a ≠ 1 := by
  let p := ringChar F
  have : Fact (Nat.Prime p) := ⟨CharP.char_is_prime F p⟩
  have hp_pos : 0 < p := Nat.Prime.pos Fact.out
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  -- Pick a nonzero `ZMod p`-linear functional `ψ : F →ₗ[ZMod p] ZMod p` with `ψ 1 = 1`.
  have h1ne : (1 : F) ≠ 0 := one_ne_zero
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (Submodule.span (ZMod p) {(1 : F)})
  let mkLine : (ZMod p) ≃ₗ[ZMod p] (Submodule.span (ZMod p) {(1 : F)}) :=
    LinearEquiv.ofBijective
      ((LinearMap.toSpanSingleton (ZMod p) F (1 : F)).codRestrict _
        (fun c => Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton (1 : F)))))
      ⟨fun c₁ c₂ h => by
        have h1 : c₁ • (1 : F) = c₂ • (1 : F) := congrArg Subtype.val h
        have h2 : (c₁ - c₂) • (1 : F) = 0 := by rw [sub_smul, h1, sub_self]
        rcases smul_eq_zero.mp h2 with hc | h0
        · exact sub_eq_zero.mp hc
        · exact absurd h0 h1ne,
      fun ⟨y, hy⟩ => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        exact ⟨c, Subtype.ext rfl⟩⟩
  let ψ : F →ₗ[ZMod p] ZMod p :=
    (mkLine.symm.toLinearMap.comp (LinearMap.fst (ZMod p) _ _)).comp
      (Submodule.prodEquivOfIsCompl _ K hK).symm.toLinearMap
  have hψ1 : ψ 1 = 1 := by
    have hpre : (Submodule.prodEquivOfIsCompl (Submodule.span (ZMod p) {(1 : F)}) K hK).symm 1 =
        (⟨1, Submodule.subset_span (Set.mem_singleton 1)⟩, 0) := by
      apply (Submodule.prodEquivOfIsCompl _ K hK).injective
      rw [LinearEquiv.apply_symm_apply]
      change (1 : F) = (1 : F) + 0
      simp
    have hmk : mkLine 1 = ⟨1, Submodule.subset_span (Set.mem_singleton 1)⟩ := by
      apply Subtype.ext; change (1 : ZMod p) • (1 : F) = 1; simp
    change mkLine.symm ((Submodule.prodEquivOfIsCompl _ K hK).symm 1).1 = 1
    rw [hpre, ← hmk]
    exact mkLine.symm_apply_apply 1
  -- Define `χ(x) = exp(2πi * (ψ x).val / p)`.
  let χ : AddChar F ℂ :=
    { toFun := fun x => Complex.exp (2 * Real.pi * Complex.I * ((ψ x).val : ℂ) / (p : ℂ))
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by
        rw [← Complex.exp_add]
        have hmod : ((ψ (x + y)).val : ℤ) ≡ ((ψ x).val : ℤ) + ((ψ y).val : ℤ) [ZMOD p] := by
          rw [map_add, ZMod.val_add]
          exact_mod_cast (Nat.mod_modEq ((ψ x).val + (ψ y).val) p)
        obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod.symm
        have hkC : (((ψ (x + y)).val : ℂ) - (((ψ x).val : ℂ) + ((ψ y).val : ℂ))) =
            (p : ℂ) * (k : ℂ) := by
          have := congrArg (Int.cast (R := ℂ)) hk
          push_cast at this
          exact this
        have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hp_pos)
        have hdiff :
            2 * Real.pi * Complex.I * ((ψ (x + y)).val : ℂ) / (p : ℂ) -
            (2 * Real.pi * Complex.I * ((ψ x).val : ℂ) / (p : ℂ) +
             2 * Real.pi * Complex.I * ((ψ y).val : ℂ) / (p : ℂ)) =
            (k : ℂ) * (2 * Real.pi * Complex.I) := by
          have h1 : 2 * Real.pi * Complex.I * ((ψ (x + y)).val : ℂ) / (p : ℂ) -
              (2 * Real.pi * Complex.I * ((ψ x).val : ℂ) / (p : ℂ) +
               2 * Real.pi * Complex.I * ((ψ y).val : ℂ) / (p : ℂ)) =
              2 * Real.pi * Complex.I *
                (((ψ (x + y)).val : ℂ) - (((ψ x).val : ℂ) + ((ψ y).val : ℂ))) / (p : ℂ) := by
            ring
          rw [h1, hkC]
          field_simp [hp_ne]
        have hadd :
            2 * Real.pi * Complex.I * ((ψ (x + y)).val : ℂ) / (p : ℂ) =
            (2 * Real.pi * Complex.I * ((ψ x).val : ℂ) / (p : ℂ) +
             2 * Real.pi * Complex.I * ((ψ y).val : ℂ) / (p : ℂ)) +
            (k : ℂ) * (2 * Real.pi * Complex.I) :=
          eq_add_of_sub_eq' hdiff
        rw [hadd, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one] }
  refine ⟨χ, 1, ?_⟩
  change Complex.exp (2 * Real.pi * Complex.I * ((ψ 1).val : ℂ) / (p : ℂ)) ≠ 1
  rw [hψ1, ZMod.val_one]
  intro heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨k, hk⟩ := heq
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hp_pos)
  have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h1 : (2 * Real.pi * Complex.I : ℂ) * (1 / (p : ℂ)) = (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by
    push_cast at hk
    ring_nf at hk ⊢
    exact hk
  have h2 : (1 : ℂ) / (p : ℂ) = (k : ℂ) := mul_left_cancel₀ hpi_ne h1
  have h3 : (1 : ℂ) = (k : ℂ) * (p : ℂ) := (div_eq_iff hp_ne).mp h2
  have h4 : (1 : ℤ) = k * (p : ℤ) := by exact_mod_cast h3
  have hp2 : 2 ≤ p := Nat.Prime.two_le Fact.out
  have hdvd : (p : ℤ) ∣ 1 := ⟨k, by linarith⟩
  have hle : p ≤ 1 := by
    have := Int.le_of_dvd (by norm_num) hdvd
    omega
  omega

end TraceAndCharacters

section MRDFourier

variable {F : Type*} [Field F] [Fintype F]

/-- Equation `eq:zero`: for an MRD code `C`, a nontrivial character `χ`, and `D : F^m →ₗ F^n`
with `1 ≤ rank D ≤ k`, `∑_{B ∈ C} χ(tr(D ∘ B)) = 0`. -/
lemma mrd_char_sum_eq_zero {n m k : ℕ} {C : Finset (LinMap F n m)} (hC : IsMRDCode k C)
    (hk : k ≤ n) (χ : AddChar F ℂ) (hχ : ∃ a : F, χ a ≠ 1)
    {D : LinMap F m n} (hD1 : 1 ≤ mapRank D) (hDk : mapRank D ≤ k) :
    ∑ B ∈ C, χ (linTrace (D.comp B)) = 0 := by
  -- Abstract `U = LinearMap.range D` so `U` has a single canonical `Fintype` instance.
  have hDne : D ≠ 0 := by
    intro h0
    have : mapRank D = 0 := by simp [mapRank, h0]
    omega
  generalize hUeq : LinearMap.range D = U
  let j : ℕ := Module.finrank F U
  have hUdim : Module.finrank F U = j := rfl
  have hjk : j ≤ k := by
    have : Module.finrank F U = mapRank D := by rw [← hUeq]; rfl
    omega
  -- Define the linear functional `L : (U →ₗ F^m) →ₗ F` by `L(f) = ∑ r, f(D e_r)_r`.
  let L : (U →ₗ[F] (Fin m → F)) →ₗ[F] F :=
    { toFun := fun f => ∑ r : Fin m, f ⟨D (Pi.single r 1), hUeq ▸ LinearMap.mem_range_self D _⟩ r
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.mul_sum] }
  have hLB : ∀ B : LinMap F n m, linTrace (D.comp B) = L (B.domRestrict U) := by
    intro B
    rw [linTrace_comp_comm]
    simp [linTrace, L]
  have hLne : L ≠ 0 := by
    obtain ⟨B, hB⟩ := exists_linTrace_comp_ne_zero hDne
    intro h0
    have := LinearMap.congr_fun h0 (B.domRestrict U)
    rw [← hLB B] at this
    exact hB this
  -- Group the sum over `B ∈ C` by `f = B.domRestrict U`.
  have hgroup : ∑ B ∈ C, χ (linTrace (D.comp B)) =
      ∑ f : (U →ₗ[F] (Fin m → F)),
        ((C.filter (fun B => B.domRestrict U = f)).card : ℂ) * χ (L f) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun B : LinMap F n m => B.domRestrict U)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hcongr : ∑ B ∈ C.filter (fun B => B.domRestrict U = f), χ (linTrace (D.comp B)) =
        ∑ _B ∈ C.filter (fun B => B.domRestrict U = f), χ (L f) := by
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [hLB B, (Finset.mem_filter.mp hB).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hgroup]
  have hcard : ∀ f : (U →ₗ[F] (Fin m → F)),
      (C.filter (fun B => B.domRestrict U = f)).card = (Fintype.card F ^ m) ^ (k - j) :=
    fun f => mrd_card_extensions hC hk hUdim hjk f
  have hrew : ∑ f : (U →ₗ[F] (Fin m → F)),
        ((C.filter (fun B => B.domRestrict U = f)).card : ℂ) * χ (L f) =
      ∑ f : (U →ₗ[F] (Fin m → F)),
        (((Fintype.card F ^ m) ^ (k - j) : ℕ) : ℂ) * χ (L f) :=
    Finset.sum_congr rfl fun f _ => by rw [hcard f]
  rw [hrew, ← Finset.mul_sum, sum_addChar_linearMap_eq_zero χ hχ L hLne, mul_zero]

/-- Output uniformity of MRD codes: for any surjection `J₀ : F^m →ₗ F^k` (`rank J₀ = k`)
and any target `T : F^n →ₗ F^k`, the number of codewords `B ∈ C` with `J₀ ∘ B = T`
satisfies `|(C.filter (J₀ ∘ B = T))| * q^{nk} = |C|`. -/
lemma mrd_output_uniform_card {n m k : ℕ} {C : Finset (LinMap F n m)} (hC : IsMRDCode k C)
    (hk : k ≤ n) {J₀ : LinMap F m k} (hJ₀ : mapRank J₀ = k) (T : LinMap F n k) :
    (C.filter (fun B => J₀.comp B = T)).card * Fintype.card F ^ (n * k) = C.card := by
  obtain ⟨χ, hχ⟩ := exists_nontrivial_addChar (F := F)
  -- Fourier inversion over `D₀ : F^k →ₗ F^n`:
  have hcard_hom : Fintype.card (LinMap F k n) = Fintype.card F ^ (n * k) := by
    rw [card_linMap, ← pow_mul]
  suffices hC_eq : ((C.filter (fun B => J₀.comp B = T)).card : ℂ) *
      (Fintype.card (LinMap F k n) : ℂ) = (C.card : ℂ) by
    rw [hcard_hom] at hC_eq
    exact_mod_cast hC_eq
  -- Compute `∑ B ∈ C, ∑ D₀ : F^k →ₗ F^n, χ(tr(D₀ ∘ (J₀ ∘ B - T)))` two ways.
  have hLHS : ∑ B ∈ C, ∑ D₀ : LinMap F k n, χ (linTrace (D₀.comp (J₀.comp B - T))) =
      ((C.filter (fun B => J₀.comp B = T)).card : ℂ) * (Fintype.card (LinMap F k n) : ℂ) := by
    have hinner : ∀ B ∈ C,
        ∑ D₀ : LinMap F k n, χ (linTrace (D₀.comp (J₀.comp B - T))) =
          if J₀.comp B = T then (Fintype.card (LinMap F k n) : ℂ) else 0 := by
      intro B _
      rw [sum_addChar_linTrace χ hχ (J₀.comp B - T)]
      simp [sub_eq_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
      add_zero, nsmul_eq_mul]
  have hRHS : ∑ B ∈ C, ∑ D₀ : LinMap F k n, χ (linTrace (D₀.comp (J₀.comp B - T))) = (C.card : ℂ) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single (0 : LinMap F k n)]
    · simp [linTrace_zero]
    · intro D₀ _ hD₀ne
      -- Factor out `χ(-tr(D₀ ∘ T))` and use `mrd_char_sum_eq_zero` for `D = D₀ ∘ J₀`.
      have hfactor : ∑ B ∈ C, χ (linTrace (D₀.comp (J₀.comp B - T))) =
          χ (-linTrace (D₀.comp T)) * ∑ B ∈ C, χ (linTrace ((D₀.comp J₀).comp B)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [LinearMap.comp_sub, linTrace_sub, sub_eq_neg_add, AddChar.map_add_eq_mul,
          LinearMap.comp_assoc]
      rw [hfactor]
      -- Since `J₀` is surjective (`rank J₀ = k`), `range (D₀ ∘ J₀) = range D₀`.
      have hJ₀_surj : Function.Surjective J₀ := by
        have htop : LinearMap.range J₀ = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [Module.finrank_fin_fun]
          exact hJ₀
        exact LinearMap.range_eq_top.mp htop
      have hrange : LinearMap.range (D₀.comp J₀) = LinearMap.range D₀ := by
        ext v
        constructor
        · rintro ⟨x, rfl⟩; exact ⟨J₀ x, rfl⟩
        · rintro ⟨y, rfl⟩
          obtain ⟨x, rfl⟩ := hJ₀_surj y
          exact ⟨x, rfl⟩
      have hrk_eq : mapRank (D₀.comp J₀) = mapRank D₀ := by
        unfold mapRank
        rw [hrange]
      have hD1 : 1 ≤ mapRank (D₀.comp J₀) := by
        rw [hrk_eq]
        by_contra h0
        have hr0 : Module.finrank F (LinearMap.range D₀) = 0 := by
          unfold mapRank at h0; omega
        have hbot : LinearMap.range D₀ = ⊥ := Submodule.finrank_eq_zero.mp hr0
        exact hD₀ne (LinearMap.range_eq_bot.mp hbot)
      have hDk : mapRank (D₀.comp J₀) ≤ k := by
        rw [hrk_eq]
        unfold mapRank
        have := LinearMap.finrank_range_le D₀
        simpa [Module.finrank_fin_fun] using this
      rw [mrd_char_sum_eq_zero hC hk χ hχ hD1 hDk, mul_zero]
    · intro h0
      exact absurd (Finset.mem_univ 0) h0
  exact hLHS.symm.trans hRHS

/-- Fourier coefficient `b_P(F) = E_{B ∈ C} χ(tr(P B F))`. -/
noncomputable def bP {n m t : ℕ} (χ : AddChar F ℂ) (C : Finset (LinMap F n m))
    (P : LinMap F m t) (Fmap : LinMap F t n) : ℂ :=
  (1 / (C.card : ℂ)) * ∑ B ∈ C, χ (linTrace ((P.comp B).comp Fmap))

/-- Injection-weighted magnitude `g_P(F) = 1_{F injective} |b_P(F)|`. -/
noncomputable def gP {n m t : ℕ} (χ : AddChar F ℂ) (C : Finset (LinMap F n m))
    (P : LinMap F m t) (Fmap : LinMap F t n) : ℝ :=
  if Function.Injective Fmap then ‖bP χ C P Fmap‖ else 0

/-- Second moment `M_P = E_F g_P(F)^2` over all linear maps `F : F^t →ₗ F^n`. -/
noncomputable def MP {n m t : ℕ} (χ : AddChar F ℂ) (C : Finset (LinMap F n m))
    (P : LinMap F m t) : ℝ :=
  (1 / (Fintype.card (LinMap F t n) : ℝ)) * ∑ Fmap : LinMap F t n, (gP χ C P Fmap) ^ 2

/-- **Lemma 1, part (a)** (`lem:energy`): If `F : F^t →ₗ F^n` is injective and `0 < rank P < t`
(with `t = k + 1`), then `b_P(F) = 0`. -/
lemma lemma1_vanishing {n m k : ℕ} {C : Finset (LinMap F n m)} (hC : IsMRDCode k C)
    (hk : k < n) (χ : AddChar F ℂ) (hχ : ∃ a : F, χ a ≠ 1)
    {P : LinMap F m (k + 1)} {Fmap : LinMap F (k + 1) n}
    (hFinj : Function.Injective Fmap) (hP1 : 0 < mapRank P) (hPt : mapRank P < k + 1) :
    bP χ C P Fmap = 0 := by
  unfold bP
  have hcyc : ∀ B ∈ C, linTrace ((P.comp B).comp Fmap) = linTrace ((Fmap.comp P).comp B) := by
    intro B _
    rw [linTrace_comp_comm, LinearMap.comp_assoc]
  rw [Finset.sum_congr rfl (fun B hB => by rw [hcyc B hB])]
  have hrk : mapRank (Fmap.comp P) = mapRank P := by
    unfold mapRank
    rw [LinearMap.range_comp]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Fmap hFinj (LinearMap.range P))).symm
  have h1 : 1 ≤ mapRank (Fmap.comp P) := by omega
  have h2 : mapRank (Fmap.comp P) ≤ k := by omega
  rw [mrd_char_sum_eq_zero hC (le_of_lt hk) χ hχ h1 h2, mul_zero]

/-- **Lemma 1, part (b)** (`lem:energy`): For every surjection `P : F^m →ₗ F^t` (`rank P = t`,
where `t = k + 1`), `M_P ≤ q^{-nk}`. -/
lemma lemma1_max_MP {n m k : ℕ} {C : Finset (LinMap F n m)} (hC : IsMRDCode k C)
    (hk : k < n) (χ : AddChar F ℂ) (hχ : ∃ a : F, χ a ≠ 1)
    {P : LinMap F m (k + 1)} (hP : mapRank P = k + 1) :
    MP χ C P ≤ (Fintype.card F : ℝ) ^ (-((n * k : ℕ) : ℤ)) := by
  let t := k + 1
  have hCpos : 0 < C.card := Finset.card_pos.mpr (mrd_nonempty hC)
  have hCne : (C.card : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hCpos)
  have hFpos : 0 < Fintype.card (LinMap F t n) := Fintype.card_pos
  have hFne : (Fintype.card (LinMap F t n) : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hFpos)
  -- Step 1: Drop the injection indicator: `M_P ≤ E_F ‖b_P(F)‖^2`.
  have hdrop : MP χ C P ≤
      (1 / (Fintype.card (LinMap F t n) : ℝ)) * ∑ Fmap : LinMap F t n, ‖bP χ C P Fmap‖ ^ 2 := by
    unfold MP
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum fun Fmap _ => ?_
    unfold gP
    split_ifs
    · exact le_rfl
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact sq_nonneg _
  -- Step 2: Parseval in the unrestricted `F`:
  -- `E_F ‖b_P(F)‖^2 = (1 / |C|^2) * |{(B, B') ∈ C × C : P ∘ B = P ∘ B'}|`.
  have hparseval :
      ((1 / (Fintype.card (LinMap F t n) : ℝ)) * ∑ Fmap : LinMap F t n, ‖bP χ C P Fmap‖ ^ 2 : ℝ) =
      ((∑ B ∈ C, (C.filter (fun B' => P.comp B' = P.comp B)).card : ℕ) : ℝ) / ((C.card : ℝ) ^ 2) := by
    suffices hsumR : ∑ Fmap : LinMap F t n, ‖bP χ C P Fmap‖ ^ 2 =
        (Fintype.card (LinMap F t n) : ℝ) *
          (((∑ B ∈ C, (C.filter (fun B' => P.comp B' = P.comp B)).card : ℕ) : ℝ) / ((C.card : ℝ) ^ 2)) by
      rw [hsumR, ← mul_assoc, one_div_mul_cancel hFne, one_mul]
    suffices hCeq :
        (∑ Fmap : LinMap F t n, (‖bP χ C P Fmap‖ ^ 2 : ℂ)) =
        ((Fintype.card (LinMap F t n) : ℝ) *
          (((∑ B ∈ C, (C.filter (fun B' => P.comp B' = P.comp B)).card : ℕ) : ℝ) / ((C.card : ℝ) ^ 2)) : ℝ) by
      have hcast : ((∑ Fmap : LinMap F t n, ‖bP χ C P Fmap‖ ^ 2 : ℝ) : ℂ) =
          ∑ Fmap : LinMap F t n, (‖bP χ C P Fmap‖ ^ 2 : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun _ _ => Complex.ofReal_pow _ 2
      rw [← hcast] at hCeq
      exact Complex.ofReal_injective hCeq
    -- Expand `‖b_P(F)‖^2 = b_P(F) * conj(b_P(F))`.
    have hnorm : ∀ Fmap : LinMap F t n,
        (‖bP χ C P Fmap‖ ^ 2 : ℂ) =
          (1 / (C.card : ℂ) ^ 2) *
            ∑ B ∈ C, ∑ B' ∈ C, χ (linTrace (Fmap.comp (P.comp (B - B')))) := by
      intro Fmap
      have h1 : (‖bP χ C P Fmap‖ ^ 2 : ℂ) = bP χ C P Fmap * starRingEnd ℂ (bP χ C P Fmap) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        norm_cast
      rw [h1]
      unfold bP
      simp only [map_mul, map_div₀, map_one, map_natCast, map_sum, addChar_star_eq_neg]
      rw [show (1 / (C.card : ℂ) * ∑ B ∈ C, χ (linTrace ((P.comp B).comp Fmap))) *
          (1 / (C.card : ℂ) * ∑ B' ∈ C, χ (-linTrace ((P.comp B').comp Fmap))) =
          (1 / (C.card : ℂ) ^ 2) *
          ((∑ B ∈ C, χ (linTrace ((P.comp B).comp Fmap))) *
           (∑ B' ∈ C, χ (-linTrace ((P.comp B').comp Fmap)))) by ring]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B' _ => ?_
      rw [← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← linTrace_sub, ← LinearMap.sub_comp,
        ← LinearMap.comp_sub, linTrace_comp_comm]
    simp_rw [hnorm]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hswap : ∑ B ∈ C, ∑ Fmap : LinMap F t n, ∑ B' ∈ C, χ (linTrace (Fmap.comp (P.comp (B - B')))) =
        ∑ B ∈ C, ∑ B' ∈ C, ∑ Fmap : LinMap F t n, χ (linTrace (Fmap.comp (P.comp (B - B')))) :=
      Finset.sum_congr rfl fun B _ => Finset.sum_comm
    rw [hswap]
    have heval : ∀ B ∈ C, ∑ B' ∈ C, ∑ Fmap : LinMap F t n, χ (linTrace (Fmap.comp (P.comp (B - B')))) =
        ((C.filter (fun B' => P.comp B' = P.comp B)).card : ℂ) * (Fintype.card (LinMap F t n) : ℂ) := by
      intro B _
      have hinner : ∀ B' ∈ C,
          ∑ Fmap : LinMap F t n, χ (linTrace (Fmap.comp (P.comp (B - B')))) =
            if P.comp B' = P.comp B then (Fintype.card (LinMap F t n) : ℂ) else 0 := by
        intro B' _
        rw [sum_addChar_linTrace χ hχ (P.comp (B - B'))]
        have hiff : P.comp (B - B') = 0 ↔ P.comp B' = P.comp B := by
          rw [LinearMap.comp_sub, sub_eq_zero, eq_comm]
        simp [hiff, t]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
        add_zero, nsmul_eq_mul]
    rw [Finset.sum_congr rfl heval, ← Finset.sum_mul]
    push_cast
    ring
  -- Step 3: Compose `P` with the coordinate projection `π : F^{k+1} →ₗ F^k` and apply output uniformity.
  let π : LinMap F t k :=
    { toFun := fun x i => x (Fin.castSucc i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let J₀ : LinMap F m k := π.comp P
  have hJ₀_rank : mapRank J₀ = k := by
    have hPsurj : Function.Surjective P := by
      have htop : LinearMap.range P = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hP)
      exact LinearMap.range_eq_top.mp htop
    have hπsurj : Function.Surjective π := by
      intro y
      refine ⟨Fin.snoc y 0, ?_⟩
      ext i
      simp [π]
    have hsurj : Function.Surjective J₀ := hπsurj.comp hPsurj
    unfold mapRank
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
  have hcoll : ∀ B ∈ C,
      (C.filter (fun B' => P.comp B' = P.comp B)).card * Fintype.card F ^ (n * k) ≤ C.card := by
    intro B _
    have hsub : C.filter (fun B' => P.comp B' = P.comp B) ⊆
        C.filter (fun B' => J₀.comp B' = J₀.comp B) := by
      intro B' hB'
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB').1, ?_⟩
      have hPB := (Finset.mem_filter.mp hB').2
      simp only [J₀, LinearMap.comp_assoc, hPB]
    calc (C.filter (fun B' => P.comp B' = P.comp B)).card * Fintype.card F ^ (n * k)
        ≤ (C.filter (fun B' => J₀.comp B' = J₀.comp B)).card * Fintype.card F ^ (n * k) :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ = C.card := mrd_output_uniform_card hC (le_of_lt hk) hJ₀_rank (J₀.comp B)
  have hsum_le : (∑ B ∈ C, (C.filter (fun B' => P.comp B' = P.comp B)).card) *
      Fintype.card F ^ (n * k) ≤ C.card ^ 2 := by
    rw [Finset.sum_mul, sq]
    calc ∑ B ∈ C, (C.filter (fun B' => P.comp B' = P.comp B)).card * Fintype.card F ^ (n * k)
        ≤ ∑ _B ∈ C, C.card := Finset.sum_le_sum hcoll
      _ = C.card * C.card := by simp
  have hqnk_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (n * k) := by
    exact_mod_cast (pow_pos (Fintype.card_pos (α := F)) (n * k))
  have hbound :
      ((∑ B ∈ C, (C.filter (fun B' => P.comp B' = P.comp B)).card : ℕ) : ℝ) / ((C.card : ℝ) ^ 2) ≤
        (Fintype.card F : ℝ) ^ (-((n * k : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, div_le_iff₀ (by positivity), inv_mul_eq_div,
      le_div_iff₀ hqnk_pos]
    exact_mod_cast hsum_le
  exact le_trans hdrop (hparseval ▸ hbound)

/-- **Lemma 1, part (c)** (`lem:energy`): `∑_{rank P = t} M_P ≤ Q - 1`. -/
lemma lemma1_sum_MP {n m k : ℕ} {C : Finset (LinMap F n m)} (hC : IsMRDCode k C)
    (hk : k < n) (χ : AddChar F ℂ) (hχ : ∃ a : F, χ a ≠ 1) :
    ∑ P ∈ Finset.univ.filter (fun P : LinMap F m (k + 1) => mapRank P = k + 1), MP χ C P ≤
      (Fintype.card F : ℝ) ^ m - 1 := by
  set t := k + 1
  have hCpos : 0 < C.card := Finset.card_pos.mpr (mrd_nonempty hC)
  have hCne : (C.card : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hCpos)
  have hFpos : 0 < Fintype.card (LinMap F t n) := Fintype.card_pos
  have hFne : (Fintype.card (LinMap F t n) : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hFpos)
  -- For any fixed injective `Fmap`, `∑_{P} ‖b_P(Fmap)‖^2 = Q`, and `P = 0` contributes `1`.
  have hfiber : ∀ Fmap : LinMap F t n, Function.Injective Fmap →
      ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t), ‖bP χ C P Fmap‖ ^ 2 ≤
        (Fintype.card F : ℝ) ^ m - 1 := by
    intro Fmap hFinj
    -- First show `∑ P : LinMap F m t, ‖b_P(Fmap)‖^2 = Q`.
    have htotal : ∑ P : LinMap F m t, ‖bP χ C P Fmap‖ ^ 2 = (Fintype.card F : ℝ) ^ m := by
      suffices hCeq : (∑ P : LinMap F m t, (‖bP χ C P Fmap‖ ^ 2 : ℂ)) =
          (((Fintype.card F : ℝ) ^ m : ℝ) : ℂ) by
        have hcast : ((∑ P : LinMap F m t, ‖bP χ C P Fmap‖ ^ 2 : ℝ) : ℂ) =
            ∑ P : LinMap F m t, (‖bP χ C P Fmap‖ ^ 2 : ℂ) := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun _ _ => Complex.ofReal_pow _ 2
        rw [← hcast] at hCeq
        exact Complex.ofReal_injective hCeq
      have hnorm : ∀ P : LinMap F m t,
          (‖bP χ C P Fmap‖ ^ 2 : ℂ) =
            (1 / (C.card : ℂ) ^ 2) *
              ∑ B ∈ C, ∑ B' ∈ C, χ (linTrace (P.comp ((B - B').comp Fmap))) := by
        intro P
        have h1 : (‖bP χ C P Fmap‖ ^ 2 : ℂ) = bP χ C P Fmap * starRingEnd ℂ (bP χ C P Fmap) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
        rw [h1]
        unfold bP
        simp only [map_mul, map_div₀, map_one, map_natCast, map_sum, addChar_star_eq_neg]
        rw [show (1 / (C.card : ℂ) * ∑ B ∈ C, χ (linTrace ((P.comp B).comp Fmap))) *
            (1 / (C.card : ℂ) * ∑ B' ∈ C, χ (-linTrace ((P.comp B').comp Fmap))) =
            (1 / (C.card : ℂ) ^ 2) *
            ((∑ B ∈ C, χ (linTrace ((P.comp B).comp Fmap))) *
             (∑ B' ∈ C, χ (-linTrace ((P.comp B').comp Fmap)))) by ring]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B' _ => ?_
        rw [← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← linTrace_sub, ← LinearMap.sub_comp,
          ← LinearMap.comp_sub, LinearMap.comp_assoc]
      simp_rw [hnorm]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hswap : ∑ B ∈ C, ∑ P : LinMap F m t, ∑ B' ∈ C, χ (linTrace (P.comp ((B - B').comp Fmap))) =
          ∑ B ∈ C, ∑ B' ∈ C, ∑ P : LinMap F m t, χ (linTrace (P.comp ((B - B').comp Fmap))) :=
        Finset.sum_congr rfl fun B _ => Finset.sum_comm
      rw [hswap]
      -- Since `Fmap` is injective, `range Fmap` has dimension `t = k + 1`, so `(B - B') ∘ Fmap = 0 ↔ B = B'`.
      have huniq : ∀ B ∈ C, ∀ B' ∈ C, (B - B').comp Fmap = 0 ↔ B = B' := by
        intro B hB B' hB'
        constructor
        · intro h0
          have hdom : B.domRestrict (LinearMap.range Fmap) = B'.domRestrict (LinearMap.range Fmap) := by
            ext ⟨v, ⟨x, rfl⟩⟩ i
            have hx := LinearMap.congr_fun h0 x
            have hsub : B (Fmap x) - B' (Fmap x) = 0 := by simpa using hx
            exact congrFun (sub_eq_zero.mp hsub) i
          have hdim : Module.finrank F (LinearMap.range Fmap) = k + 1 := by
            rw [LinearMap.finrank_range_of_inj hFinj, Module.finrank_fin_fun]
          exact match_unique hC hk (U := ⟨LinearMap.range Fmap, hdim⟩) hB hB' hdom.symm rfl
        · rintro rfl; simp
      have heval : ∀ B ∈ C,
          ∑ B' ∈ C, ∑ P : LinMap F m t, χ (linTrace (P.comp ((B - B').comp Fmap))) =
            (Fintype.card (LinMap F m t) : ℂ) := by
        intro B hB
        rw [Finset.sum_eq_single B]
        · simp [linTrace_zero]
        · intro B' hB' hne
          rw [sum_addChar_linTrace χ hχ ((B - B').comp Fmap)]
          have hnz : (B - B').comp Fmap ≠ 0 := fun h0 => hne ((huniq B hB B' hB').mp h0).symm
          simp [hnz]
        · intro hnot
          exact absurd hB hnot
      rw [Finset.sum_congr rfl heval, Finset.sum_const, nsmul_eq_mul]
      have hcardP : (Fintype.card (LinMap F m t) : ℂ) = ((Fintype.card F : ℂ) ^ m) ^ t := by
        have h1 := card_linMap (F := F) m t
        have h2 : (Fintype.card F ^ t) ^ m = (Fintype.card F ^ m) ^ t := by
          rw [← pow_mul, ← pow_mul, mul_comm]
        rw [h2] at h1
        exact_mod_cast h1
      have hcardC : (C.card : ℂ) = ((Fintype.card F : ℂ) ^ m) ^ k := by
        exact_mod_cast hC.1
      rw [hcardP, hcardC]
      have hQne : ((Fintype.card F : ℂ) ^ m) ≠ 0 := by
        exact pow_ne_zero m (by exact_mod_cast (ne_of_gt (Fintype.card_pos (α := F))))
      have hQkne : ((Fintype.card F : ℂ) ^ m) ^ k ≠ 0 := pow_ne_zero k hQne
      change (1 / (((Fintype.card F : ℂ) ^ m) ^ k) ^ 2) *
        ((((Fintype.card F : ℂ) ^ m) ^ k) * ((Fintype.card F : ℂ) ^ m) ^ (k + 1)) =
        (((Fintype.card F : ℝ) ^ m : ℝ) : ℂ)
      rw [Complex.ofReal_pow, Complex.ofReal_natCast, pow_succ]
      field_simp [hQne, hQkne]
      ring
    -- Subtract the `P = 0` term, which equals `1` and is not in the `rank P = t` filter (`t = k + 1 ≥ 1`).
    have h0not : (0 : LinMap F m t) ∉ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t) := by
      intro hmem
      have h0 : mapRank (0 : LinMap F m t) = t := (Finset.mem_filter.mp hmem).2
      have hr0 : LinearMap.range (0 : LinMap F m t) = ⊥ := LinearMap.range_zero
      rw [mapRank, hr0, finrank_bot] at h0
      omega
    have hsub : insert (0 : LinMap F m t)
        (Finset.univ.filter (fun P : LinMap F m t => mapRank P = t)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hle : ∑ P ∈ insert (0 : LinMap F m t)
        (Finset.univ.filter (fun P : LinMap F m t => mapRank P = t)), ‖bP χ C P Fmap‖ ^ 2 ≤
        ∑ P : LinMap F m t, ‖bP χ C P Fmap‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun P _ _ => sq_nonneg (‖bP χ C P Fmap‖))
    rw [Finset.sum_insert h0not, htotal] at hle
    have hb0 : ‖bP χ C (0 : LinMap F m t) Fmap‖ ^ 2 = 1 := by
      unfold bP
      simp only [LinearMap.zero_comp, linTrace_zero, AddChar.map_zero_eq_one, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      have hCneC : (C.card : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hCpos)
      rw [one_div_mul_cancel hCneC, norm_one, one_pow]
    linarith
  -- Average `hfiber` over all `Fmap : LinMap F t n`.
  unfold MP
  rw [← Finset.mul_sum, Finset.sum_comm]
  have havg : ∑ Fmap : LinMap F t n,
      ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t), (gP χ C P Fmap) ^ 2 ≤
      (Fintype.card (LinMap F t n) : ℝ) * ((Fintype.card F : ℝ) ^ m - 1) := by
    calc ∑ Fmap : LinMap F t n,
          ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t), (gP χ C P Fmap) ^ 2
        ≤ ∑ _Fmap : LinMap F t n, ((Fintype.card F : ℝ) ^ m - 1) := by
          refine Finset.sum_le_sum fun Fmap _ => ?_
          by_cases hFinj : Function.Injective Fmap
          · have hcongr : ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t),
                (gP χ C P Fmap) ^ 2 =
                ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t),
                  ‖bP χ C P Fmap‖ ^ 2 :=
              Finset.sum_congr rfl fun P _ => by simp [gP, hFinj]
            rw [hcongr]
            exact hfiber Fmap hFinj
          · have h0 : ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t),
                (gP χ C P Fmap) ^ 2 = 0 :=
              Finset.sum_eq_zero fun P _ => by simp [gP, hFinj]
            rw [h0]
            have hQ1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ m :=
              one_le_pow₀ (by exact_mod_cast (le_of_lt (Fintype.one_lt_card (α := F))))
            linarith
      _ = (Fintype.card (LinMap F t n) : ℝ) * ((Fintype.card F : ℝ) ^ m - 1) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc (1 / (Fintype.card (LinMap F t n) : ℝ)) *
        ∑ Fmap : LinMap F t n,
          ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t), (gP χ C P Fmap) ^ 2
      ≤ (1 / (Fintype.card (LinMap F t n) : ℝ)) *
          ((Fintype.card (LinMap F t n) : ℝ) * ((Fintype.card F : ℝ) ^ m - 1)) :=
        mul_le_mul_of_nonneg_left havg (by positivity)
    _ = (Fintype.card F : ℝ) ^ m - 1 := by field_simp [hFne]

end MRDFourier

end InfoTheory.PaperProofs.MrdAgreementProcess
