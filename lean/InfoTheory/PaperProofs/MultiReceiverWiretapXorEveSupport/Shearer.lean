import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ShearerYag

/-! Quasigroup converse and mixing reduction.
The coding-theoretic inclusions used to interpret the entropic rate criterion
and to place YAG below capacity are external results. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open Bridge

variable {Ω A B C D G : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
  [Fintype D] [Fintype G] {n : ℕ}

variable [Nonempty G]

/-- A rate in the entropic formulation supplies finite-block common prefixes
with objective arbitrarily close from below. -/
theorem prefix_approx (L : Latin G) (p : StateLaw) {r : ℝ} (hr : r ∈ Rates L p)
    (ε : ℝ) (he : 0 < ε) :
    ∃ (Ω A : Type) (_f : Fintype Ω) (_g : Fintype A) (n : ℕ) (_ : 0 < n)
      (P : ProbDist Ω) (m : Ω → A) (x y : Ω → Word G n),
      n * (r - ε) ≤ equivocation P m L x y p - max (given P m x) (given P m y) := by
  obtain ⟨Ω,A,f,g,n,hn,P,m,x,y,hx,hy,hz⟩ := hr ε he
  exact ⟨Ω,A,f,g,n,hn,P,m,x,y, by rw [mul_sub]; exact sub_le_sub hz (max_le hx hy)⟩

/-- Converse interface for code sequences. The hypotheses are the finite
block entropy, leakage and decoding bounds supplied by weak secrecy and Fano. -/
theorem fano_rates (L : Latin G) (p : StateLaw) (r : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (Ω A : Type) (_f : Fintype Ω) (_g : Fintype A)
      (n : ℕ) (_ : 0 < n) (P : ProbDist Ω) (m : Ω → A) (x y : Ω → Word G n),
      n * (r - ε) ≤ H P m ∧ H P m - equivocation P m L x y p ≤ n * ε ∧
      given P m x ≤ n * ε ∧ given P m y ≤ n * ε) :
    r ≤ capacity L p := by
  by_contra! hlt
  let δ := (r - capacity L p)/3
  have hd : 0 < δ := by unfold δ; linarith
  have hmem : r - 2*δ ∈ Rates L p := by
    intro ε he
    obtain ⟨Ω,A,f,g,n,hn,P,m,x,y,hu,hv,hx,hy⟩ := h (min ε δ) (lt_min he hd)
    have a := mul_le_mul_of_nonneg_left (min_le_left ε δ) (Nat.cast_nonneg (α := ℝ) n)
    have b := mul_le_mul_of_nonneg_left (min_le_right ε δ) (Nat.cast_nonneg (α := ℝ) n)
    exact ⟨Ω,A,f,g,n,hn,P,m,x,y,hx.trans a,hy.trans a,by linarith only [b,hu,hv]⟩
  have t : r - 2*δ ≤ capacity L p := le_csSup ⟨_,rates_shearer L p⟩ hmem
  unfold δ at t
  linarith

theorem sandwich (L : Latin G) (p : StateLaw) :
    let q := log2 (Fintype.card G)
    single L p 1 = (1 - p.pmf 1) * q ∧
    single L p 2 = (1 - p.pmf 2) * q ∧
    max (1 - p.pmf 1 - p.pmf 2)
      (min (min (1 - p.pmf 1) (1 - p.pmf 2)) ((1 + p.pmf 0) / 2)) * q ≤ Y L p ∧
    capacity L p ≤ factor p * q :=
  ⟨single_capacity L p 1 (by decide), single_capacity L p 2 (by decide),
    YAG_lower L p, (capacity_shearer L p).2⟩

theorem improvement (L : Latin G) (p : StateLaw) (hq : 1 < Fintype.card G)
    (h : p.pmf 1 = p.pmf 2) (hpos : 0 < p.pmf 1) :
    factor p * log2 (Fintype.card G) < min (single L p 1) (single L p 2) ↔
    0 < p.pmf 1 ∧ p.pmf 1 < 1 - Real.sqrt ((1 + p.pmf 0) / 2) := by
  have hq' : 0 < log2 (Fintype.card G) :=
    div_pos (Real.log_pos (by exact_mod_cast hq)) (Real.log_pos (by norm_num))
  rw [single_capacity L p 1 (by decide), single_capacity L p 2 (by decide),
    ← h, min_self, mul_lt_mul_iff_left₀ hq', and_iff_right hpos]
  exact symmetric p h hpos

theorem quarter (L : Latin G) (p : StateLaw) (hq : 1 < Fintype.card G)
    (a : p.pmf 0 = 0) (b : p.pmf 1 = 1/4) (c : p.pmf 2 = 1/4) (d : p.pmf 3 = 1/2) :
    let q := log2 (Fintype.card G)
    q/2 ≤ Y L p ∧ capacity L p ≤ 2/3*q ∧
    2/3*q < 3/4*q ∧ 3/4*q = min (single L p 1) (single L p 2) := by
  have h : 0 < log2 (Fintype.card G) :=
    div_pos (Real.log_pos (by exact_mod_cast hq)) (Real.log_pos (by norm_num))
  obtain ⟨i,j,u,v⟩ := sandwich L p
  rw [b] at i
  rw [c] at j
  rw [a,b,c] at u
  rw [factor,a,b,c,d] at v
  norm_num at i j u v
  dsimp only
  rw [i,j,min_self]
  exact ⟨by linarith,by linarith,by linarith,by ring⟩

run_cmd do
  for result in #[``random_subset_unconditional, ``random_subset, ``entropy_lower, ``block_converse,
      ``symmetric, ``common_witness, ``reduction, ``sharp, ``endpoints, ``mixture_iff,
      ``prefix_approx, ``fano_rates, ``sandwich, ``improvement, ``quarter] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
