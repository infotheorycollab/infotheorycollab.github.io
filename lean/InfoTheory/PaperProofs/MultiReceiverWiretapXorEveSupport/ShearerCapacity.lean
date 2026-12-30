import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ShearerMix

/-! Entropic capacity criterion and mixing upper bound. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open Bridge

variable {Ω A B C D G : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
  [Fintype D] [Fintype G] {n : ℕ}

variable [Nonempty G]

/-- Entropic rates. For each tolerance we ask for one finite block with both
conditional decoding entropies small and with the indicated equivocation.
Fano gives the operational converse. Conversely the common-prefix coding theorem
applied to that block attains any rate below the equivocation minus the larger
decoding entropy, normalized by blocklength. -/
def Rates (L : Latin G) (p : StateLaw) : Set ℝ :=
  {r | ∀ ε : ℝ, 0 < ε → ∃ (Ω A : Type) (f : Fintype Ω) (g : Fintype A) (n : ℕ)
    (_ : 0 < n) (P : ProbDist Ω) (m : Ω → A) (x y : Ω → Word G n),
    given P m x ≤ n * ε ∧ given P m y ≤ n * ε ∧ n * r ≤ equivocation P m L x y p}

def capacity (L : Latin G) (p : StateLaw) := sSup (Rates L p)

theorem rates_le (L : Latin G) (p : StateLaw) (b k : ℝ) (hk : 0 < k)
    (h : ∀ {Ω A : Type} [Fintype Ω] [Fintype A] {n : ℕ}, 0 < n →
      ∀ (P : ProbDist Ω) (m : Ω → A) (x y : Ω → Word G n),
      equivocation P m L x y p ≤ n * b + k * max (given P m x) (given P m y)) :
    ∀ r ∈ Rates L p, r ≤ b := by
  intro r hr
  by_contra! he
  obtain ⟨Ω,A,f,g,n,hn,P,m,x,y,hx,hy,ht⟩ := hr ((r-b)/k/2) (by have := sub_pos.mpr he; positivity)
  have h1 := (ht.trans (h hn P m x y)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (max_le hx hy) hk.le))
  have h2 : k * (n * ((r-b)/k/2)) = n * (r-b) / 2 := by field_simp
  rw [h2] at h1
  nlinarith [mul_pos (show (0 : ℝ) < n by exact_mod_cast hn) (sub_pos.mpr he)]

theorem rates_shearer (L : Latin G) (p : StateLaw) :
    ∀ r ∈ Rates L p, r ≤ factor p * log2 (Fintype.card G) := by
  apply rates_le L p _ 1 one_pos
  intro Ω A _ _ n _ P m x y
  linarith only [block_converse P m L x y p]

theorem mixing (L : Latin G) (p q : StateLaw) (κ : ℝ) (hp : p.pmf 3 = 1/2)
    (h : Balanced L p κ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (e : ∀ a, q.pmf a = t * p.pmf a + (1-t) * forced.pmf a) :
    ∀ r ∈ Rates L q, r ≤ q.pmf 3 * log2 (Fintype.card G) := by
  have hk : 0 < max κ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  apply rates_le L q _ (2 * max κ 1) (by positivity)
  intro Ω A _ _ n _ P m x y
  have a := good_mix L p q κ hp h t ht ht' e (Finset.univ : Finset (Fin n))
    (fun _ => p) (fun _ => Or.inl rfl) P m x y (fun _ => ())
  simp only [Finset.mem_univ, ↓reduceIte] at a
  have u : ∀ f : Ω → Word G n, given P m (pair f (fun _ => ())) = given P m f := by
    intro f
    apply le_antisymm <;> apply given_le <;> simp [pair]
  simp only [u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at a
  change equivocation P m L x y q ≤ _ at a
  have w := add_le_add (le_max_left (given P m x) (given P m y))
    (le_max_right (given P m x) (given P m y))
  linarith only [a, mul_le_mul_of_nonneg_left w hk.le]

run_cmd do
  for result in #[``rates_le, ``rates_shearer, ``mixing] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
