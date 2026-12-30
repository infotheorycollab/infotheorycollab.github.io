import InfoTheory.PaperProofs.GilbertVarshamovStoppedSieveSupport.StoppedSieve
import InfoTheory.PaperProofs.GilbertVarshamovStoppedSieveSupport.ReturnBounds
import InfoTheory.PaperProofs.GilbertVarshamovStoppedSieveSupport.PeelingDynamics
import InfoTheory.PaperProofs.GilbertVarshamovStoppedSieveSupport.SubcodeBarrier

/-!
# Single-Hyperplane Planted-Circuit Expurgation to 0.54 B (Theorem 2)

Formalizes Theorem 2 (`thm:planted-circuit`):
- Certified exact rational exponent inequalities at `p = 39/500`, `z = 461/500`, `s = 1001/1000`, `β = 27/25`.
- Binary circuit first-moment identity (`eq:circuit-mean`).
- Quotient matroid-stopped sieve bound on `E[z^Y | A]` (`eq:cond-pgf`).
- High-probability linear independence of `S(G)` for `λ ≤ 1.08 B` and existence of binary linear
  `[n, k, t+1]_2` codes whenever `2^k ≤ 0.54 B * 2^n / V_2(n, t)` (`eq:054-bound`).
-/

namespace InfoTheory.PaperProofs.GilbertVarshamovStoppedSieve

open scoped BigOperators Classical
open Finset Filter Topology

noncomputable local instance instFintypeLinMap2 {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] :
    Fintype (V →ₗ[ZMod 2] W) :=
  haveI : Finite (V →ₗ[ZMod 2] W) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  Fintype.ofFinite _

private lemma binReturnProb_eq_card (n t j : ℕ) :
    binReturnProb n t j =
      ((Finset.univ.filter (fun U : Fin j → ↥(hammingBall (ZMod 2) n t) =>
        (∑ i : Fin j, (U i).1) ∈ hammingBall (ZMod 2) n t)).card : ℝ) /
        ((hammingBall (ZMod 2) n t).card : ℝ) ^ j := by
  unfold binReturnProb returnProbQ
  congr 1; norm_cast; congr 1; ext U
  simp

private lemma sum_union_subtype {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    {A B : Finset α} (h : Disjoint A B) (f : ↥(A ∪ B) → M) :
    ∑ x : ↥(A ∪ B), f x =
      (∑ x : ↥A, f ⟨x.1, Finset.mem_union_left B x.2⟩) +
      (∑ x : ↥B, f ⟨x.1, Finset.mem_union_right A x.2⟩) := by
  have h1 : ∑ x : ↥(A ∪ B), f x = ∑ x ∈ A ∪ B, if hx : x ∈ A ∪ B then f ⟨x, hx⟩ else 0 := by
    rw [Finset.univ_eq_attach, ← Finset.sum_attach (A ∪ B) (fun x => if hx : x ∈ A ∪ B then f ⟨x, hx⟩ else 0)]
    exact Finset.sum_congr rfl fun x _ => by simp [x.2]
  rw [h1, Finset.sum_union h]
  congr 1
  · rw [Finset.univ_eq_attach, ← Finset.sum_attach A (fun x => if hx : x ∈ A ∪ B then f ⟨x, hx⟩ else 0)]
    exact Finset.sum_congr rfl fun x _ => by simp [Finset.mem_union_left B x.2]
  · rw [Finset.univ_eq_attach, ← Finset.sum_attach B (fun x => if hx : x ∈ A ∪ B then f ⟨x, hx⟩ else 0)]
    exact Finset.sum_congr rfl fun x _ => by simp [Finset.mem_union_right A x.2]

section PlantedCircuitCertificates

/-- **Appendix B.2 certified inequalities:** At `p = 39/500`, `z = 461/500`, `s = 1001/1000`,
`β = 27/25 = 1.08`, all three planted-circuit log-exponents are strictly negative. -/
theorem planted_circuit_exponent_certificates :
    let p : ℝ := 39 / 500
    let z : ℝ := 461 / 500
    let s : ℝ := 1001 / 1000
    let β : ℝ := 27 / 25
    β * (1 - 2 * p + s * Real.log (1 / z)) - 1 < -6 / 10000 ∧
    β * (1 + s * Real.log (1 / z)) - 117 / 100 < -2 / 1000 ∧
    β * (2 * p + s * (1 + Real.log (2 / s))) - 2 < -2 / 1000 := by
  intro p z s β
  have hlog_invz : Real.log (1 / z) < (0.08122 : ℝ) := by
    dsimp [z]
    rw [one_div, inv_div]
    exact log_lt_of_lt_pow16 (by norm_num) (by norm_num) (by norm_num)
  have hlog_2s : Real.log (2 / s) < (0.69215 : ℝ) := by
    dsimp [s]
    exact log_lt_of_lt_pow16 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · dsimp [p, s, β]; linarith
  · dsimp [s, β]; linarith
  · dsimp [p, s, β]; linarith

end PlantedCircuitCertificates

section BinaryCircuits

/-- A binary circuit of size `j + 1` (`j ≥ 2`) in `𝔽_2^m \ {0}`: a subset `C` of cardinality `j + 1`
with `0 ∉ C`, `∑_{x ∈ C} x = 0`, and every proper subset linearly independent (equivalently,
every `j`-subset linearly independent). -/
def IsBinCircuit {m : ℕ} (C : Finset (Fin m → ZMod 2)) : Prop :=
  3 ≤ C.card ∧ (0 : Fin m → ZMod 2) ∉ C ∧ (∑ x ∈ C, x = 0) ∧
  ∀ x ∈ C, LinearIndependent (ZMod 2) (fun y : ↥(C.erase x) => y.1)

/-- Low-weight hit set `S(G) = {x ∈ 𝔽_2^m \ {0} : G x ∈ K}` of a binary generator `G`. -/
noncomputable def binHits {m n : ℕ} (t : ℕ) (G : BinGen m n) : Finset (Fin m → ZMod 2) :=
  Finset.univ.filter (fun x : Fin m → ZMod 2 => x ≠ 0 ∧ G x ∈ hammingBall (ZMod 2) n t)

/-- If a finite set `S ⊆ 𝔽_2^m \ {0}` is NOT linearly independent over `𝔽_2`, then it contains
a binary circuit `C ⊆ S`. -/
lemma exists_circuit_of_not_linearIndependent {m : ℕ} (S : Finset (Fin m → ZMod 2))
    (h0 : (0 : Fin m → ZMod 2) ∉ S)
    (hnot : ¬ LinearIndependent (ZMod 2) (fun x : ↥S => x.1)) :
    ∃ C ⊆ S, IsBinCircuit C := by
  -- Any linear dependence over `𝔽_2` is a nonempty subset `A ⊆ S` with `∑_{x ∈ A} x = 0`.
  -- Take a minimal-cardinality nonempty zero-sum subset `C ⊆ S`!
  have hex : ∃ A ⊆ S, A.Nonempty ∧ ∑ x ∈ A, x = 0 := by
    rw [Fintype.linearIndependent_iff] at hnot
    push_neg at hnot
    rcases hnot with ⟨c, hc, x₀, hx₀⟩
    let A := S.filter (fun x => if hx : x ∈ S then c ⟨x, hx⟩ ≠ 0 else False)
    have hAsub : A ⊆ S := filter_subset _ _
    have hAne : A.Nonempty := ⟨x₀.1, mem_filter.mpr ⟨x₀.2, by simp [x₀.2, hx₀]⟩⟩
    have hAsum : ∑ x ∈ A, x = 0 := by
      rw [← hc]
      -- `∑ x : ↥S, c x • x.1 = ∑ x ∈ A, x` because `c x ∈ {0, 1}`!
      have h1 : ∑ x : ↥S, c x • x.1 = ∑ x ∈ S.attach, if c x ≠ 0 then x.1 else 0 := by
        rw [← Finset.univ_eq_attach]
        refine sum_congr rfl fun x _ => ?_
        rcases zmod2_eq_zero_or_one (c x) with h | h
        · simp [h]
        · simp [h]
      rw [h1, ← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun x _ => x.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
      · intro x hx
        have hne : c x ≠ 0 := (mem_filter.mp hx).2
        exact mem_filter.mpr ⟨x.2, by simp [x.2, hne]⟩
      · intro y hy
        have hy' := mem_filter.mp hy
        have hyS : y ∈ S := hy'.1
        have hne : c ⟨y, hyS⟩ ≠ 0 := by simpa [hyS] using hy'.2
        exact ⟨⟨y, hyS⟩, mem_filter.mpr ⟨mem_attach _ _, hne⟩, rfl⟩
    exact ⟨A, hAsub, hAne, hAsum⟩
  -- Pick `C` minimizing `C.card` among `{A ∈ S.powerset | A.Nonempty ∧ ∑ x ∈ A, x = 0}`!
  let Bad := S.powerset.filter (fun A => A.Nonempty ∧ ∑ x ∈ A, x = 0)
  have hBad_ne : Bad.Nonempty := by
    rcases hex with ⟨A, hAsub, hAne, hAsum⟩
    exact ⟨A, mem_filter.mpr ⟨mem_powerset.mpr hAsub, hAne, hAsum⟩⟩
  obtain ⟨C, hCmem, hCmin⟩ := Finset.exists_min_image Bad Finset.card hBad_ne
  have hCsub : C ⊆ S := mem_powerset.mp (mem_filter.mp hCmem).1
  have hCne : C.Nonempty := (mem_filter.mp hCmem).2.1
  have hCsum : ∑ x ∈ C, x = 0 := (mem_filter.mp hCmem).2.2
  have hC0 : (0 : Fin m → ZMod 2) ∉ C := fun h => h0 (hCsub h)
  -- Minimality implies every proper subset `C.erase x` is linearly independent!
  have hCind : ∀ x ∈ C, LinearIndependent (ZMod 2) (fun y : ↥(C.erase x) => y.1) := by
    intro x hx
    rw [Fintype.linearIndependent_iff]
    intro c hc y
    by_contra hyne
    let A := (C.erase x).filter (fun z => if hz : z ∈ C.erase x then c ⟨z, hz⟩ ≠ 0 else False)
    have hAsubC : A ⊆ C.erase x := filter_subset _ _
    have hAsubS : A ⊆ S := hAsubC.trans ((erase_subset x C).trans hCsub)
    have hAne : A.Nonempty := ⟨y.1, mem_filter.mpr ⟨y.2, by simp [y.2, hyne]⟩⟩
    have hAsum : ∑ z ∈ A, z = 0 := by
      rw [← hc]
      have h1 : ∑ z : ↥(C.erase x), c z • z.1 = ∑ z ∈ (C.erase x).attach, if c z ≠ 0 then z.1 else 0 := by
        rw [← Finset.univ_eq_attach]
        refine sum_congr rfl fun z _ => ?_
        rcases zmod2_eq_zero_or_one (c z) with h | h
        · simp [h]
        · simp [h]
      rw [h1, ← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun z _ => z.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
      · intro z hz
        exact mem_filter.mpr ⟨z.2, by simp [z.2, (mem_filter.mp hz).2]⟩
      · intro w hw
        have hw' := mem_filter.mp hw
        exact ⟨⟨w, hw'.1⟩, mem_filter.mpr ⟨mem_attach _ _, by simpa [hw'.1] using hw'.2⟩, rfl⟩
    have hAbad : A ∈ Bad := mem_filter.mpr ⟨mem_powerset.mpr hAsubS, hAne, hAsum⟩
    have hle := hCmin A hAbad
    have hlt : A.card < C.card := (card_le_card hAsubC).trans_lt (Finset.card_erase_lt_of_mem hx)
    omega
  -- Also `C.card ≥ 3` (cannot be 1 since `0 ∉ C`; cannot be 2 since `a + b = 0` over `𝔽_2` implies `a = b`!).
  have hC3 : 3 ≤ C.card := by
    by_contra hlt
    have hle2 : C.card ≤ 2 := by omega
    have hpos : 1 ≤ C.card := Finset.card_pos.mpr hCne
    interval_cases hc : C.card
    · rcases Finset.card_eq_one.mp hc with ⟨a, rfl⟩
      simp at hCsum; exact hC0 (hCsum ▸ mem_singleton_self a)
    · rcases Finset.card_eq_two.mp hc with ⟨a, b, hab, rfl⟩
      rw [Finset.sum_pair hab] at hCsum
      have heq : a = b := by
        funext i
        have hi := congrFun hCsum i
        rcases zmod2_eq_zero_or_one (a i) with ha | ha <;>
        rcases zmod2_eq_zero_or_one (b i) with hb | hb <;> simp_all
      exact hab heq
  exact ⟨C, hCsub, hC3, hC0, hCsum, hCind⟩

/-- Existence of a `k`-dimensional avoiding hyperplane `W ⊂ 𝔽_2^{k+1}` whenever `S(G)` is linearly
independent, yielding an `[n, k, t+1]_2` binary linear code `G(W)`. -/
lemma exists_linear_code_of_hits_indep {k n t : ℕ} (G : BinGen (k + 1) n)
    (hind : LinearIndependent (ZMod 2) (fun x : ↥(binHits t G) => x.1)) :
    ∃ W : Submodule (ZMod 2) (Fin n → ZMod 2),
      Module.finrank (ZMod 2) ↥W = k ∧
      ∀ y ∈ W, y ≠ 0 → t < hammingWt y := by
  -- Construct a nonzero linear functional `ψ : 𝔽_2^{k+1} →ₗ ZMod 2` mapping every `x ∈ S(G)` to `1`!
  have hψ_ex : ∃ ψ : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      ψ ≠ 0 ∧ ∀ x ∈ binHits t G, ψ x = 1 := by
    by_cases hS : binHits t G = ∅
    · refine ⟨LinearMap.proj (0 : Fin (k + 1)), ?_, by simp [hS]⟩
      intro h0
      have := LinearMap.congr_fun h0 (Pi.single 0 1)
      simp at this
    · let b := Module.Basis.span hind
      let f : Submodule.span (ZMod 2) (Set.range (fun x : ↥(binHits t G) => x.1)) →ₗ[ZMod 2] ZMod 2 :=
        b.constr (ZMod 2) (fun _ => (1 : ZMod 2))
      obtain ⟨ψ, hψ⟩ := f.exists_extend
      have hmap : ∀ x ∈ binHits t G, ψ x = 1 := by
        intro x hx
        have hxmem : x ∈ Submodule.span (ZMod 2) (Set.range (fun y : ↥(binHits t G) => y.1)) :=
          Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
        have h1 : ψ x = f ⟨x, hxmem⟩ := by simpa using LinearMap.congr_fun hψ ⟨x, hxmem⟩
        rw [h1]
        have hbx : (⟨x, hxmem⟩ : Submodule.span (ZMod 2) (Set.range (fun y : ↥(binHits t G) => y.1))) = b ⟨x, hx⟩ := by
          ext; simp [b, Module.Basis.span_apply]
        rw [hbx, Module.Basis.constr_basis]
      obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hne : ψ ≠ 0 := by
        intro h0; have := hmap x₀ hx₀; rw [h0] at this; simp at this
      exact ⟨ψ, hne, hmap⟩
  obtain ⟨ψ, hψ_ne, hψ_one⟩ := hψ_ex
  let U := LinearMap.ker ψ
  -- `finrank U = k` because `ψ ≠ 0` maps onto `ZMod 2` (dim 1)!
  have hU_dim : Module.finrank (ZMod 2) ↥U = k := by
    have hrk := LinearMap.finrank_range_add_finrank_ker ψ
    rw [Module.finrank_fin_fun] at hrk
    have hrange1 : Module.finrank (ZMod 2) ↥(LinearMap.range ψ) = 1 := by
      have hle : Module.finrank (ZMod 2) ↥(LinearMap.range ψ) ≤ 1 := by
        have := Submodule.finrank_le (LinearMap.range ψ)
        rwa [Module.finrank_self] at this
      have hpos : 0 < Module.finrank (ZMod 2) ↥(LinearMap.range ψ) := by
        by_contra h0; push_neg at h0
        have hbot : LinearMap.range ψ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        apply hψ_ne; apply LinearMap.ext; intro x
        have : ψ x ∈ (⊥ : Submodule (ZMod 2) (ZMod 2)) := hbot ▸ LinearMap.mem_range_self ψ x
        exact (Submodule.mem_bot (ZMod 2)).mp this
      omega
    change Module.finrank (ZMod 2) ↥(LinearMap.ker ψ) = k
    omega
  -- `U` avoids `binHits t G`, so `∀ u ∈ U, u ≠ 0 → t < wt (G u)`, hence `G|_U` is injective!
  have hU_avoids : ∀ u ∈ U, u ≠ 0 → t < hammingWt (G u) := by
    intro u huU hu0
    by_contra hle; push_neg at hle
    have hmem : u ∈ binHits t G := mem_filter.mpr ⟨mem_univ _, hu0, mem_filter.mpr ⟨mem_univ _, hle⟩⟩
    have h1 := hψ_one u hmem
    have h0 : ψ u = 0 := LinearMap.mem_ker.mp huU
    rw [h0] at h1; exact zero_ne_one h1
  have hG_inj : Function.Injective (G.comp U.subtype) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    by_contra hu0
    have hwt := hU_avoids u.1 u.2 (fun h => hu0 (Subtype.ext h))
    have hGu : G u.1 = 0 := LinearMap.mem_ker.mp hu
    rw [hGu, hammingWt_zero] at hwt; omega
  refine ⟨U.map G, ?_, ?_⟩
  · have h1 : U.map G = LinearMap.range (G.comp U.subtype) := by
      ext y; simp [Submodule.mem_map, LinearMap.mem_range]
    rw [h1, LinearMap.finrank_range_of_inj hG_inj, hU_dim]
  · rintro y ⟨u, huU, rfl⟩ hy0
    have hu0 : u ≠ 0 := fun h => hy0 (by simp [h])
    exact hU_avoids u huU hu0

/-- Probability that a fixed binary circuit `C` of size `j + 1` is contained in `S(G)` equals
`a^j * P_j`. -/
lemma prob_circuit_subset_binHits {m n t : ℕ} (C : Finset (Fin m → ZMod 2))
    (hC : IsBinCircuit C) :
    let j := C.card - 1
    let a : ℝ := ((hammingBall (ZMod 2) n t).card : ℝ) / (2 : ℝ) ^ n
    ((Finset.univ.filter (fun G : BinGen m n => C ⊆ binHits t G)).card : ℝ) /
      (Fintype.card (BinGen m n) : ℝ) = a ^ j * binReturnProb n t j := by
  intro j a
  have hC3 : 3 ≤ C.card := hC.1
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c₀, hc₀⟩ := hCne
  let B := C.erase c₀
  have hBcard : B.card = j := by dsimp [B, j]; exact Finset.card_erase_of_mem hc₀
  have hBind : LinearIndependent (ZMod 2) (fun x : ↥B => x.1) := hC.2.2.2 c₀ hc₀
  -- `c₀ = ∑ x ∈ B, x` because `∑ x ∈ C, x = 0` over `ZMod 2`!
  have hc₀_sum : c₀ = ∑ x ∈ B, x := by
    have hsum := hC.2.2.1
    rw [← Finset.add_sum_erase C (fun x => x) hc₀] at hsum
    have h1 : c₀ = -(∑ x ∈ B, x) := eq_neg_of_add_eq_zero_left hsum
    have hneg : -(∑ x ∈ B, x) = ∑ x ∈ B, x := by
      funext i; rcases zmod2_eq_zero_or_one ((∑ x ∈ B, x) i) with h | h <;> simp [h]
    rw [h1, hneg]
  -- Evaluate `G` on `B`: `C ⊆ binHits t G ↔ (∀ x ∈ B, G x ∈ K) ∧ (∑ x ∈ B, G x) ∈ K`!
  let K := hammingBall (ZMod 2) n t
  let L : BinGen m n →ₗ[ZMod 2] (↥B → (Fin n → ZMod 2)) :=
    { toFun := fun G x => G x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective L := by
    intro Z
    let bas := Module.Basis.span hBind
    let f : Submodule.span (ZMod 2) (Set.range (fun x : ↥B => x.1)) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      bas.constr (ZMod 2) Z
    obtain ⟨G, hG⟩ := f.exists_extend
    refine ⟨G, funext fun x => ?_⟩
    have hxmem : x.1 ∈ Submodule.span (ZMod 2) (Set.range (fun y : ↥B => y.1)) :=
      Submodule.subset_span ⟨x, rfl⟩
    have h1 : G x.1 = f ⟨x.1, hxmem⟩ := by simpa using LinearMap.congr_fun hG ⟨x.1, hxmem⟩
    change G x.1 = Z x
    rw [h1]
    have hbx : (⟨x.1, hxmem⟩ : Submodule.span (ZMod 2) (Set.range (fun y : ↥B => y.1))) = bas x :=
      (Module.Basis.span_apply hBind x).symm
    rw [hbx, Module.Basis.constr_basis]
  have hker : ∀ Z : ↥B → (Fin n → ZMod 2),
      (Finset.univ.filter (fun G : BinGen m n => L G = Z)).card = Fintype.card (LinearMap.ker L) := by
    intro Z
    obtain ⟨G₀, rfl⟩ := hsurj Z
    refine Finset.card_bij
      (fun G hG => (⟨G - G₀, by simp only [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact (mem_filter.mp hG).2⟩ : LinearMap.ker L))
      (fun _ _ => mem_univ _)
      (fun G₁ _ G₂ _ h => sub_left_inj.mp (congrArg Subtype.val h))
      (fun H _ => ⟨H.1 + G₀, mem_filter.mpr ⟨mem_univ _, by simp⟩, by ext x; simp⟩)
  have hcond : ∀ G : BinGen m n, C ⊆ binHits t G ↔
      ((∀ x : ↥B, L G x ∈ K) ∧ (∑ x : ↥B, L G x) ∈ K) := by
    intro G
    have hGc₀ : G c₀ = ∑ x : ↥B, L G x := by
      rw [hc₀_sum, map_sum, ← Finset.sum_attach B]; rfl
    constructor
    · intro h
      refine ⟨fun x => (mem_filter.mp (h (Finset.mem_of_mem_erase x.2))).2.2, ?_⟩
      rw [← hGc₀]; exact (mem_filter.mp (h hc₀)).2.2
    · rintro ⟨hB, hsum⟩ x hx
      have hx0 : x ≠ 0 := fun h => hC.2.1 (h ▸ hx)
      refine mem_filter.mpr ⟨mem_univ _, hx0, ?_⟩
      by_cases hxc : x = c₀
      · subst hxc; rwa [hGc₀]
      · exact hB ⟨x, Finset.mem_erase.mpr ⟨hxc, hx⟩⟩
  have htot : Fintype.card (BinGen m n) = Fintype.card (LinearMap.ker L) * (2 ^ n) ^ j := by
    rw [← Finset.card_univ]
    have hbi : (Finset.univ : Finset (BinGen m n)) =
        Finset.univ.biUnion (fun Z : ↥B → (Fin n → ZMod 2) => Finset.univ.filter (fun G : BinGen m n => L G = Z)) := by
      ext G; simp
    rw [hbi, Finset.card_biUnion]
    · simp_rw [hker, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card, hBcard]
      ring
    · intro Z₁ _ Z₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
      intro G h1 h2; exact hne (h1.symm.trans h2)
  let eB : Fin j ≃ ↥B := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hBcard])).symm
  have hnum : (Finset.univ.filter (fun G : BinGen m n => C ⊆ binHits t G)).card =
      Fintype.card (LinearMap.ker L) *
      (Finset.univ.filter (fun U : Fin j → ↥K => (∑ i : Fin j, (U i).1) ∈ K)).card := by
    let GoodZ := Finset.univ.filter (fun Z : ↥B → (Fin n → ZMod 2) => (∀ x, Z x ∈ K) ∧ (∑ x, Z x) ∈ K)
    have hbi : Finset.univ.filter (fun G : BinGen m n => C ⊆ binHits t G) =
        GoodZ.biUnion (fun Z => Finset.univ.filter (fun G : BinGen m n => L G = Z)) := by
      ext G; simp only [mem_filter, mem_univ, true_and, mem_biUnion, GoodZ, hcond]
      exact ⟨fun h => ⟨L G, h, rfl⟩, fun ⟨Z, hZ, hGZ⟩ => hGZ ▸ hZ⟩
    rw [hbi, Finset.card_biUnion]
    · simp_rw [hker, Finset.sum_const, smul_eq_mul, mul_comm GoodZ.card]
      congr 1
      refine Finset.card_bij (fun Z hZ => fun i : Fin j => ⟨Z (eB i), (mem_filter.mp hZ).2.1 (eB i)⟩)
        (fun Z hZ => mem_filter.mpr ⟨mem_univ _, by
          have hsum := (mem_filter.mp hZ).2.2
          rwa [← Equiv.sum_comp eB] at hsum⟩)
        (fun Z₁ _ Z₂ _ h => funext fun x => by
          have := congrArg Subtype.val (congrFun h (eB.symm x))
          simpa using this)
        (fun U hU => ⟨fun x => (U (eB.symm x)).1, mem_filter.mpr ⟨mem_univ _, fun x => (U (eB.symm x)).2, by
          have hsum := (mem_filter.mp hU).2
          have heq : ∑ x : ↥B, (U (eB.symm x)).1 = ∑ i : Fin j, (U i).1 := Equiv.sum_comp eB.symm (fun i => (U i).1)
          rwa [heq]⟩, by funext i; ext; simp⟩)
    · intro Z₁ _ Z₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
      intro G h1 h2; exact hne (h1.symm.trans h2)
  rw [hnum, htot]
  push_cast
  rw [binReturnProb_eq_card]
  have hker_ne : (Fintype.card (LinearMap.ker L) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hK_ne : ((hammingBall (ZMod 2) n t).card : ℝ) ≠ 0 := by exact_mod_cast (card_hammingBall_pos (F := ZMod 2) n t).ne'
  dsimp only [a, K]
  rw [mul_div_mul_left _ _ hker_ne, div_pow, div_mul_div_comm,
    mul_comm (((hammingBall (ZMod 2) n t).card : ℝ) ^ j),
    mul_div_mul_right _ _ (pow_ne_zero j hK_ne)]

/-- **Circuit count upper bound (`eq:circuit-mean`):**
The number of binary circuits of size `j + 1` in `𝔽_2^m \ {0}` is at most `(2^m - 1)^j / (j + 1)!`. -/
lemma card_binCircuits_mul_factorial_le (m j : ℕ) (hj : 2 ≤ j) :
    ((Finset.univ.filter (fun C : Finset (Fin m → ZMod 2) => IsBinCircuit C ∧ C.card = j + 1)).card : ℝ) *
      ((j + 1).factorial : ℝ) ≤ ((2 : ℝ) ^ m - 1) ^ j := by
  let Circ := Finset.univ.filter (fun C : Finset (Fin m → ZMod 2) => IsBinCircuit C ∧ C.card = j + 1)
  -- Every `C ∈ Circ` has `(j + 1)!` ordered injective `j`-tuples `(v_0, ..., v_{j-1})` of elements of `C`
  -- (choosing `j` distinct elements of `C` in order: `(j + 1) * j * ... * 2 = (j + 1)!` ways!),
  -- and the map `(v_0, ..., v_{j-1}) ↦ insert (∑ i, v i) (image v univ)` recovers `C` uniquely!
  let NZ := {x : Fin m → ZMod 2 // x ≠ 0}
  let Tuples (C : Finset (Fin m → ZMod 2)) : Finset (Fin j → NZ) :=
    Finset.univ.filter (fun v : Fin j → NZ => Function.Injective v ∧ ∀ i, (v i).1 ∈ C)
  have hcard_T : ∀ C ∈ Circ, (Tuples C).card = (j + 1).factorial := by
    intro C hC
    have hCcard : C.card = j + 1 := (mem_filter.mp hC).2.2
    have hC0 : (0 : Fin m → ZMod 2) ∉ C := (mem_filter.mp hC).2.1.2.1
    -- Biject `Tuples C` with `Fin j ↪ ↥C`, which has cardinality `C.card.descFactorial j = (j + 1)!`!
    have hbij : (Tuples C).card = Fintype.card (Fin j ↪ ↥C) := by
      refine Finset.card_bij
        (fun v hv => ⟨fun i => ⟨(v i).1, (mem_filter.mp hv).2.2 i⟩, fun i₁ i₂ h =>
          (mem_filter.mp hv).2.1 (Subtype.ext (congrArg (Subtype.val : ↥C → _) h))⟩)
        (fun _ _ => mem_univ _)
        (fun v₁ _ v₂ _ h => funext fun i => Subtype.ext (congrArg (Subtype.val : ↥C → _) (DFunLike.congr_fun h i)))
        (fun f _ => ⟨fun i => ⟨(f i).1, fun h0 => hC0 (h0 ▸ (f i).2)⟩,
          mem_filter.mpr ⟨mem_univ _, fun i₁ i₂ h => f.injective (Subtype.ext (congrArg (Subtype.val : NZ → _) h)),
            fun i => (f i).2⟩, by ext i; rfl⟩)
    rw [hbij, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, hCcard]
    have hdesc : (j + 1).descFactorial j = (j + 1).factorial := by
      rw [Nat.descFactorial_eq_div (by omega), show j + 1 - j = 1 by omega, Nat.factorial_one, Nat.div_one]
    exact hdesc
  -- `Tuples C` are pairwise disjoint across `C ∈ Circ`!
  have hdisj : Set.PairwiseDisjoint (Circ : Set _) Tuples := by
    intro C₁ hC₁ C₂ hC₂ hne
    simp only [Function.onFun, Finset.disjoint_left, Tuples, mem_filter, mem_univ, true_and]
    rintro v ⟨hv_inj, hv1⟩ ⟨_, hv2⟩
    -- The `j` elements `{v i | i : Fin j}` are a `j`-subset of BOTH `C₁` and `C₂` (both of size `j + 1`),
    -- and the unique remaining element of each circuit is `∑ i, (v i).1`!
    let S : Finset (Fin m → ZMod 2) := Finset.univ.image (fun i : Fin j => (v i).1)
    have hScard : S.card = j := by
      rw [Finset.card_image_of_injective _ (fun a b h => hv_inj (Subtype.ext h)), Finset.card_univ, Fintype.card_fin]
    have hS_rec : ∀ C ∈ Circ, (∀ i, (v i).1 ∈ C) → C = insert (∑ x ∈ S, x) S := by
      intro C hC hvC
      have hSsub : S ⊆ C := by
        intro x hx; rcases mem_image.mp hx with ⟨i, _, rfl⟩; exact hvC i
      have hCcard : C.card = j + 1 := (mem_filter.mp hC).2.2
      have hdiff_card : (C \ S).card = 1 := by
        rw [Finset.card_sdiff_of_subset hSsub, hCcard, hScard]; omega
      rcases Finset.card_eq_one.mp hdiff_card with ⟨c, hc⟩
      have hC_eq : C = insert c S := by
        ext x
        constructor
        · intro hx
          by_cases hxS : x ∈ S
          · exact mem_insert_of_mem hxS
          · have : x ∈ C \ S := mem_sdiff.mpr ⟨hx, hxS⟩
            rw [hc, mem_singleton] at this; exact mem_insert.mpr (Or.inl this)
        · intro hx
          rcases mem_insert.mp hx with hxc | hxS
          · rw [hxc]
            have : c ∈ C \ S := hc.symm ▸ mem_singleton_self c
            exact (mem_sdiff.mp this).1
          · exact hSsub hxS
      have hc_notS : c ∉ S := (mem_sdiff.mp (hc.symm ▸ mem_singleton_self c)).2
      have hsum0 : ∑ x ∈ C, x = 0 := (mem_filter.mp hC).2.1.2.2.1
      rw [hC_eq, Finset.sum_insert hc_notS] at hsum0
      have hc_eq : c = ∑ x ∈ S, x := by
        have h1 := eq_neg_of_add_eq_zero_left hsum0
        have hneg : -(∑ x ∈ S, x) = ∑ x ∈ S, x := by
          funext r; rcases zmod2_eq_zero_or_one ((∑ x ∈ S, x) r) with h | h <;> simp [h]
        rw [h1, hneg]
      rw [hC_eq, hc_eq]
    exact hne ((hS_rec C₁ hC₁ hv1).trans (hS_rec C₂ hC₂ hv2).symm)
  have hnat : Circ.card * (j + 1).factorial ≤ (2 ^ m - 1) ^ j := by
    have h1 : Circ.card * (j + 1).factorial = (Circ.biUnion Tuples).card := by
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_T, Finset.sum_const, smul_eq_mul]
    rw [h1]
    have hle : (Circ.biUnion Tuples).card ≤ Fintype.card (Fin j → NZ) := Finset.card_le_univ _
    have hNZ : Fintype.card (Fin j → NZ) = (2 ^ m - 1) ^ j := by
      have hnz : Fintype.card NZ = 2 ^ m - 1 := by
        have h0 : Fintype.card {x : Fin m → ZMod 2 // x = 0} = 1 := Fintype.card_unique
        have hc := Fintype.card_subtype_compl (fun x : Fin m → ZMod 2 => x = 0)
        rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, h0] at hc
        exact hc
      rw [Fintype.card_fun, Fintype.card_fin, hnz]
    omega
  have hcast : ((Circ.card * (j + 1).factorial : ℕ) : ℝ) ≤ (((2 ^ m - 1) ^ j : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (Nat.one_le_pow m 2 (by norm_num)), Nat.cast_pow] at hcast
  simpa using hcast

end BinaryCircuits

section ChebyshevAndQuotientSieve

/-- **Chebyshev upper tail for `|S(G)|`:**
By pairwise independence of `{G x : x ≠ 0}` over uniform `G ∈ 𝔽_2^{m × n}`,
`Var(|S(G)|) = λ(1 - a) ≤ λ`, so for every `s > 1` and `λ > 0`,
`Pr[|S(G)| > s λ] ≤ ((s - 1)^2 λ)^{-1}`. -/
lemma binHits_chebyshev {m n t : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 1 < s) :
    let a : ℝ := ((hammingBall (ZMod 2) n t).card : ℝ) / (2 : ℝ) ^ n
    let lam : ℝ := ((2 : ℝ) ^ m - 1) * a
    ((Finset.univ.filter (fun G : BinGen m n => s * lam < ((binHits t G).card : ℝ))).card : ℝ) /
      (Fintype.card (BinGen m n) : ℝ) ≤ 1 / ((s - 1) ^ 2 * lam) := by
  intro a lam
  let K := hammingBall (ZMod 2) n t
  have ha_pos : 0 < a := by
    dsimp [a]
    have hK : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast card_hammingBall_pos (F := ZMod 2) n t
    positivity
  have ha_le1 : a ≤ 1 := by
    dsimp [a]
    have hK : (K.card : ℝ) ≤ (2 : ℝ) ^ n := by
      have h1 : K.card ≤ Fintype.card (Fin n → ZMod 2) := Finset.card_le_univ K
      have h2 : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
        rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      exact_mod_cast h2 ▸ h1
    exact (div_le_one (by positivity)).mpr hK
  have h2m1_pos : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by
    have : (2 : ℕ) ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    have : (2 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast this
    linarith
  have hlam_pos : 0 < lam := mul_pos h2m1_pos ha_pos
  have hcardG_pos : (0 : ℝ) < (Fintype.card (BinGen m n) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := BinGen m n)
  -- Express `|binHits t G| = ∑ x ∈ NZ, 1_{G x ∈ K}` and use `prob_eval_in_set_top` / pairwise independence!
  let NZ : Finset (Fin m → ZMod 2) := Finset.univ.filter (fun x => x ≠ 0)
  have hNZ_card : (NZ.card : ℝ) = (2 : ℝ) ^ m - 1 := by
    have h1 : NZ.card = Fintype.card (Fin m → ZMod 2) - 1 := by
      have h2 : NZ = Finset.univ.erase (0 : Fin m → ZMod 2) := by
        ext x; simp [NZ]
      rw [h2, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ]
    rw [h1, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Nat.cast_sub (Nat.one_le_pow m 2 (by norm_num))]
    push_cast; rfl
  -- Single-point and pair hit probabilities via linear independence over `𝔽_2`
  have hsingle : ∀ x ∈ NZ,
      ((Finset.univ.filter (fun G : BinGen m n => G x ∈ K)).card : ℝ) /
        (Fintype.card (BinGen m n) : ℝ) = a := by
    intro x hx
    have hx0 : x ≠ 0 := (mem_filter.mp hx).2
    let L : BinGen m n →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      { toFun := fun G => G x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hsurj : Function.Surjective L := by
      intro y
      have hind : LinearIndependent (ZMod 2) (fun _ : Unit => x) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc i; cases i
        exact (smul_eq_zero.mp (by simpa using hc)).resolve_right hx0
      let b := Module.Basis.span hind
      let f : Submodule.span (ZMod 2) (Set.range (fun _ : Unit => x)) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
        b.constr (ZMod 2) (fun _ => y)
      obtain ⟨G, hG⟩ := f.exists_extend
      refine ⟨G, ?_⟩
      have hxmem : x ∈ Submodule.span (ZMod 2) (Set.range (fun _ : Unit => x)) :=
        Submodule.subset_span ⟨(), rfl⟩
      have h1 : G x = f ⟨x, hxmem⟩ := by simpa using LinearMap.congr_fun hG ⟨x, hxmem⟩
      change G x = y
      rw [h1]
      have hbx : (⟨x, hxmem⟩ : Submodule.span (ZMod 2) (Set.range (fun _ : Unit => x))) = b () :=
        (Module.Basis.span_apply hind ()).symm
      rw [hbx, Module.Basis.constr_basis]
    have hfib : ∀ y : Fin n → ZMod 2,
        (Finset.univ.filter (fun G : BinGen m n => L G = y)).card = Fintype.card (LinearMap.ker L) := by
      intro y
      obtain ⟨G₀, rfl⟩ := hsurj y
      refine Finset.card_bij
        (fun G hG => (⟨G - G₀, by simp only [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact (mem_filter.mp hG).2⟩ : LinearMap.ker L))
        (fun _ _ => mem_univ _)
        (fun G₁ _ G₂ _ h => sub_left_inj.mp (congrArg Subtype.val h))
        (fun H _ => ⟨H.1 + G₀, mem_filter.mpr ⟨mem_univ _, by simp⟩, by ext v; simp⟩)
    have htot : Fintype.card (BinGen m n) = Fintype.card (LinearMap.ker L) * 2 ^ n := by
      rw [← Finset.card_univ, show (Finset.univ : Finset (BinGen m n)) =
          Finset.univ.biUnion (fun y => Finset.univ.filter (fun G => L G = y)) by ext G; simp,
        Finset.card_biUnion]
      · simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun,
          Fintype.card_fin, ZMod.card, mul_comm]
      · intro y₁ _ y₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
        intro G h1 h2; exact hne (h1.symm.trans h2)
    have hnum : (Finset.univ.filter (fun G : BinGen m n => G x ∈ K)).card =
        Fintype.card (LinearMap.ker L) * K.card := by
      rw [show Finset.univ.filter (fun G : BinGen m n => G x ∈ K) =
          K.biUnion (fun y => Finset.univ.filter (fun G => L G = y)) by
            ext G; simp only [mem_filter, mem_univ, true_and, mem_biUnion]
            exact ⟨fun h => ⟨G x, h, rfl⟩, fun ⟨y, hy, hGy⟩ => hGy ▸ hy⟩,
        Finset.card_biUnion]
      · simp_rw [hfib, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro y₁ _ y₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
        intro G h1 h2; exact hne (h1.symm.trans h2)
    rw [hnum, htot]; push_cast
    have hker : (Fintype.card (LinearMap.ker L) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    dsimp [a, K]; field_simp [hker, h2n]
  have hpair : ∀ x ∈ NZ, ∀ y ∈ NZ, x ≠ y →
      ((Finset.univ.filter (fun G : BinGen m n => G x ∈ K ∧ G y ∈ K)).card : ℝ) /
        (Fintype.card (BinGen m n) : ℝ) = a ^ 2 := by
    intro x hx y hy hxy
    have hx0 : x ≠ 0 := (mem_filter.mp hx).2
    have hy0 : y ≠ 0 := (mem_filter.mp hy).2
    have hind : LinearIndependent (ZMod 2) (fun i : Fin 2 => if i = 0 then x else y) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      rw [Fin.sum_univ_two] at hc
      simp only [ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero, ↓reduceIte] at hc
      rcases zmod2_eq_zero_or_one (c 0) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one (c 1) with h1 | h1
      · fin_cases i <;> assumption
      · simp [h0, h1] at hc; exact absurd hc hy0
      · simp [h0, h1] at hc; exact absurd hc hx0
      · simp [h0, h1] at hc
        have heq : x = y := by
          funext r
          have hr := congrFun hc r
          rcases zmod2_eq_zero_or_one (x r) with hxr | hxr <;>
          rcases zmod2_eq_zero_or_one (y r) with hyr | hyr <;> simp_all
        exact absurd heq hxy
    let L : BinGen m n →ₗ[ZMod 2] ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
      { toFun := fun G => (G x, G y), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hsurj : Function.Surjective L := by
      rintro ⟨u, v⟩
      let b := Module.Basis.span hind
      let f : Submodule.span (ZMod 2) (Set.range (fun i : Fin 2 => if i = 0 then x else y)) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
        b.constr (ZMod 2) (fun i => if i = 0 then u else v)
      obtain ⟨G, hG⟩ := f.exists_extend
      refine ⟨G, Prod.ext ?_ ?_⟩
      · have hm0 : x ∈ Submodule.span (ZMod 2) (Set.range (fun i : Fin 2 => if i = 0 then x else y)) :=
          Submodule.subset_span ⟨0, by simp⟩
        have h1 : G x = f ⟨x, hm0⟩ := by simpa using LinearMap.congr_fun hG ⟨x, hm0⟩
        change G x = u
        rw [h1]
        have hbx : (⟨x, hm0⟩ : Submodule.span (ZMod 2) (Set.range (fun i : Fin 2 => if i = 0 then x else y))) = b 0 := by
          apply Subtype.ext; simp [b, Module.Basis.span_apply]
        rw [hbx, Module.Basis.constr_basis]; simp
      · have hm1 : y ∈ Submodule.span (ZMod 2) (Set.range (fun i : Fin 2 => if i = 0 then x else y)) :=
          Submodule.subset_span ⟨1, by simp⟩
        have h1 : G y = f ⟨y, hm1⟩ := by simpa using LinearMap.congr_fun hG ⟨y, hm1⟩
        change G y = v
        rw [h1]
        have hbx : (⟨y, hm1⟩ : Submodule.span (ZMod 2) (Set.range (fun i : Fin 2 => if i = 0 then x else y))) = b 1 := by
          apply Subtype.ext; simp [b, Module.Basis.span_apply]
        rw [hbx, Module.Basis.constr_basis]; simp
    have hfib : ∀ p : (Fin n → ZMod 2) × (Fin n → ZMod 2),
        (Finset.univ.filter (fun G : BinGen m n => L G = p)).card = Fintype.card (LinearMap.ker L) := by
      intro p
      obtain ⟨G₀, rfl⟩ := hsurj p
      refine Finset.card_bij
        (fun G hG => (⟨G - G₀, by simp only [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact (mem_filter.mp hG).2⟩ : LinearMap.ker L))
        (fun _ _ => mem_univ _)
        (fun G₁ _ G₂ _ h => sub_left_inj.mp (congrArg Subtype.val h))
        (fun H _ => ⟨H.1 + G₀, mem_filter.mpr ⟨mem_univ _, by simp⟩, by ext v; simp⟩)
    have htot : Fintype.card (BinGen m n) = Fintype.card (LinearMap.ker L) * (2 ^ n) ^ 2 := by
      rw [← Finset.card_univ, show (Finset.univ : Finset (BinGen m n)) =
          Finset.univ.biUnion (fun p => Finset.univ.filter (fun G => L G = p)) by ext G; simp,
        Finset.card_biUnion]
      · simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod,
          Fintype.card_fun, Fintype.card_fin, ZMod.card, sq, mul_comm]
      · intro p₁ _ p₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
        intro G h1 h2; exact hne (h1.symm.trans h2)
    have hnum : (Finset.univ.filter (fun G : BinGen m n => G x ∈ K ∧ G y ∈ K)).card =
        Fintype.card (LinearMap.ker L) * K.card ^ 2 := by
      rw [show Finset.univ.filter (fun G : BinGen m n => G x ∈ K ∧ G y ∈ K) =
          (K ×ˢ K).biUnion (fun p => Finset.univ.filter (fun G => L G = p)) by
            ext G; simp only [mem_filter, mem_univ, true_and, mem_biUnion, Finset.mem_product]
            exact ⟨fun ⟨h1, h2⟩ => ⟨(G x, G y), ⟨h1, h2⟩, rfl⟩, fun ⟨⟨u, v⟩, ⟨h1, h2⟩, hL⟩ => by
              have hGx : G x = u := congrArg Prod.fst hL
              have hGy : G y = v := congrArg Prod.snd hL
              exact ⟨hGx ▸ h1, hGy ▸ h2⟩⟩,
        Finset.card_biUnion]
      · simp_rw [hfib, Finset.sum_const, smul_eq_mul, Finset.card_product, sq, mul_comm]
      · intro p₁ _ p₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
        intro G h1 h2; exact hne (h1.symm.trans h2)
    rw [hnum, htot]; push_cast
    have hker : (Fintype.card (LinearMap.ker L) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    dsimp [a, K]; rw [div_pow]; field_simp [hker, h2n]
  -- Compute `E[|S(G)|] = lam` and `E[|S(G)|^2] = lam^2 + lam * (1 - a)`
  have hS_eq : ∀ G : BinGen m n, ((binHits t G).card : ℝ) = ∑ x ∈ NZ, if G x ∈ K then (1 : ℝ) else 0 := by
    intro G
    have hfil : binHits t G = NZ.filter (fun x => G x ∈ K) := by
      ext x; simp [binHits, NZ, K]
    rw [hfil, Finset.card_filter, Nat.cast_sum]
    refine sum_congr rfl fun x _ => by split_ifs <;> simp
  have hE1 : (∑ G : BinGen m n, ((binHits t G).card : ℝ)) / (Fintype.card (BinGen m n) : ℝ) = lam := by
    simp_rw [hS_eq]
    rw [Finset.sum_comm, Finset.sum_div]
    have hterm : ∀ x ∈ NZ, (∑ G : BinGen m n, if G x ∈ K then (1 : ℝ) else 0) /
        (Fintype.card (BinGen m n) : ℝ) = a := by
      intro x hx
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact hsingle x hx
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hNZ_card]
  have hE2 : (∑ G : BinGen m n, ((binHits t G).card : ℝ) ^ 2) / (Fintype.card (BinGen m n) : ℝ) =
      lam ^ 2 + lam * (1 - a) := by
    have hsq : ∀ G : BinGen m n, ((binHits t G).card : ℝ) ^ 2 =
        ∑ x ∈ NZ, ∑ y ∈ NZ, if G x ∈ K ∧ G y ∈ K then (1 : ℝ) else 0 := by
      intro G
      rw [hS_eq G, sq, Finset.sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun y _ => by split_ifs <;> simp_all
    simp_rw [hsq]
    rw [Finset.sum_comm, Finset.sum_div]
    have houter : ∀ x ∈ NZ,
        (∑ G : BinGen m n, ∑ y ∈ NZ, if G x ∈ K ∧ G y ∈ K then (1 : ℝ) else 0) /
          (Fintype.card (BinGen m n) : ℝ) = a + ((NZ.card : ℝ) - 1) * a ^ 2 := by
      intro x hx
      rw [Finset.sum_comm, Finset.sum_div]
      rw [← Finset.add_sum_erase _ _ hx]
      have hdiag : (∑ G : BinGen m n, if G x ∈ K ∧ G x ∈ K then (1 : ℝ) else 0) /
          (Fintype.card (BinGen m n) : ℝ) = a := by
        simp only [and_self]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact hsingle x hx
      have hoff : ∀ y ∈ NZ.erase x,
          (∑ G : BinGen m n, if G x ∈ K ∧ G y ∈ K then (1 : ℝ) else 0) /
            (Fintype.card (BinGen m n) : ℝ) = a ^ 2 := by
        intro y hy
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact hpair x hx y (Finset.mem_of_mem_erase hy) (Ne.symm (Finset.ne_of_mem_erase hy))
      rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem hx, Nat.cast_sub (Finset.one_le_card.mpr ⟨x, hx⟩), Nat.cast_one]
    rw [Finset.sum_congr rfl houter, Finset.sum_const, nsmul_eq_mul, hNZ_card]
    dsimp [lam]; ring
  have hVar : (∑ G : BinGen m n, (((binHits t G).card : ℝ) - lam) ^ 2) /
      (Fintype.card (BinGen m n) : ℝ) ≤ lam := by
    have hexp : ∑ G : BinGen m n, (((binHits t G).card : ℝ) - lam) ^ 2 =
        (∑ G : BinGen m n, ((binHits t G).card : ℝ) ^ 2) -
        2 * lam * (∑ G : BinGen m n, ((binHits t G).card : ℝ)) +
        (Fintype.card (BinGen m n) : ℝ) * lam ^ 2 := by
      have h1 : ∀ G : BinGen m n, (((binHits t G).card : ℝ) - lam) ^ 2 =
          ((binHits t G).card : ℝ) ^ 2 - 2 * lam * ((binHits t G).card : ℝ) + lam ^ 2 := fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hexp, add_div, sub_div, mul_div_assoc, hE2, hE1, mul_div_cancel_left₀ _ (ne_of_gt hcardG_pos)]
    nlinarith
  -- Markov's inequality on `(|S(G)| - lam)^2`
  have hmarkov : ((s - 1) * lam) ^ 2 *
      (((Finset.univ.filter (fun G : BinGen m n => s * lam < ((binHits t G).card : ℝ))).card : ℝ) /
        (Fintype.card (BinGen m n) : ℝ)) ≤ lam := by
    have hsum_le : ((s - 1) * lam) ^ 2 *
        ((Finset.univ.filter (fun G : BinGen m n => s * lam < ((binHits t G).card : ℝ))).card : ℝ) ≤
        ∑ G : BinGen m n, (((binHits t G).card : ℝ) - lam) ^ 2 := by
      calc ((s - 1) * lam) ^ 2 *
            ((Finset.univ.filter (fun G : BinGen m n => s * lam < ((binHits t G).card : ℝ))).card : ℝ)
          = ∑ _G ∈ Finset.univ.filter (fun G : BinGen m n => s * lam < ((binHits t G).card : ℝ)),
              ((s - 1) * lam) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ G ∈ Finset.univ.filter (fun G : BinGen m n => s * lam < ((binHits t G).card : ℝ)),
              (((binHits t G).card : ℝ) - lam) ^ 2 := by
            refine Finset.sum_le_sum fun G hG => ?_
            have hlt : s * lam < ((binHits t G).card : ℝ) := (mem_filter.mp hG).2
            have h1 : (s - 1) * lam ≤ ((binHits t G).card : ℝ) - lam := by linarith
            have h0 : 0 ≤ (s - 1) * lam := mul_nonneg (by linarith) (le_of_lt hlam_pos)
            nlinarith
        _ ≤ ∑ G : BinGen m n, (((binHits t G).card : ℝ) - lam) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg (fun G => sq_nonneg _)
    calc ((s - 1) * lam) ^ 2 *
          (((Finset.univ.filter (fun G : BinGen m n => s * lam < ((binHits t G).card : ℝ))).card : ℝ) /
            (Fintype.card (BinGen m n) : ℝ))
        = (((s - 1) * lam) ^ 2 *
            ((Finset.univ.filter (fun G : BinGen m n => s * lam < ((binHits t G).card : ℝ))).card : ℝ)) /
          (Fintype.card (BinGen m n) : ℝ) := by ring
      _ ≤ (∑ G : BinGen m n, (((binHits t G).card : ℝ) - lam) ^ 2) /
          (Fintype.card (BinGen m n) : ℝ) :=
          div_le_div_of_nonneg_right hsum_le (le_of_lt hcardG_pos)
      _ ≤ lam := hVar
  have hden_pos : 0 < ((s - 1) * lam) ^ 2 := by
    have : 0 < (s - 1) * lam := mul_pos (by linarith) hlam_pos
    positivity
  have hdiv : ((Finset.univ.filter (fun G : BinGen m n => s * lam < ((binHits t G).card : ℝ))).card : ℝ) /
      (Fintype.card (BinGen m n) : ℝ) ≤ lam / ((s - 1) * lam) ^ 2 :=
    (le_div_iff₀' hden_pos).mpr hmarkov
  have hsimp : lam / ((s - 1) * lam) ^ 2 = 1 / ((s - 1) ^ 2 * lam) := by
    field_simp [ne_of_gt hlam_pos, show s - 1 ≠ 0 by linarith]
  linarith

/-- **Conditional hit bound in the quotient `𝔽_2^m / span(C)`:**
Given a binary circuit `C` of size `j + 1`, `W = span(C)`, a set `T ⊆ 𝔽_2^m \ W` linearly
independent modulo `W`, and `y ∈ (𝔽_2^m \ W) \ T` with `y = ∑_{u ∈ I} u + ∑_{c ∈ H} c`
(`I ⊆ T` nonempty, `H ⊆ C`, `|H| < |C|`, `h = |H|`, `l = |I|`), we have
`Pr[y ∈ S(G) ∧ C ⊆ S(G) ∧ T ⊆ S(G)] ≤ a^{j + |T|} * P_{h + l} * P_{j - h}`. -/
lemma prob_hit_given_circuit_and_indep {m n t : ℕ}
    (C : Finset (Fin m → ZMod 2)) (hC : IsBinCircuit C)
    (T : Finset (Fin m → ZMod 2))
    (hT_ind : LinearIndependent (ZMod 2)
      (fun u : ↥T => Submodule.Quotient.mk (p := Submodule.span (ZMod 2) (C : Set (Fin m → ZMod 2))) u.1))
    (H : Finset (Fin m → ZMod 2)) (hHsub : H ⊆ C) (hHlt : H.card < C.card)
    (I : Finset (Fin m → ZMod 2)) (hIsub : I ⊆ T)
    (y : Fin m → ZMod 2) (hy_eq : y = (∑ u ∈ I, u) + (∑ c ∈ H, c)) :
    let j := C.card - 1
    let a : ℝ := ((hammingBall (ZMod 2) n t).card : ℝ) / (2 : ℝ) ^ n
    ((Finset.univ.filter (fun G : BinGen m n =>
        y ∈ binHits t G ∧ C ⊆ binHits t G ∧ T ⊆ binHits t G)).card : ℝ) /
      (Fintype.card (BinGen m n) : ℝ) ≤
    a ^ (j + T.card) * binReturnProb n t (H.card + I.card) * binReturnProb n t (j - H.card) := by
  intro j a
  -- Pick `c_* ∈ C \ H`!
  have hCH_ne : (C \ H).Nonempty := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hHsub]; omega)
  obtain ⟨c₀, hc₀_sdiff⟩ := hCH_ne
  have hc₀_C : c₀ ∈ C := (mem_sdiff.mp hc₀_sdiff).1
  have hc₀_notH : c₀ ∉ H := (mem_sdiff.mp hc₀_sdiff).2
  let C' := C.erase c₀
  have hC'_card : C'.card = j := by dsimp [C', j]; exact Finset.card_erase_of_mem hc₀_C
  have hC'_ind : LinearIndependent (ZMod 2) (fun x : ↥C' => x.1) := hC.2.2.2 c₀ hc₀_C
  have hc₀_sum : c₀ = ∑ x ∈ C', x := by
    have hsum := hC.2.2.1
    rw [← Finset.add_sum_erase C (fun x => x) hc₀_C] at hsum
    have h1 : c₀ = -(∑ x ∈ C', x) := eq_neg_of_add_eq_zero_left hsum
    have hneg : -(∑ x ∈ C', x) = ∑ x ∈ C', x := by
      funext r; rcases zmod2_eq_zero_or_one ((∑ x ∈ C', x) r) with h | h <;> simp [h]
    rw [h1, hneg]
  let W := Submodule.span (ZMod 2) (C : Set (Fin m → ZMod 2))
  have hC'_span : Submodule.span (ZMod 2) (C' : Set (Fin m → ZMod 2)) = W := by
    apply le_antisymm
    · exact Submodule.span_mono (Finset.coe_subset.mpr (erase_subset c₀ C))
    · rw [Submodule.span_le]
      intro x hx
      by_cases hxc : x = c₀
      · subst hxc; rw [hc₀_sum]
        exact Submodule.sum_mem _ fun z hz => Submodule.subset_span hz
      · exact Submodule.subset_span (Finset.mem_erase.mpr ⟨hxc, hx⟩)
  -- `C'` and `T` are disjoint, and `B := C' ∪ T` is linearly independent of size `j + T.card`!
  have hdisj_CT : Disjoint C' T := by
    rw [Finset.disjoint_left]
    intro x hxC' hxT
    have hxW : x ∈ W := Submodule.subset_span (Finset.mem_of_mem_erase hxC')
    have hmk0 : Submodule.Quotient.mk (p := W) x = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hxW
    have hne0 := hT_ind.ne_zero ⟨x, hxT⟩
    exact hne0 hmk0
  let B := C' ∪ T
  have hB_card : B.card = j + T.card := by
    rw [Finset.card_union_of_disjoint hdisj_CT, hC'_card]
  have hB_ind : LinearIndependent (ZMod 2) (fun x : ↥B => x.1) := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hcoeff
    -- Project to `⧸ W` to kill `C'` and deduce `coeff` vanishes on `T`!
    have hT0 : ∀ u : ↥T, coeff ⟨u.1, mem_union_right C' u.2⟩ = 0 := by
      have hq : ∑ u : ↥T, coeff ⟨u.1, mem_union_right C' u.2⟩ •
          Submodule.Quotient.mk (p := W) u.1 = 0 := by
        have hmap := congrArg (Submodule.mkQ W) hcoeff
        rw [map_sum, map_zero, sum_union_subtype hdisj_CT] at hmap
        have hC'0 : ∑ x : ↥C', Submodule.mkQ W (coeff ⟨x.1, mem_union_left T x.2⟩ • x.1) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [map_smul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span (Finset.mem_of_mem_erase x.2)), smul_zero]
        rw [hC'0, zero_add] at hmap
        simpa [map_smul] using hmap
      exact Fintype.linearIndependent_iff.mp hT_ind _ hq
    intro x
    by_cases hxT : x.1 ∈ T
    · exact hT0 ⟨x.1, hxT⟩
    · have hxC' : x.1 ∈ C' := (mem_union.mp x.2).resolve_right hxT
      have hC'sum : ∑ z : ↥C', coeff ⟨z.1, mem_union_left T z.2⟩ • z.1 = 0 := by
        rw [← hcoeff, sum_union_subtype hdisj_CT]
        have hTz : ∑ z : ↥T, coeff ⟨z.1, mem_union_right C' z.2⟩ • z.1 = 0 :=
          Finset.sum_eq_zero fun z _ => by rw [hT0 z, zero_smul]
        rw [hTz, add_zero]
      have := Fintype.linearIndependent_iff.mp hC'_ind _ hC'sum ⟨x.1, hxC'⟩
      simpa using this
  -- Evaluate `G` on `B`: surjective linear map `L : BinGen m n →ₗ (↥B → 𝔽_2^n)`!
  let K := hammingBall (ZMod 2) n t
  let L : BinGen m n →ₗ[ZMod 2] (↥B → (Fin n → ZMod 2)) :=
    { toFun := fun G x => G x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective L := by
    intro Z
    let bas := Module.Basis.span hB_ind
    let f : Submodule.span (ZMod 2) (Set.range (fun x : ↥B => x.1)) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      bas.constr (ZMod 2) Z
    obtain ⟨G, hG⟩ := f.exists_extend
    refine ⟨G, funext fun x => ?_⟩
    have hxmem : x.1 ∈ Submodule.span (ZMod 2) (Set.range (fun z : ↥B => z.1)) :=
      Submodule.subset_span ⟨x, rfl⟩
    have h1 : G x.1 = f ⟨x.1, hxmem⟩ := by simpa using LinearMap.congr_fun hG ⟨x.1, hxmem⟩
    change G x.1 = Z x
    rw [h1]
    have hbx : (⟨x.1, hxmem⟩ : Submodule.span (ZMod 2) (Set.range (fun z : ↥B => z.1))) = bas x :=
      (Module.Basis.span_apply hB_ind x).symm
    rw [hbx, Module.Basis.constr_basis]
  have hfib : ∀ Z : ↥B → (Fin n → ZMod 2),
      (Finset.univ.filter (fun G : BinGen m n => L G = Z)).card = Fintype.card (LinearMap.ker L) := by
    intro Z
    obtain ⟨G₀, rfl⟩ := hsurj Z
    refine Finset.card_bij
      (fun G hG => (⟨G - G₀, by simp only [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact (mem_filter.mp hG).2⟩ : LinearMap.ker L))
      (fun _ _ => mem_univ _)
      (fun G₁ _ G₂ _ h => sub_left_inj.mp (congrArg Subtype.val h))
      (fun H' _ => ⟨H'.1 + G₀, mem_filter.mpr ⟨mem_univ _, by simp⟩, by ext v; simp⟩)
  have htot : Fintype.card (BinGen m n) = Fintype.card (LinearMap.ker L) * (2 ^ n) ^ (j + T.card) := by
    rw [← Finset.card_univ, show (Finset.univ : Finset (BinGen m n)) =
        Finset.univ.biUnion (fun Z => Finset.univ.filter (fun G => L G = Z)) by ext G; simp,
      Finset.card_biUnion]
    · simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card, hB_card]
      ring
    · intro Z₁ _ Z₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
      intro G h1 h2; exact hne (h1.symm.trans h2)
  -- Split `B` into `B₁ = H ∪ I` (size `H.card + I.card`), `B₂ = C' \ H` (size `j - H.card`), and `B₃ = T \ I`!
  have hH_sub_C' : H ⊆ C' := fun c hc => Finset.mem_erase.mpr ⟨fun h => hc₀_notH (h ▸ hc), hHsub hc⟩
  let B₁ := H ∪ I
  let B₂ := C' \ H
  let B₃ := T \ I
  have hdisj_HI : Disjoint H I := Disjoint.mono hH_sub_C' hIsub hdisj_CT
  have hB₁_card : B₁.card = H.card + I.card := Finset.card_union_of_disjoint hdisj_HI
  have hB₂_card : B₂.card = j - H.card := by rw [Finset.card_sdiff_of_subset hH_sub_C', hC'_card]
  have hB₃_card : B₃.card = T.card - I.card := Finset.card_sdiff_of_subset hIsub
  have hB₁_sub : B₁ ⊆ B := Finset.union_subset_union hH_sub_C' hIsub
  have hB₂_sub : B₂ ⊆ B := (sdiff_subset).trans subset_union_left
  have hB₃_sub : B₃ ⊆ B := (sdiff_subset).trans subset_union_right
  have hdisj_12 : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxC' := (mem_sdiff.mp hx2).1
    have hxnotH := (mem_sdiff.mp hx2).2
    rcases mem_union.mp hx1 with hxH | hxI
    · exact hxnotH hxH
    · exact Finset.disjoint_left.mp hdisj_CT hxC' (hIsub hxI)
  have hdisj_13 : Disjoint B₁ B₃ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx3
    have hxT := (mem_sdiff.mp hx3).1
    have hxnotI := (mem_sdiff.mp hx3).2
    rcases mem_union.mp hx1 with hxH | hxI
    · exact Finset.disjoint_left.mp hdisj_CT (hH_sub_C' hxH) hxT
    · exact hxnotI hxI
  have hdisj_23 : Disjoint B₂ B₃ := Disjoint.mono sdiff_subset sdiff_subset hdisj_CT
  have hB_part : B₁ ∪ B₂ ∪ B₃ = B := by
    ext x
    simp only [Finset.mem_union, B₁, B₂, B₃, B, Finset.mem_sdiff]
    constructor
    · rintro (((hxH | hxI) | ⟨hxC', _⟩) | ⟨hxT, _⟩)
      · exact Or.inl (hH_sub_C' hxH)
      · exact Or.inr (hIsub hxI)
      · exact Or.inl hxC'
      · exact Or.inr hxT
    · rintro (hxC' | hxT)
      · by_cases hxH : x ∈ H
        · exact Or.inl (Or.inl (Or.inl hxH))
        · exact Or.inl (Or.inr ⟨hxC', hxH⟩)
      · by_cases hxI : x ∈ I
        · exact Or.inl (Or.inl (Or.inr hxI))
        · exact Or.inr ⟨hxT, hxI⟩
  -- For any `G`, the event `y ∈ S(G) ∧ C ⊆ S(G) ∧ T ⊆ S(G)` implies:
  -- `∀ x ∈ B, G x ∈ K`, `∑ x ∈ B₁, G x ∈ K`, and `(∑ x ∈ H, G x) + (∑ x ∈ B₂, G x) ∈ K`!
  let GoodZ := Finset.univ.filter (fun Z : ↥B → (Fin n → ZMod 2) =>
    (∀ x, Z x ∈ K) ∧
    (∑ x ∈ B₁.attach, Z ⟨x.1, hB₁_sub x.2⟩) ∈ K ∧
    ((∑ x ∈ H.attach, Z ⟨x.1, subset_union_left (hH_sub_C' x.2)⟩) +
     (∑ x ∈ B₂.attach, Z ⟨x.1, hB₂_sub x.2⟩)) ∈ K)
  have hsub_ev : Finset.univ.filter (fun G : BinGen m n =>
        y ∈ binHits t G ∧ C ⊆ binHits t G ∧ T ⊆ binHits t G) ⊆
      GoodZ.biUnion (fun Z => Finset.univ.filter (fun G => L G = Z)) := by
    intro G hG
    rcases (mem_filter.mp hG).2 with ⟨hyS, hCS, hTS⟩
    refine mem_biUnion.mpr ⟨L G, mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    · intro x
      rcases mem_union.mp x.2 with hxC' | hxT
      · exact (mem_filter.mp (hCS (Finset.mem_of_mem_erase hxC'))).2.2
      · exact (mem_filter.mp (hTS hxT)).2.2
    · have hsum : ∑ x ∈ B₁.attach, L G ⟨x.1, hB₁_sub x.2⟩ = G y := by
        rw [hy_eq, map_add, map_sum, map_sum]
        have h1 : ∑ x ∈ B₁.attach, G x.1 = ∑ x ∈ B₁, G x := Finset.sum_attach B₁ (fun x => G x)
        change ∑ x ∈ B₁.attach, G x.1 = _
        rw [h1, Finset.sum_union hdisj_HI, add_comm]
      rw [hsum]; exact (mem_filter.mp hyS).2.2
    · have hsum : (∑ x ∈ H.attach, L G ⟨x.1, subset_union_left (hH_sub_C' x.2)⟩) +
          (∑ x ∈ B₂.attach, L G ⟨x.1, hB₂_sub x.2⟩) = G c₀ := by
        rw [hc₀_sum, map_sum]
        change (∑ x ∈ H.attach, G x.1) + (∑ x ∈ B₂.attach, G x.1) = _
        rw [Finset.sum_attach H (fun x => G x), Finset.sum_attach B₂ (fun x => G x),
          add_comm, Finset.sum_sdiff hH_sub_C']
      rw [hsum]; exact (mem_filter.mp (hCS hc₀_C)).2.2
  -- Bound `GoodZ.card` by factoring `(Z|_{B₁}, Z|_{B₂}, Z|_{B₃}) ∈ K^{B₁} × K^{B₂} × K^{B₃}` and applying `binary_radial_monotonicity`!
  have hGood_card : (GoodZ.card : ℝ) ≤
      ((K.card : ℝ) ^ (j + T.card)) * binReturnProb n t (H.card + I.card) * binReturnProb n t (j - H.card) := by
    let e1 : Fin (H.card + I.card) ≃ ↥B₁ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB₁_card])).symm
    let e2 : Fin (j - H.card) ≃ ↥B₂ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB₂_card])).symm
    let S1 := Finset.univ.filter (fun U₁ : ↥B₁ → ↥K => (∑ x : ↥B₁, (U₁ x).1) ∈ K)
    let S2 (U₁ : ↥B₁ → ↥K) := Finset.univ.filter (fun U₂ : ↥B₂ → ↥K =>
      (∑ x : ↥B₂, (U₂ x).1) + (∑ x ∈ H.attach, (U₁ ⟨x.1, mem_union_left I x.2⟩).1) ∈ K)
    -- Map `GoodZ.attach` injectively into `(S1.sigma S2) ×ˢ (univ : Finset (↥B₃ → ↥K))`!
    have hcard_le : GoodZ.card ≤
        (∑ U₁ ∈ S1, (S2 U₁).card) * Fintype.card (↥B₃ → ↥K) := by
      let Target := (S1.sigma S2) ×ˢ (Finset.univ : Finset (↥B₃ → ↥K))
      have hTcard : Target.card = (∑ U₁ ∈ S1, (S2 U₁).card) * Fintype.card (↥B₃ → ↥K) := by
        rw [Finset.card_product, Finset.card_sigma, Finset.card_univ]
      rw [← hTcard, ← Finset.card_attach (s := GoodZ)]
      refine Finset.card_le_card_of_injOn
        (fun Z => (⟨fun x : ↥B₁ => ⟨Z.1 ⟨x.1, hB₁_sub x.2⟩, (mem_filter.mp Z.2).2.1 _⟩,
                    fun x : ↥B₂ => ⟨Z.1 ⟨x.1, hB₂_sub x.2⟩, (mem_filter.mp Z.2).2.1 _⟩⟩,
                   fun x : ↥B₃ => ⟨Z.1 ⟨x.1, hB₃_sub x.2⟩, (mem_filter.mp Z.2).2.1 _⟩))
        ?_ ?_
      · intro Z _
        refine Finset.mem_product.mpr ⟨Finset.mem_sigma.mpr ⟨?_, ?_⟩, mem_univ _⟩
        · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          have h1 := (mem_filter.mp Z.2).2.2.1
          rwa [← Finset.univ_eq_attach] at h1
        · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          have h2 := (mem_filter.mp Z.2).2.2.2
          rw [add_comm] at h2
          rwa [← Finset.univ_eq_attach] at h2
      · intro Z₁ _ Z₂ _ h
        apply Subtype.ext
        funext x
        have hxmem : x.1 ∈ B₁ ∪ B₂ ∪ B₃ := hB_part.symm ▸ x.2
        have h1 : (fun u : ↥B₁ => (⟨Z₁.1 ⟨u.1, hB₁_sub u.2⟩, (mem_filter.mp Z₁.2).2.1 _⟩ : ↥K)) =
            (fun u : ↥B₁ => (⟨Z₂.1 ⟨u.1, hB₁_sub u.2⟩, (mem_filter.mp Z₂.2).2.1 _⟩ : ↥K)) :=
          congrArg Sigma.fst (congrArg Prod.fst h)
        have h2 : (fun u : ↥B₂ => (⟨Z₁.1 ⟨u.1, hB₂_sub u.2⟩, (mem_filter.mp Z₁.2).2.1 _⟩ : ↥K)) =
            (fun u : ↥B₂ => (⟨Z₂.1 ⟨u.1, hB₂_sub u.2⟩, (mem_filter.mp Z₂.2).2.1 _⟩ : ↥K)) := by
          have hsig := congrArg Prod.fst h
          exact eq_of_heq (Sigma.ext_iff.mp hsig).2
        have h3 : (fun u : ↥B₃ => (⟨Z₁.1 ⟨u.1, hB₃_sub u.2⟩, (mem_filter.mp Z₁.2).2.1 _⟩ : ↥K)) =
            (fun u : ↥B₃ => (⟨Z₂.1 ⟨u.1, hB₃_sub u.2⟩, (mem_filter.mp Z₂.2).2.1 _⟩ : ↥K)) :=
          congrArg Prod.snd h
        rcases mem_union.mp hxmem with hx12 | hx3
        · rcases mem_union.mp hx12 with hx1 | hx2
          · exact congrArg Subtype.val (congrFun h1 ⟨x.1, hx1⟩)
          · exact congrArg Subtype.val (congrFun h2 ⟨x.1, hx2⟩)
        · exact congrArg Subtype.val (congrFun h3 ⟨x.1, hx3⟩)
    -- Bound `(S2 U₁).card` by `K.card ^ (j - H.card) * binReturnProb n t (j - H.card)` via `binary_radial_monotonicity`!
    have hK_pos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast card_hammingBall_pos (F := ZMod 2) n t
    have hS2_le : ∀ U₁ : ↥B₁ → ↥K, ((S2 U₁).card : ℝ) ≤
        (K.card : ℝ) ^ (j - H.card) * binReturnProb n t (j - H.card) := by
      intro U₁
      let z := ∑ x ∈ H.attach, (U₁ ⟨x.1, mem_union_left I x.2⟩).1
      have hbij : (S2 U₁).card = (Finset.univ.filter (fun U : Fin (j - H.card) → ↥K =>
          (∑ i : Fin (j - H.card), (U i).1) + z ∈ K)).card := by
        refine Finset.card_bij (fun U₂ _ => fun i : Fin (j - H.card) => U₂ (e2 i))
          (fun U₂ hU₂ => mem_filter.mpr ⟨mem_univ _, by
            have h := (mem_filter.mp hU₂).2
            rwa [← Equiv.sum_comp e2 (fun x : ↥B₂ => (U₂ x).1)] at h⟩)
          (fun U₂ _ U₂' _ h => funext fun x => by simpa using congrFun h (e2.symm x))
          (fun U hU => ⟨fun x => U (e2.symm x), mem_filter.mpr ⟨mem_univ _, by
            have h := (mem_filter.mp hU).2
            have heq : ∑ x : ↥B₂, (U (e2.symm x)).1 = ∑ i : Fin (j - H.card), (U i).1 :=
              Equiv.sum_comp e2.symm (fun i => (U i).1)
            rwa [heq]⟩, by funext i; simp⟩)
      have hmono := (binary_radial_monotonicity n t).1 (j - H.card) z
      unfold binShiftedReturnProb at hmono
      rw [div_le_iff₀ (pow_pos hK_pos _)] at hmono
      rw [hbij]
      simpa [mul_comm] using hmono
    have hS1_eq : (S1.card : ℝ) = (K.card : ℝ) ^ (H.card + I.card) * binReturnProb n t (H.card + I.card) := by
      have hbij : S1.card = (Finset.univ.filter (fun U : Fin (H.card + I.card) → ↥K =>
          (∑ i : Fin (H.card + I.card), (U i).1) ∈ K)).card := by
        refine Finset.card_bij (fun U₁ _ => fun i : Fin (H.card + I.card) => U₁ (e1 i))
          (fun U₁ hU₁ => mem_filter.mpr ⟨mem_univ _, by
            have h := (mem_filter.mp hU₁).2
            rwa [← Equiv.sum_comp e1 (fun x : ↥B₁ => (U₁ x).1)] at h⟩)
          (fun U₁ _ U₁' _ h => funext fun x => by simpa using congrFun h (e1.symm x))
          (fun U hU => ⟨fun x => U (e1.symm x), mem_filter.mpr ⟨mem_univ _, by
            have h := (mem_filter.mp hU).2
            have heq : ∑ x : ↥B₁, (U (e1.symm x)).1 = ∑ i : Fin (H.card + I.card), (U i).1 :=
              Equiv.sum_comp e1.symm (fun i => (U i).1)
            rwa [heq]⟩, by funext i; simp⟩)
      rw [binReturnProb_eq_card]
      dsimp only [K] at hbij ⊢
      rw [← hbij]
      have hpow_ne : ((hammingBall (ZMod 2) n t).card : ℝ) ^ (H.card + I.card) ≠ 0 := pow_ne_zero _ (ne_of_gt hK_pos)
      rw [mul_div_cancel₀ _ hpow_ne]
    have hB3_card_eq : (Fintype.card (↥B₃ → ↥K) : ℝ) = (K.card : ℝ) ^ (T.card - I.card) := by
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, hB₃_card]; push_cast; rfl
    have hcast : (GoodZ.card : ℝ) ≤ (∑ U₁ ∈ S1, ((S2 U₁).card : ℝ)) * (Fintype.card (↥B₃ → ↥K) : ℝ) := by
      exact_mod_cast hcard_le
    have hsum_le : ∑ U₁ ∈ S1, ((S2 U₁).card : ℝ) ≤
        (S1.card : ℝ) * ((K.card : ℝ) ^ (j - H.card) * binReturnProb n t (j - H.card)) := by
      calc ∑ U₁ ∈ S1, ((S2 U₁).card : ℝ)
          ≤ ∑ _U₁ ∈ S1, ((K.card : ℝ) ^ (j - H.card) * binReturnProb n t (j - H.card)) :=
            Finset.sum_le_sum fun U₁ _ => hS2_le U₁
        _ = (S1.card : ℝ) * ((K.card : ℝ) ^ (j - H.card) * binReturnProb n t (j - H.card)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hexp_eq : (H.card + I.card) + (j - H.card) + (T.card - I.card) = j + T.card := by
      have hHle : H.card ≤ j := by omega
      have hIle : I.card ≤ T.card := Finset.card_le_card hIsub
      omega
    calc (GoodZ.card : ℝ)
        ≤ (∑ U₁ ∈ S1, ((S2 U₁).card : ℝ)) * (Fintype.card (↥B₃ → ↥K) : ℝ) := hcast
      _ ≤ ((S1.card : ℝ) * ((K.card : ℝ) ^ (j - H.card) * binReturnProb n t (j - H.card))) *
            (K.card : ℝ) ^ (T.card - I.card) := by
          rw [hB3_card_eq]
          exact mul_le_mul_of_nonneg_right hsum_le (pow_nonneg (Nat.cast_nonneg _) _)
      _ = ((K.card : ℝ) ^ (H.card + I.card) * (K.card : ℝ) ^ (j - H.card) * (K.card : ℝ) ^ (T.card - I.card)) *
            binReturnProb n t (H.card + I.card) * binReturnProb n t (j - H.card) := by
          rw [hS1_eq]; ring
      _ = (K.card : ℝ) ^ (j + T.card) *
            binReturnProb n t (H.card + I.card) * binReturnProb n t (j - H.card) := by
          rw [← pow_add, ← pow_add, hexp_eq]
  -- Finish by dividing `card(biUnion) = card(ker L) * GoodZ.card` by `card(BinGen m n) = card(ker L) * (2^n)^(j + |T|)`!
  have hnum_le : ((Finset.univ.filter (fun G : BinGen m n =>
        y ∈ binHits t G ∧ C ⊆ binHits t G ∧ T ⊆ binHits t G)).card : ℝ) ≤
      (Fintype.card (LinearMap.ker L) : ℝ) * (GoodZ.card : ℝ) := by
    have hbi : (GoodZ.biUnion (fun Z => Finset.univ.filter (fun G => L G = Z))).card =
        Fintype.card (LinearMap.ker L) * GoodZ.card := by
      rw [Finset.card_biUnion]
      · simp_rw [hfib, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro Z₁ _ Z₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
        intro G h1 h2; exact hne (h1.symm.trans h2)
    have hnat := (Finset.card_le_card hsub_ev).trans_eq hbi
    exact_mod_cast hnat
  have hker_pos : (0 : ℝ) < (Fintype.card (LinearMap.ker L) : ℝ) := by exact_mod_cast Fintype.card_pos
  have h2n_pos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ (j + T.card) := by positivity
  rw [htot]; push_cast
  calc ((Finset.univ.filter (fun G : BinGen m n =>
          y ∈ binHits t G ∧ C ⊆ binHits t G ∧ T ⊆ binHits t G)).card : ℝ) /
        ((Fintype.card (LinearMap.ker L) : ℝ) * ((2 : ℝ) ^ n) ^ (j + T.card))
      ≤ ((Fintype.card (LinearMap.ker L) : ℝ) * (GoodZ.card : ℝ)) /
        ((Fintype.card (LinearMap.ker L) : ℝ) * ((2 : ℝ) ^ n) ^ (j + T.card)) :=
        div_le_div_of_nonneg_right hnum_le (by positivity)
    _ = (GoodZ.card : ℝ) / ((2 : ℝ) ^ n) ^ (j + T.card) :=
        mul_div_mul_left _ _ (ne_of_gt hker_pos)
    _ ≤ ((K.card : ℝ) ^ (j + T.card) * binReturnProb n t (H.card + I.card) * binReturnProb n t (j - H.card)) /
        ((2 : ℝ) ^ n) ^ (j + T.card) :=
        div_le_div_of_nonneg_right hGood_card (le_of_lt h2n_pos)
    _ = a ^ (j + T.card) * binReturnProb n t (H.card + I.card) * binReturnProb n t (j - H.card) := by
        dsimp [a, K]; rw [div_pow]; ring

/-- Product Bernoulli identities on `Finset α`:
(1) marginal probability `∑_{D ⊇ T} a^{|D|} (1 - a)^{|α| - |D|} = a^{|T|}`;
(2) PGF `∑_D a^{|D|} (1 - a)^{|α| - |D|} (1 - p)^{|D|} = (1 - p a)^{|α|}`. -/
private lemma bern_prod_identities {α : Type*} [Fintype α] [DecidableEq α] (a p : ℝ) :
    (∀ T : Finset α,
      ∑ D : Finset α, a ^ D.card * (1 - a) ^ (Fintype.card α - D.card) * (if T ⊆ D then (1 : ℝ) else 0) =
      a ^ T.card) ∧
    (∑ D : Finset α, a ^ D.card * (1 - a) ^ (Fintype.card α - D.card) * (1 - p) ^ D.card =
      (1 - p * a) ^ Fintype.card α) := by
  -- General identity: `∑ D ⊆ S, u^{|D|} v^{|S| - |D|} = (u + v)^{|S|}`
  have hbinom : ∀ (S : Finset α) (u v : ℝ),
      ∑ D ∈ S.powerset, u ^ D.card * v ^ (S.card - D.card) = (u + v) ^ S.card := by
    intro S u v
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x S hx ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image (fun A _ B _ h => by
          have := congrArg (fun E => E.erase x) h
          have hxA : x ∉ A := fun h' => hx (Finset.mem_powerset.mp ‹A ∈ S.powerset› h')
          have hxB : x ∉ B := fun h' => hx (Finset.mem_powerset.mp ‹B ∈ S.powerset› h')
          simpa [Finset.erase_insert hxA, Finset.erase_insert hxB] using this)]
        have h1 : ∑ D ∈ S.powerset, u ^ D.card * v ^ ((insert x S).card - D.card) =
            v * ∑ D ∈ S.powerset, u ^ D.card * v ^ (S.card - D.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun D hD => ?_
          have hle : D.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp hD)
          rw [Finset.card_insert_of_notMem hx, Nat.succ_sub hle, pow_succ]; ring
        have h2 : ∑ D ∈ S.powerset, u ^ (insert x D).card * v ^ ((insert x S).card - (insert x D).card) =
            u * ∑ D ∈ S.powerset, u ^ D.card * v ^ (S.card - D.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun D hD => ?_
          have hxD : x ∉ D := fun h' => hx (Finset.mem_powerset.mp hD h')
          rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hxD,
            Nat.succ_sub_succ_eq_sub, pow_succ]; ring
        rw [h1, h2, ih, Finset.card_insert_of_notMem hx, pow_succ]; ring
      · rw [Finset.disjoint_left]
        intro E hE1 hE2
        rcases Finset.mem_image.mp hE2 with ⟨D, _, rfl⟩
        exact hx (Finset.mem_powerset.mp hE1 (Finset.mem_insert_self x D))
  constructor
  · intro T
    let R := Finset.univ \ T
    have hRcard : R.card = Fintype.card α - T.card := by
      simp [R, Finset.card_sdiff, Finset.card_univ]
    have hrew : ∑ D : Finset α, a ^ D.card * (1 - a) ^ (Fintype.card α - D.card) * (if T ⊆ D then (1 : ℝ) else 0) =
        ∑ E ∈ R.powerset, a ^ (T ∪ E).card * (1 - a) ^ (Fintype.card α - (T ∪ E).card) := by
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun D _ => D \ T) ?_ ?_ ?_ ?_
      · intro D _; exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.subset_univ D) Subset.rfl)
      · intro D₁ hD₁ D₂ hD₂ h
        have h1 : T ⊆ D₁ := (mem_filter.mp hD₁).2
        have h2 : T ⊆ D₂ := (mem_filter.mp hD₂).2
        rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, h]
      · intro E hE
        have hdisj : Disjoint T E := Finset.disjoint_left.mpr fun x hxT hxE =>
          (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hE hxE)).2 hxT
        refine ⟨T ∪ E, mem_filter.mpr ⟨mem_univ _, Finset.subset_union_left⟩, ?_⟩
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxT | hxE, hnot⟩
          · exact absurd hxT hnot
          · exact hxE
        · intro hxE; exact ⟨Or.inr hxE, fun hxT => Finset.disjoint_left.mp hdisj hxT hxE⟩
      · intro D hD
        have hTD : T ⊆ D := (mem_filter.mp hD).2
        simp [Finset.union_sdiff_of_subset hTD]
    rw [hrew]
    have hterm : ∀ E ∈ R.powerset,
        a ^ (T ∪ E).card * (1 - a) ^ (Fintype.card α - (T ∪ E).card) =
        a ^ T.card * (a ^ E.card * (1 - a) ^ (R.card - E.card)) := by
      intro E hE
      have hdisj : Disjoint T E := Finset.disjoint_left.mpr fun x hxT hxE =>
        (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hE hxE)).2 hxT
      rw [Finset.card_union_of_disjoint hdisj, pow_add, hRcard, Nat.sub_add_eq]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hbinom R a (1 - a), add_sub_cancel, one_pow, mul_one]
  · have h1 : (Finset.univ : Finset (Finset α)) = (Finset.univ : Finset α).powerset := by
      ext D; simp
    have h2 : ∑ D : Finset α, a ^ D.card * (1 - a) ^ (Fintype.card α - D.card) * (1 - p) ^ D.card =
        ∑ D ∈ (Finset.univ : Finset α).powerset, (a * (1 - p)) ^ D.card * (1 - a) ^ ((Finset.univ : Finset α).card - D.card) := by
      rw [← h1]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [mul_pow, Finset.card_univ]; ring
    rw [h2, hbinom Finset.univ (a * (1 - p)) (1 - a), Finset.card_univ]
    congr 1; ring

set_option maxHeartbeats 800000 in
/-- Conditional on `C ⊆ S(G)`, any subset `T ⊆ L_out` whose quotient images modulo `W = span C`
are linearly independent has conditional inclusion probability `Pr[T ⊆ S(G) | C ⊆ S(G)] = a^{|T|}`. -/
private lemma prob_circuit_and_indep_eq {m n t j : ℕ}
    (C T : Finset (Fin m → ZMod 2))
    (hC : IsBinCircuit C) (hCcard : C.card = j + 1)
    (hT_out : ∀ x ∈ T, x ∉ Submodule.span (ZMod 2) (C : Set (Fin m → ZMod 2)))
    (hT_ind : LinearIndependent (ZMod 2)
      (fun x : ↥T => Submodule.mkQ (Submodule.span (ZMod 2) (C : Set (Fin m → ZMod 2))) x.1)) :
    let a : ℝ := ((hammingBall (ZMod 2) n t).card : ℝ) / (2 : ℝ) ^ n
    ((Finset.univ.filter (fun G : BinGen m n => C ⊆ binHits t G ∧ T ⊆ binHits t G)).card : ℝ) /
      ((Finset.univ.filter (fun G : BinGen m n => C ⊆ binHits t G)).card : ℝ) = a ^ T.card := by
  intro a
  let W := Submodule.span (ZMod 2) (C : Set (Fin m → ZMod 2))
  let K := hammingBall (ZMod 2) n t
  -- Pick `c₀ ∈ C` and let `C' = C.erase c₀` (`|C'| = j`, basis of `W`).
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c₀, hc₀⟩ := hCne
  let C' := C.erase c₀
  have hC'card : C'.card = j := by rw [Finset.card_erase_of_mem hc₀, hCcard]; omega
  have hc₀_sum : c₀ = ∑ x ∈ C', x := by
    have h0 := hC.2.2.1
    rw [← Finset.add_sum_erase C (fun x => x) hc₀] at h0
    funext i
    have hi := congrFun h0 i
    simp only [Pi.add_apply, Pi.zero_apply] at hi
    have hz2 : ∀ u v : ZMod 2, u + v = 0 → u = v := by decide
    exact hz2 _ _ hi
  have hC'_ind : LinearIndependent (ZMod 2) (fun x : ↥C' => x.1) := hC.2.2.2 c₀ hc₀
  have hspanC' : Submodule.span (ZMod 2) (C' : Set (Fin m → ZMod 2)) = W := by
    refine le_antisymm (Submodule.span_mono (by simp [C'])) (Submodule.span_le.mpr ?_)
    intro x hx
    by_cases hxc : x = c₀
    · rw [hxc, hc₀_sum]
      exact Submodule.sum_mem _ fun y hy => Submodule.subset_span (Finset.mem_coe.mpr hy)
    · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxc, hx⟩))
  have hdisj : Disjoint C' T := Finset.disjoint_left.mpr fun x hxC' hxT =>
    hT_out x hxT (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hxC')))
  let B := C' ∪ T
  have hBcard : B.card = j + T.card := by rw [Finset.card_union_of_disjoint hdisj, hC'card]
  have hB_ind : LinearIndependent (ZMod 2) (fun x : ↥B => x.1) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have hq0 : ∑ x : ↥T, f ⟨x.1, Finset.mem_union_right C' x.2⟩ • Submodule.mkQ W x.1 = 0 := by
      have h1 := congrArg (Submodule.mkQ W) hf
      rw [map_zero, map_sum, sum_union_subtype hdisj] at h1
      have hC'0 : ∑ x : ↥C', Submodule.mkQ W (f ⟨x.1, Finset.mem_union_left T x.2⟩ • x.1) = 0 :=
        Finset.sum_eq_zero fun x _ => by
          rw [map_smul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr
            (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_of_mem_erase x.2))), smul_zero]
      rw [hC'0, zero_add] at h1
      simpa only [map_smul] using h1
    have hfT : ∀ x : ↥T, f ⟨x.1, Finset.mem_union_right C' x.2⟩ = 0 :=
      Fintype.linearIndependent_iff.mp hT_ind _ hq0
    have hfC'0 : ∑ x : ↥C', f ⟨x.1, Finset.mem_union_left T x.2⟩ • x.1 = 0 := by
      rw [sum_union_subtype hdisj] at hf
      have hT0 : ∑ x : ↥T, f ⟨x.1, Finset.mem_union_right C' x.2⟩ • x.1 = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [hfT x, zero_smul]
      rwa [hT0, add_zero] at hf
    have hfC' : ∀ x : ↥C', f ⟨x.1, Finset.mem_union_left T x.2⟩ = 0 :=
      Fintype.linearIndependent_iff.mp hC'_ind _ hfC'0
    intro x
    rcases Finset.mem_union.mp x.2 with hxC' | hxT
    · exact hfC' ⟨x.1, hxC'⟩
    · exact hfT ⟨x.1, hxT⟩
  -- Evaluation map `L : BinGen m n →ₗ[ZMod 2] (↥B → Fin n → ZMod 2)` is surjective with uniform fibers!
  let L : BinGen m n →ₗ[ZMod 2] (↥B → (Fin n → ZMod 2)) :=
    { toFun := fun G x => G x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL_surj : Function.Surjective L := fun Z => by
    let bas := Module.Basis.span hB_ind
    let f : Submodule.span (ZMod 2) (Set.range (fun x : ↥B => x.1)) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      bas.constr (ZMod 2) Z
    obtain ⟨G, hG⟩ := f.exists_extend
    refine ⟨G, funext fun x => ?_⟩
    have hxmem : x.1 ∈ Submodule.span (ZMod 2) (Set.range (fun z : ↥B => z.1)) :=
      Submodule.subset_span ⟨x, rfl⟩
    have h1 : G x.1 = f ⟨x.1, hxmem⟩ := by simpa using LinearMap.congr_fun hG ⟨x.1, hxmem⟩
    change G x.1 = Z x
    rw [h1, (Module.Basis.span_apply hB_ind x).symm, Module.Basis.constr_basis]
  have hfib : ∀ Z : ↥B → (Fin n → ZMod 2),
      (Finset.univ.filter (fun G : BinGen m n => L G = Z)).card = Fintype.card (LinearMap.ker L) := by
    intro Z
    obtain ⟨G₀, hG₀⟩ := hL_surj Z
    have hbij : (Finset.univ.filter (fun G : BinGen m n => L G = Z)).card =
        (Finset.univ : Finset (LinearMap.ker L)).card := by
      refine Finset.card_bij (fun G hG => ⟨G - G₀, by
        rw [LinearMap.mem_ker, map_sub, (mem_filter.mp hG).2, hG₀, sub_self]⟩)
        (fun _ _ => mem_univ _)
        (fun G₁ _ G₂ _ h => by have := congrArg Subtype.val h; exact sub_left_inj.mp this)
        (fun H _ => ⟨H.1 + G₀, mem_filter.mpr ⟨mem_univ _, by
          rw [map_add, LinearMap.mem_ker.mp H.2, zero_add, hG₀]⟩, by ext; simp⟩)
    simpa using hbij
  have htot : Fintype.card (BinGen m n) = Fintype.card (LinearMap.ker L) * (2 ^ n) ^ (j + T.card) := by
    have h1 : Fintype.card (BinGen m n) = Fintype.card (LinearMap.ker L) * Fintype.card (↥B → Fin n → ZMod 2) := by
      have hpart : (Finset.univ : Finset (BinGen m n)) =
          (Finset.univ : Finset (↥B → Fin n → ZMod 2)).biUnion (fun Z => Finset.univ.filter (fun G => L G = Z)) := by
        ext G; simp
      calc Fintype.card (BinGen m n) = (Finset.univ : Finset (BinGen m n)).card := rfl
        _ = ∑ Z : ↥B → Fin n → ZMod 2, (Finset.univ.filter (fun G => L G = Z)).card := by
            conv_lhs => rw [hpart]
            apply Finset.card_biUnion
            intro Z₁ _ Z₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro G h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        _ = Fintype.card (LinearMap.ker L) * Fintype.card (↥B → Fin n → ZMod 2) := by
            simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    rw [h1, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, hBcard, Fintype.card_fin, ZMod.card]
  -- `G` satisfies `C ⊆ S(G) ∧ T ⊆ S(G)` iff `L G` lies in `GoodZ`!
  let GoodZ := Finset.univ.filter (fun Z : ↥B → (Fin n → ZMod 2) =>
    (∀ x : ↥C', Z ⟨x.1, Finset.mem_union_left T x.2⟩ ∈ K) ∧
    (∑ x : ↥C', Z ⟨x.1, Finset.mem_union_left T x.2⟩) ∈ K ∧
    (∀ x : ↥T, Z ⟨x.1, Finset.mem_union_right C' x.2⟩ ∈ K))
  have hT_ne0 : ∀ x ∈ T, x ≠ 0 := fun x hx hx0 => hT_out x hx (hx0 ▸ Submodule.zero_mem W)
  have hev_eq : Finset.univ.filter (fun G : BinGen m n => C ⊆ binHits t G ∧ T ⊆ binHits t G) =
      GoodZ.biUnion (fun Z => Finset.univ.filter (fun G => L G = Z)) := by
    ext G
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, GoodZ]
    constructor
    · rintro ⟨hCS, hTS⟩
      refine ⟨L G, ⟨?_, ?_, ?_⟩, rfl⟩
      · intro x; exact (mem_filter.mp (hCS (Finset.mem_of_mem_erase x.2))).2.2
      · have hsum : ∑ x : ↥C', L G ⟨x.1, Finset.mem_union_left T x.2⟩ = G c₀ := by
          rw [hc₀_sum, map_sum]; exact Finset.sum_attach C' (fun x => G x)
        rw [hsum]; exact (mem_filter.mp (hCS hc₀)).2.2
      · intro x; exact (mem_filter.mp (hTS x.2)).2.2
    · rintro ⟨Z, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · intro x hx
        refine mem_filter.mpr ⟨mem_univ _, fun hx0 => hC.2.1 (hx0 ▸ hx), ?_⟩
        by_cases hxc : x = c₀
        · rw [hxc, hc₀_sum, map_sum]
          have hsum : ∑ y ∈ C', G y = ∑ y : ↥C', L G ⟨y.1, Finset.mem_union_left T y.2⟩ :=
            (Finset.sum_attach C' (fun y => G y)).symm
          rw [hsum]; exact h2
        · exact h1 ⟨x, Finset.mem_erase.mpr ⟨hxc, hx⟩⟩
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _, hT_ne0 x hx, h3 ⟨x, hx⟩⟩
  have hGood_card : (GoodZ.card : ℝ) = (K.card : ℝ) ^ (j + T.card) * binReturnProb n t j := by
    let eC : Fin j ≃ ↥C' := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hC'card])).symm
    let S1 := Finset.univ.filter (fun U : Fin j → ↥K => (∑ i : Fin j, (U i).1) ∈ K)
    have hbij : GoodZ.card = S1.card * Fintype.card (↥T → ↥K) := by
      rw [← Finset.card_univ (α := ↥T → ↥K), ← Finset.card_product]
      refine Finset.card_bij
        (fun Z hZ => (fun i : Fin j => ⟨Z ⟨(eC i).1, Finset.mem_union_left T (eC i).2⟩, (mem_filter.mp hZ).2.1 (eC i)⟩,
                      fun x : ↥T => ⟨Z ⟨x.1, Finset.mem_union_right C' x.2⟩, (mem_filter.mp hZ).2.2.2 x⟩))
        ?_ ?_ ?_
      · intro Z hZ
        refine Finset.mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_univ _⟩
        have h := (mem_filter.mp hZ).2.2.1
        rwa [← Equiv.sum_comp eC (fun x : ↥C' => Z ⟨x.1, Finset.mem_union_left T x.2⟩)] at h
      · intro Z₁ _ Z₂ _ h
        funext x
        rcases Finset.mem_union.mp x.2 with hxC' | hxT
        · have h1 := congrArg Subtype.val (congrFun (congrArg Prod.fst h) (eC.symm ⟨x.1, hxC'⟩))
          simpa using h1
        · exact congrArg Subtype.val (congrFun (congrArg Prod.snd h) ⟨x.1, hxT⟩)
      · rintro ⟨U, V⟩ hUV
        have hU := (mem_filter.mp (Finset.mem_product.mp hUV).1).2
        refine ⟨fun x => if h : x.1 ∈ C' then (U (eC.symm ⟨x.1, h⟩)).1
          else (V ⟨x.1, (Finset.mem_union.mp x.2).resolve_left h⟩).1,
          mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, ?_⟩
        · intro x; simp [x.2]
        · have hsum : ∑ x : ↥C', (U (eC.symm x)).1 = ∑ i : Fin j, (U i).1 := by
            rw [← Equiv.sum_comp eC]; refine Finset.sum_congr rfl fun i _ => by simp
          have hgoal : ∑ x ∈ C'.attach, (U (eC.symm x)).1 = ∑ i : Fin j, (U i).1 := by
            rw [← Finset.univ_eq_attach]; exact hsum
          simpa [hgoal] using hU
        · intro x
          have hnot : x.1 ∉ C' := fun h => Finset.disjoint_left.mp hdisj h x.2
          simp [hnot]
        · ext i
          · simp [(eC i).2]
          · have hnot : i.1 ∉ C' := fun h => Finset.disjoint_left.mp hdisj h i.2
            simp [hnot]
    have hK_pos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast card_hammingBall_pos (F := ZMod 2) n t
    have hS1_eq : (S1.card : ℝ) = (K.card : ℝ) ^ j * binReturnProb n t j := by
      rw [binReturnProb_eq_card]; dsimp only [S1, K]
      rw [mul_div_cancel₀ _ (pow_ne_zero j (ne_of_gt hK_pos))]
    have hbij_r : (GoodZ.card : ℝ) = (S1.card : ℝ) * (K.card : ℝ) ^ T.card := by
      rw [hbij, Nat.cast_mul, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe]; push_cast; rfl
    rw [hbij_r, hS1_eq, pow_add]; ring
  have hnum_eq : ((Finset.univ.filter (fun G : BinGen m n => C ⊆ binHits t G ∧ T ⊆ binHits t G)).card : ℝ) /
      (Fintype.card (BinGen m n) : ℝ) = a ^ (j + T.card) * binReturnProb n t j := by
    have hcard : (Finset.univ.filter (fun G : BinGen m n => C ⊆ binHits t G ∧ T ⊆ binHits t G)).card =
        Fintype.card (LinearMap.ker L) * GoodZ.card := by
      rw [hev_eq, Finset.card_biUnion]
      · simp_rw [hfib, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro Z₁ _ Z₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
        intro G h1 h2; exact hne (h1.symm.trans h2)
    rw [hcard, htot]; push_cast
    have hker_pos : (0 : ℝ) < (Fintype.card (LinearMap.ker L) : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [mul_div_mul_left _ _ (ne_of_gt hker_pos), hGood_card]
    dsimp [a, K]; rw [div_pow]; ring
  have hden_eq : ((Finset.univ.filter (fun G : BinGen m n => C ⊆ binHits t G)).card : ℝ) /
      (Fintype.card (BinGen m n) : ℝ) = a ^ j * binReturnProb n t j := by
    have h := prob_circuit_subset_binHits (n := n) (t := t) C hC
    dsimp only at h
    have hj_eq : C.card - 1 = j := by omega
    exact h.trans (congrArg₂ (· * ·) (congrArg (a ^ ·) hj_eq) (congrArg (binReturnProb n t) hj_eq))
  have htot_pos : (0 : ℝ) < (Fintype.card (BinGen m n) : ℝ) := by exact_mod_cast Fintype.card_pos
  have ha_pos : 0 < a :=
    div_pos (Nat.cast_pos.mpr (card_hammingBall_pos (F := ZMod 2) n t)) (pow_pos two_pos n)
  have hPj_pos : 0 < binReturnProb n t j := lt_of_lt_of_le ha_pos ((binary_radial_monotonicity n t).2.2 j)
  have hden_pos : (0 : ℝ) < ((Finset.univ.filter (fun G : BinGen m n => C ⊆ binHits t G)).card : ℝ) := by
    have : 0 < a ^ j * binReturnProb n t j := mul_pos (pow_pos ha_pos j) hPj_pos
    rw [← hden_eq] at this
    exact (div_pos_iff_of_pos_right htot_pos).mp this
  calc ((Finset.univ.filter (fun G : BinGen m n => C ⊆ binHits t G ∧ T ⊆ binHits t G)).card : ℝ) /
        ((Finset.univ.filter (fun G : BinGen m n => C ⊆ binHits t G)).card : ℝ)
      = (((Finset.univ.filter (fun G : BinGen m n => C ⊆ binHits t G ∧ T ⊆ binHits t G)).card : ℝ) /
          (Fintype.card (BinGen m n) : ℝ)) /
        (((Finset.univ.filter (fun G : BinGen m n => C ⊆ binHits t G)).card : ℝ) /
          (Fintype.card (BinGen m n) : ℝ)) := by
        rw [div_div_div_cancel_right₀ (ne_of_gt htot_pos)]
    _ = (a ^ (j + T.card) * binReturnProb n t j) / (a ^ j * binReturnProb n t j) := by
        rw [hnum_eq, hden_eq]
    _ = a ^ T.card := by
        rw [pow_add]
        field_simp [ne_of_gt (pow_pos ha_pos j), ne_of_gt hPj_pos]

set_option maxHeartbeats 1600000 in
/-- **Theorem 2 core (`eq:cond-pgf`), finite quotient stopped-sieve bound:**
For any binary circuit `C` of size `j + 1` with `3L ≤ j`, `2 ≤ L`, `W = span C`,
`L_out = univ \ W`, and `p ∈ [0, 1]`, `z = 1 - p`, the conditional PGF `E[z^{|S \ W|} | C ⊆ S]`
satisfies the explicit three-term upper bound. -/
theorem quotient_stopped_sieve_cond_pgf {m n t j L : ℕ}
    (C : Finset (Fin m → ZMod 2))
    (hC : IsBinCircuit C) (hCcard : C.card = j + 1)
    (hL : 2 ≤ L) (hj : 3 * L ≤ j)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let W := Submodule.span (ZMod 2) (C : Set (Fin m → ZMod 2))
    let L_out := Finset.univ.filter (fun x : Fin m → ZMod 2 => x ∉ W)
    let a : ℝ := ((hammingBall (ZMod 2) n t).card : ℝ) / (2 : ℝ) ^ n
    let lam : ℝ := ((2 : ℝ) ^ m - 1) * a
    let z : ℝ := 1 - p
    let A := Finset.univ.filter (fun G : BinGen m n => C ⊆ binHits t G)
    (∑ G ∈ A, z ^ (binHits t G ∩ L_out).card) / (A.card : ℝ) ≤
      Real.exp (-p * lam + p * (2 : ℝ) ^ j * a) +
      (L : ℝ) * ((m : ℝ) + 2) ^ L * (binReturnProb n t 2 * binReturnProb n t L / binReturnProb n t j + a) *
        Real.exp (p * lam) +
      (2 : ℝ) ^ j * (binReturnProb n t L * binReturnProb n t L / binReturnProb n t j + a) *
        Real.exp (2 * p * lam) := by
  intro W L_out a lam z A
  have ha_pos : 0 < a :=
    div_pos (Nat.cast_pos.mpr (card_hammingBall_pos (F := ZMod 2) n t)) (pow_pos two_pos n)
  have ha_le1 : a ≤ 1 := by
    dsimp [a]
    rw [div_le_one (by positivity)]
    have hle : (hammingBall (ZMod 2) n t).card ≤ Fintype.card (Fin n → ZMod 2) := Finset.card_le_univ _
    have hcard : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
      rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact_mod_cast hcard ▸ hle
  have hPj_pos : 0 < binReturnProb n t j := lt_of_lt_of_le ha_pos ((binary_radial_monotonicity n t).2.2 j)
  have hA_prob : ((A.card : ℝ) / (Fintype.card (BinGen m n) : ℝ)) = a ^ j * binReturnProb n t j := by
    have h := prob_circuit_subset_binHits (n := n) (t := t) C hC
    have hj_eq : C.card - 1 = j := by omega
    simpa only [hj_eq] using h
  have htot_pos : (0 : ℝ) < (Fintype.card (BinGen m n) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by
    have : 0 < a ^ j * binReturnProb n t j := mul_pos (pow_pos ha_pos j) hPj_pos
    rw [← hA_prob] at this
    exact (div_pos_iff_of_pos_right htot_pos).mp this
  -- `dim(W) = j`, hence `|W| = 2^j` and `|L_out| = 2^m - 2^j`, and `j ≤ m`!
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c₀, hc₀⟩ := hCne
  let C' := C.erase c₀
  have hC'card : C'.card = j := by rw [Finset.card_erase_of_mem hc₀, hCcard]; omega
  have hC'_ind : LinearIndependent (ZMod 2) (fun x : ↥C' => x.1) := hC.2.2.2 c₀ hc₀
  have hW_finrank : Module.finrank (ZMod 2) W = j := by
    have hspanC' : Submodule.span (ZMod 2) (C' : Set (Fin m → ZMod 2)) = W := by
      refine le_antisymm (Submodule.span_mono (by simp [C'])) (Submodule.span_le.mpr ?_)
      intro x hx
      by_cases hxc : x = c₀
      · have hc₀_sum : c₀ = ∑ y ∈ C', y := by
          have h0 := hC.2.2.1; rw [← Finset.add_sum_erase C (fun y => y) hc₀] at h0
          funext i; have hi := congrFun h0 i; simp only [Pi.add_apply, Pi.zero_apply] at hi
          exact (by decide : ∀ u v : ZMod 2, u + v = 0 → u = v) _ _ hi
        rw [hxc, hc₀_sum]; exact Submodule.sum_mem _ fun y hy => Submodule.subset_span (Finset.mem_coe.mpr hy)
      · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxc, hx⟩))
    have hrg : (C' : Set (Fin m → ZMod 2)) = Set.range (fun x : ↥C' => x.1) := by ext x; simp
    rw [← hspanC', hrg, finrank_span_eq_card hC'_ind, Fintype.card_coe, hC'card]
  have hj_le_m : j ≤ m := by
    have h1 := Submodule.finrank_le W
    rw [hW_finrank, Module.finrank_fin_fun] at h1; exact h1
  have hW_card : Fintype.card W = 2 ^ j := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card, hW_finrank]
  have hLout_card : L_out.card = 2 ^ m - 2 ^ j := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m → ZMod 2))) (p := fun x => x ∈ W)
    have huniv : (Finset.univ : Finset (Fin m → ZMod 2)).card = 2 ^ m := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    have hWf : (Finset.univ.filter (fun x : Fin m → ZMod 2 => x ∈ W)).card = Fintype.card W := by
      rw [← Fintype.card_coe]; exact Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ => ⟨x, (mem_filter.mp hx).2⟩
          invFun := fun ⟨x, hx⟩ => ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [huniv, hWf, hW_card] at h1
    change (Finset.univ.filter (fun x : Fin m → ZMod 2 => x ∉ W)).card = _
    omega
  -- Set up the two-model stopped sieve on `ι = ↥L_out`, `V = (Fin m → ZMod 2) ⧸ W`, `v x = mkQ W x.1`!
  let v : ↥L_out → ((Fin m → ZMod 2) ⧸ W) := fun x => Submodule.mkQ W x.1
  let S₁ : BinGen m n → Finset ↥L_out := fun G => (binHits t G ∩ L_out).subtype (fun x => x ∈ L_out)
  let w₁ : BinGen m n → ℝ := fun G => if G ∈ A then 1 / (A.card : ℝ) else 0
  let S₂ : Finset ↥L_out → Finset ↥L_out := id
  let w₂ : Finset ↥L_out → ℝ := fun D => a ^ D.card * (1 - a) ^ (Fintype.card ↥L_out - D.card)
  have hw₁ : ∀ G, 0 ≤ w₁ G := fun G => by dsimp [w₁]; split_ifs <;> positivity
  have hw₂ : ∀ D, 0 ≤ w₂ D := fun D => by
    dsimp [w₂]; exact mul_nonneg (pow_nonneg (le_of_lt ha_pos) _) (pow_nonneg (by linarith) _)
  have hS₁_card : ∀ G, (S₁ G).card = (binHits t G ∩ L_out).card := fun G => by
    dsimp [S₁]; rw [Finset.card_subtype]
    congr 1; ext x; simp
  have hmarg : ∀ T : Finset ↥L_out, IsIndep (K := ZMod 2) v T →
      (∑ G : BinGen m n, w₁ G * (if T ⊆ S₁ G then (1 : ℝ) else 0)) =
      (∑ D : Finset ↥L_out, w₂ D * (if T ⊆ S₂ D then (1 : ℝ) else 0)) := by
    intro T hT
    dsimp only [w₂, S₂, id]
    rw [(bern_prod_identities (α := ↥L_out) a p).1 T]
    let T' : Finset (Fin m → ZMod 2) := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hT'_card : T'.card = T.card := Finset.card_map _
    have hT'_out : ∀ x ∈ T', x ∉ W := by
      intro x hx; rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; exact (mem_filter.mp y.2).2
    have hT'_ind : LinearIndependent (ZMod 2) (fun x : ↥T' => Submodule.mkQ W x.1) := by
      have hlift : ∀ x : ↥T', ∃ y : ↥T, y.1.1 = x.1 := fun x => by
        rcases Finset.mem_map.mp x.2 with ⟨y, hy, hyx⟩; exact ⟨⟨y, hy⟩, hyx⟩
      choose g hg using hlift
      have heq : (fun x : ↥T' => Submodule.mkQ W x.1) = (fun y : ↥T => v y) ∘ g := by
        funext x; dsimp [v]; rw [hg x]
      rw [heq]
      exact hT.comp g (fun x₁ x₂ h => Subtype.ext (by rw [← hg x₁, ← hg x₂, h]))
    have hsub_iff : ∀ G : BinGen m n, T ⊆ S₁ G ↔ T' ⊆ binHits t G := fun G => by
      constructor
      · intro h x hx
        rcases Finset.mem_map.mp hx with ⟨y, hyT, rfl⟩
        have hy := h hyT
        exact (Finset.mem_inter.mp (Finset.mem_subtype.mp hy)).1
      · intro h y hyT
        exact Finset.mem_subtype.mpr (Finset.mem_inter.mpr ⟨h (Finset.mem_map.mpr ⟨y, hyT, rfl⟩), y.2⟩)
    have hLHS : ∑ G : BinGen m n, w₁ G * (if T ⊆ S₁ G then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun G : BinGen m n => C ⊆ binHits t G ∧ T' ⊆ binHits t G)).card : ℝ) / (A.card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun G _ => ?_
      dsimp [w₁, A]
      by_cases hC_G : C ⊆ binHits t G <;> by_cases hT_G : T' ⊆ binHits t G <;>
        simp [hsub_iff G, hC_G, hT_G, one_div]
    have h1 := prob_circuit_and_indep_eq (n := n) (t := t) C T' hC hCcard hT'_out hT'_ind
    dsimp only at h1
    exact hLHS.trans (h1.trans (congrArg (a ^ ·) hT'_card))
  have hsieve := stopped_sieve_two_models_product (K := ZMod 2) v p hp0 hp1 S₁ w₁ hw₁ S₂ w₂ hw₂ hmarg
  -- Evaluate LHS₁ = `(∑ G ∈ A, z^{|S \ W|}) / |A|` and LHS₂ = `(1 - p a)^{|L_out|}`!
  have hE1 : ∑ G : BinGen m n, w₁ G * (1 - p) ^ (S₁ G).card =
      (∑ G ∈ A, z ^ (binHits t G ∩ L_out).card) / (A.card : ℝ) := by
    rw [Finset.sum_div]
    have hsum : ∑ G ∈ A, z ^ (binHits t G ∩ L_out).card / (A.card : ℝ) =
        ∑ G : BinGen m n, if G ∈ A then z ^ (binHits t G ∩ L_out).card / (A.card : ℝ) else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext G; simp
    rw [hsum]
    refine Finset.sum_congr rfl fun G _ => ?_
    dsimp [w₁, z]
    rw [hS₁_card G]
    split_ifs <;> ring
  have hE2 : ∑ D : Finset ↥L_out, w₂ D * (1 - p) ^ (S₂ D).card ≤ Real.exp (-p * lam + p * (2 : ℝ) ^ j * a) := by
    have heq := (bern_prod_identities (α := ↥L_out) a p).2
    dsimp [w₂, S₂]
    rw [heq, Fintype.card_coe, hLout_card]
    have h1 : 1 - p * a ≤ Real.exp (-p * a) := by
      have := Real.add_one_le_exp (-p * a); linarith
    have h1_nn : 0 ≤ 1 - p * a := by nlinarith
    calc (1 - p * a) ^ (2 ^ m - 2 ^ j)
        ≤ (Real.exp (-p * a)) ^ (2 ^ m - 2 ^ j) := pow_le_pow_left₀ h1_nn h1 _
      _ = Real.exp (((2 ^ m - 2 ^ j : ℕ) : ℝ) * (-p * a)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-p * lam + p * (2 : ℝ) ^ j * a) := by
          apply Real.exp_le_exp.mpr
          have h2le : 2 ^ j ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hj_le_m
          rw [Nat.cast_sub h2le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
          dsimp [lam]; nlinarith
  -- Now bound the error sum over `T ∈ Ind = univ.powerset.filter (IsIndep v)`!
  let Ind := (Finset.univ : Finset ↥L_out).powerset.filter (IsIndep (K := ZMod 2) v)
  have herr_T : ∀ T ∈ Ind,
      ((∑ G : BinGen m n, w₁ G * (if T ⊆ S₁ G then (depCount (K := ZMod 2) v (S₁ G) T : ℝ) else 0)) +
       (∑ D : Finset ↥L_out, w₂ D * (if T ⊆ S₂ D then (depCount (K := ZMod 2) v (S₂ D) T : ℝ) else 0))) ≤
      if T.card = 0 then 0
      else a ^ T.card *
        ((L : ℝ) * ((m : ℝ) + 2) ^ L * (binReturnProb n t 2 * binReturnProb n t L / binReturnProb n t j + a) +
         (2 : ℝ) ^ (j + T.card) * (binReturnProb n t L * binReturnProb n t L / binReturnProb n t j + a)) := by
    intro T hT
    have hT_ind : IsIndep (K := ZMod 2) v T := (mem_filter.mp hT).2
    by_cases hT0 : T.card = 0
    · rw [if_pos hT0]
      have hTe : T = ∅ := Finset.card_eq_zero.mp hT0
      subst hTe
      have hdep0 : ∀ D : Finset ↥L_out, depCount (K := ZMod 2) v D ∅ = 0 := fun D => by
        unfold depCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y _
        simp only [Finset.coe_empty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot]
        intro hy0
        exact (mem_filter.mp y.2).2 ((Submodule.Quotient.mk_eq_zero W).mp hy0)
      simp [hdep0]
    · rw [if_neg hT0]
      have hb1 : 1 ≤ T.card := Nat.pos_of_ne_zero hT0
      let T' : Finset (Fin m → ZMod 2) := T.map ⟨Subtype.val, Subtype.val_injective⟩
      have hT'_card : T'.card = T.card := Finset.card_map _
      have hT'_out : ∀ x ∈ T', x ∉ W := fun x hx => by
        rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; exact (mem_filter.mp y.2).2
      have hT'_ind : LinearIndependent (ZMod 2) (fun x : ↥T' => Submodule.mkQ W x.1) := by
        have hlift : ∀ x : ↥T', ∃ y : ↥T, y.1.1 = x.1 := fun x => by
          rcases Finset.mem_map.mp x.2 with ⟨y, hy, hyx⟩; exact ⟨⟨y, hy⟩, hyx⟩
        choose g hg using hlift
        have heq : (fun x : ↥T' => Submodule.mkQ W x.1) = (fun y : ↥T => v y) ∘ g := by
          funext x; dsimp [v]; rw [hg x]
        rw [heq]
        exact hT_ind.comp g (fun x₁ x₂ h => Subtype.ext (by rw [← hg x₁, ← hg x₂, h]))
      -- Bound `T.card ≤ m - j` since `v '' T` is independent in `(Fin m → ZMod 2) ⧸ W`!
      have hTb_le : j + T.card ≤ m := by
        have h1 : T.card ≤ Module.finrank (ZMod 2) ((Fin m → ZMod 2) ⧸ W) := by
          have := hT_ind.fintype_card_le_finrank
          rwa [Fintype.card_coe] at this
        have h2 := Submodule.finrank_quotient_add_finrank W
        rw [hW_finrank, Module.finrank_fin_fun] at h2
        omega
      -- Let `Cand = (univ \ T).filter (fun y => v y ∈ span (v '' T))`!
      let Cand := (Finset.univ \ T).filter (fun y : ↥L_out => v y ∈ Submodule.span (ZMod 2) (v '' (T : Set ↥L_out)))
      -- Expand `depCount` as sum over `y ∈ Cand`!
      have hdep_sum₁ : ∑ G : BinGen m n, w₁ G * (if T ⊆ S₁ G then (depCount (K := ZMod 2) v (S₁ G) T : ℝ) else 0) =
          ∑ y ∈ Cand, ∑ G : BinGen m n, w₁ G * (if y ∈ S₁ G ∧ T ⊆ S₁ G then (1 : ℝ) else 0) := by
        have hrew : ∀ G : BinGen m n,
            (if T ⊆ S₁ G then (depCount (K := ZMod 2) v (S₁ G) T : ℝ) else 0) =
            ∑ y ∈ Cand, if y ∈ S₁ G ∧ T ⊆ S₁ G then (1 : ℝ) else 0 := fun G => by
          by_cases hTG : T ⊆ S₁ G
          · rw [if_pos hTG]
            unfold depCount
            have hsub : (S₁ G \ T).filter (fun y => v y ∈ Submodule.span (ZMod 2) (v '' (T : Set ↥L_out))) =
                Cand.filter (fun y => y ∈ S₁ G) := by
              ext y; simp only [Cand, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
                Finset.coe_image, and_assoc, and_left_comm, and_comm]
            rw [hsub, Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun y _ => by simp [hTG]
          · rw [if_neg hTG]; symm; exact Finset.sum_eq_zero fun y _ => by simp [hTG]
        simp_rw [hrew, Finset.mul_sum]
        rw [Finset.sum_comm]
      have hdep_sum₂ : ∑ D : Finset ↥L_out, w₂ D * (if T ⊆ S₂ D then (depCount (K := ZMod 2) v (S₂ D) T : ℝ) else 0) =
          ∑ y ∈ Cand, a ^ (T.card + 1) := by
        have hrew : ∀ D : Finset ↥L_out,
            (if T ⊆ S₂ D then (depCount (K := ZMod 2) v (S₂ D) T : ℝ) else 0) =
            ∑ y ∈ Cand, if insert y T ⊆ S₂ D then (1 : ℝ) else 0 := fun D => by
          by_cases hTD : T ⊆ S₂ D
          · rw [if_pos hTD]
            unfold depCount
            have hsub : (S₂ D \ T).filter (fun y => v y ∈ Submodule.span (ZMod 2) (v '' (T : Set ↥L_out))) =
                Cand.filter (fun y => y ∈ S₂ D) := by
              ext y; simp only [Cand, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
                Finset.coe_image, and_assoc, and_left_comm, and_comm]
            rw [hsub, Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun y _ => by simp [Finset.insert_subset_iff, hTD]
          · rw [if_neg hTD]; symm; exact Finset.sum_eq_zero fun y _ => by
              simp [Finset.insert_subset_iff, hTD]
        simp_rw [hrew, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hyT : y ∉ T := (Finset.mem_sdiff.mp (mem_filter.mp hy).1).2
        dsimp only [w₂, S₂, id]
        rw [(bern_prod_identities (α := ↥L_out) a p).1 (insert y T), Finset.card_insert_of_notMem hyT]
      -- Partition `Cand` into `Short` (admitting `(H, I)` with `H ⊆ C`, `I ⊆ T'`, `H.card + I.card < L`) and `Long = Cand \ Short`!
      let Short := Cand.filter (fun y : ↥L_out =>
        ∃ H ⊆ C, ∃ I ⊆ T', H.card + I.card < L ∧ y.1 = (∑ c ∈ H, c) + (∑ u ∈ I, u))
      let Long := Cand \ Short
      -- Bound `Short.card ≤ L * (m + 2)^L` (each `y ∈ Short` is determined by `U = H ∪ I ⊆ C ∪ T'` of size `< L`)!
      have hShort_card : (Short.card : ℝ) ≤ (L : ℝ) * ((m : ℝ) + 2) ^ L := by
        let Uset := (C ∪ T').powerset.filter (fun U => U.card < L)
        have hsurj : Short.card ≤ Uset.card := by
          have hinj : ∀ y ∈ Short, ∃ U ∈ Uset, y.1 = ∑ x ∈ U, x := by
            intro y hy
            rcases (mem_filter.mp hy).2 with ⟨H, hHC, I, hIT, hlt, hy_eq⟩
            have hdisjHI : Disjoint H I := Finset.disjoint_left.mpr fun x hxH hxI =>
              hT'_out x (hIT hxI) (Submodule.subset_span (Finset.mem_coe.mpr (hHC hxH)))
            refine ⟨H ∪ I, mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset_union hHC hIT), ?_⟩, ?_⟩
            · rwa [Finset.card_union_of_disjoint hdisjHI]
            · rw [Finset.sum_union hdisjHI, hy_eq]
          -- Map `y ∈ Short` to a chosen `U ∈ Uset` with `y.1 = ∑ U`; this map is injective!
          choose f hfU hfeq using hinj
          have hle := Finset.card_le_card_of_injOn (fun y => if h : y ∈ Short then f y h else ∅)
            (fun y hy => by simp only [Finset.mem_coe] at hy ⊢; rw [dif_pos hy]; exact hfU y hy)
            (fun y₁ hy₁ y₂ hy₂ h => by
              simp only [Finset.mem_coe] at hy₁ hy₂
              dsimp only at h
              rw [dif_pos hy₁, dif_pos hy₂] at h
              apply Subtype.ext; rw [hfeq y₁ hy₁, hfeq y₂ hy₂, h])
          exact hle
        have hUcard : (Uset.card : ℝ) ≤ (L : ℝ) * ((m : ℝ) + 2) ^ L := by
          have hCT_card : (C ∪ T').card ≤ m + 1 := by
            have h1 : (C ∪ T').card ≤ C.card + T'.card := Finset.card_union_le C T'
            omega
          have hpart : Uset.card = ∑ r ∈ range L, ((C ∪ T').powersetCard r).card := by
            have h1 : Uset = (range L).biUnion (fun r => (C ∪ T').powersetCard r) := by
              ext U; simp only [Uset, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
                Finset.mem_range, Finset.mem_powersetCard]
              exact ⟨fun ⟨hsub, hlt⟩ => ⟨U.card, hlt, hsub, rfl⟩, fun ⟨r, hr, hsub, hrc⟩ => ⟨hsub, hrc ▸ hr⟩⟩
            rw [h1, Finset.card_biUnion]
            intro r₁ _ r₂ _ hne
            simp only [Function.onFun, Finset.disjoint_left, mem_powersetCard]
            intro U h1 h2; exact hne (h1.2.symm.trans h2.2)
          have hnat : Uset.card ≤ L * (m + 2) ^ L := by
            rw [hpart]
            calc ∑ r ∈ range L, ((C ∪ T').powersetCard r).card
                = ∑ r ∈ range L, (C ∪ T').card.choose r := by
                  refine Finset.sum_congr rfl fun r _ => Finset.card_powersetCard r _
              _ ≤ ∑ _r ∈ range L, (m + 2) ^ L := by
                  refine Finset.sum_le_sum fun r hr => ?_
                  have hrL : r ≤ L := le_of_lt (mem_range.mp hr)
                  calc (C ∪ T').card.choose r ≤ (C ∪ T').card ^ r := Nat.choose_le_pow _ _
                    _ ≤ (m + 2) ^ r := Nat.pow_le_pow_left (by omega) r
                    _ ≤ (m + 2) ^ L := Nat.pow_le_pow_right (by omega) hrL
              _ = L * (m + 2) ^ L := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
          exact_mod_cast hnat
        exact le_trans (Nat.cast_le.mpr hsurj) hUcard
      -- Bound `Long.card ≤ 2^(j + T.card)` since every `y ∈ Cand` lies in `W + span T'` of dimension `j + T.card`!
      have hLong_card : (Long.card : ℝ) ≤ (2 : ℝ) ^ (j + T.card) := by
        let WT := W ⊔ Submodule.span (ZMod 2) (T' : Set (Fin m → ZMod 2))
        have hWT_card : Fintype.card WT ≤ 2 ^ (j + T.card) := by
          rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := WT), ZMod.card]
          apply Nat.pow_le_pow_right (by omega)
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span (ZMod 2) (T' : Set (Fin m → ZMod 2)))
          have h2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (T' : Set (Fin m → ZMod 2))) ≤ T'.card :=
            (finrank_span_le_card (T' : Set (Fin m → ZMod 2))).trans (by simp)
          dsimp only [WT]
          omega
        have hLong_sub : Long.card ≤ Fintype.card WT := by
          have hinj : ∀ y ∈ Long, y.1 ∈ WT := fun y hy => by
            have hyC : y ∈ Cand := (Finset.mem_sdiff.mp hy).1
            have hvy : Submodule.mkQ W y.1 ∈ Submodule.span (ZMod 2) (v '' (T : Set ↥L_out)) := (mem_filter.mp hyC).2
            have hmap : v '' (T : Set ↥L_out) = Submodule.mkQ W '' (T' : Set (Fin m → ZMod 2)) := by
              ext z; simp [v, T']
            rw [hmap, ← Submodule.map_span] at hvy
            rcases Submodule.mem_map.mp hvy with ⟨u, hu, huy⟩
            have hsubW : y.1 - u ∈ W := (Submodule.Quotient.mk_eq_zero W).mp (by
              change Submodule.mkQ W (y.1 - u) = 0; rw [map_sub, huy, sub_self])
            have heq : y.1 = (y.1 - u) + u := by abel
            rw [heq]; exact Submodule.add_mem_sup hsubW hu
          have hle := Finset.card_le_card_of_injOn
            (fun y : ↥L_out => if h : y ∈ Long then (⟨y.1, hinj y h⟩ : WT) else (0 : WT))
            (fun _ _ => Finset.mem_coe.mpr (mem_univ _))
            (fun y₁ hy₁ y₂ hy₂ h => by
              simp only [Finset.mem_coe] at hy₁ hy₂
              dsimp only at h
              rw [dif_pos hy₁, dif_pos hy₂] at h
              exact Subtype.ext (congrArg (Subtype.val : WT → _) h))
          simpa using hle
        exact_mod_cast hLong_sub.trans hWT_card
      -- For every `y ∈ Cand`, represent `y.1 = ∑ H + ∑ I` with `|H| ≤ (j+1)/2`, `|I| ≥ 1`, `|H| + |I| ≥ 2`,
      -- and apply `prob_hit_given_circuit_and_indep`!
      have hy_bound : ∀ y ∈ Cand,
          (∑ G : BinGen m n, w₁ G * (if y ∈ S₁ G ∧ T ⊆ S₁ G then (1 : ℝ) else 0)) ≤
          a ^ T.card * (if y ∈ Short then binReturnProb n t 2 else binReturnProb n t L) *
            binReturnProb n t L / binReturnProb n t j := by
        intro y hy
        have hyT : y ∉ T := (Finset.mem_sdiff.mp (mem_filter.mp hy).1).2
        have hyT' : y.1 ∉ T' := fun h => by
          rcases Finset.mem_map.mp h with ⟨z, hzT, hzy⟩
          exact hyT (Subtype.ext hzy ▸ hzT)
        have hvy : Submodule.mkQ W y.1 ∈ Submodule.span (ZMod 2) (v '' (T : Set ↥L_out)) := (mem_filter.mp hy).2
        have hmap : v '' (T : Set ↥L_out) = Submodule.mkQ W '' (T' : Set (Fin m → ZMod 2)) := by
          ext z; simp [v, T']
        rw [hmap, ← Submodule.map_span] at hvy
        rcases Submodule.mem_map.mp hvy with ⟨u, hu, huy⟩
        -- Write `u = ∑ x ∈ I, x` for some `I ⊆ T'` (in `ZMod 2`)!
        have hu_sum : ∃ I ⊆ T', u = ∑ x ∈ I, x := by
          rw [Submodule.mem_span_finset] at hu
          rcases hu with ⟨f, hf_supp, hf_eq⟩
          refine ⟨T'.filter (fun x => f x = 1), Finset.filter_subset _ _, ?_⟩
          rw [← hf_eq, Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
          rcases hz2 (f x) with h0 | h1
          · simp [h0]
          · simp [h1]
        rcases hu_sum with ⟨I, hIT', hu_eq⟩
        -- Write `y.1 - u ∈ W = span C` as `∑ c ∈ H₀, c` for some `H₀ ⊆ C`!
        have hw_mem : y.1 - u ∈ W := (Submodule.Quotient.mk_eq_zero W).mp (by
          change Submodule.mkQ W (y.1 - u) = 0; rw [map_sub, huy, sub_self])
        have hw_sum : ∃ H₀ ⊆ C, y.1 - u = ∑ c ∈ H₀, c := by
          rw [Submodule.mem_span_finset] at hw_mem
          rcases hw_mem with ⟨f, _, hf_eq⟩
          refine ⟨C.filter (fun c => f c = 1), Finset.filter_subset _ _, ?_⟩
          rw [← hf_eq, Finset.sum_filter]
          refine Finset.sum_congr rfl fun c _ => ?_
          have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
          rcases hz2 (f c) with h0 | h1
          · simp [h0]
          · simp [h1]
        rcases hw_sum with ⟨H₀, hH₀C, hw_eq⟩
        -- Pass to `H = H₀` or `H = C \ H₀` so that `H.card ≤ (j + 1) / 2`!
        have hH_ex : ∃ H ⊆ C, H.card ≤ (j + 1) / 2 ∧ y.1 = (∑ c ∈ H, c) + (∑ x ∈ I, x) := by
          by_cases hle : H₀.card ≤ (j + 1) / 2
          · refine ⟨H₀, hH₀C, hle, ?_⟩
            rw [← hw_eq, ← hu_eq]; abel
          · refine ⟨C \ H₀, Finset.sdiff_subset, ?_, ?_⟩
            · have h1 := Finset.card_sdiff_add_card_eq_card hH₀C
              omega
            · have hsum_eq : ∑ c ∈ C \ H₀, c = ∑ c ∈ H₀, c := by
                have h0 := hC.2.2.1
                rw [← Finset.sum_sdiff hH₀C] at h0
                funext i; have hi := congrFun h0 i; simp only [Pi.add_apply, Pi.zero_apply] at hi
                exact (by decide : ∀ u v : ZMod 2, u + v = 0 → u = v) _ _ hi
              rw [hsum_eq, ← hw_eq, ← hu_eq]; abel
        rcases hH_ex with ⟨H, hHC, hHle, hy_eq⟩
        have hI_ne : I.Nonempty := by
          by_contra hIe
          rw [Finset.not_nonempty_iff_eq_empty] at hIe
          rw [hIe, Finset.sum_empty, add_zero] at hy_eq
          exact (mem_filter.mp y.2).2 (hy_eq ▸ Submodule.sum_mem _ fun c hc => Submodule.subset_span (Finset.mem_coe.mpr (hHC hc)))
        have hHI_ge2 : 2 ≤ H.card + I.card := by
          by_contra hlt
          have hI1 : I.card = 1 := by have := Finset.card_pos.mpr hI_ne; omega
          have hH0 : H.card = 0 := by omega
          rcases Finset.card_eq_one.mp hI1 with ⟨x₀, rfl⟩
          rw [Finset.card_eq_zero.mp hH0, Finset.sum_empty, zero_add, Finset.sum_singleton] at hy_eq
          exact hyT' (hy_eq ▸ hIT' (Finset.mem_singleton_self x₀))
        -- Apply `prob_hit_given_circuit_and_indep`!
        have hHlt : H.card < C.card := by have := hC.1; omega
        have hprob0 := prob_hit_given_circuit_and_indep (n := n) (t := t) C hC T' hT'_ind H hHC hHlt I hIT' y.1
          (by rw [hy_eq, add_comm])
        dsimp only at hprob0
        have hj_eq' : C.card - 1 = j := by omega
        have hprob : ((Finset.univ.filter (fun G : BinGen m n =>
              y.1 ∈ binHits t G ∧ C ⊆ binHits t G ∧ T' ⊆ binHits t G)).card : ℝ) /
              (Fintype.card (BinGen m n) : ℝ) ≤
            a ^ (j + T'.card) * binReturnProb n t (H.card + I.card) * binReturnProb n t (j - H.card) := by
          refine hprob0.trans_eq ?_
          exact congrArg₂ (· * ·)
            (congrArg (· * binReturnProb n t (H.card + I.card)) (congrArg (a ^ ·) (by omega)))
            (congrArg (binReturnProb n t) (by omega))
        -- Relate the sum to `Pr[y.1 ∈ S ∧ C ⊆ S ∧ T' ⊆ S] / Pr[C ⊆ S]`!
        have hLHS_eq : ∑ G : BinGen m n, w₁ G * (if y ∈ S₁ G ∧ T ⊆ S₁ G then (1 : ℝ) else 0) =
            (((Finset.univ.filter (fun G : BinGen m n => y.1 ∈ binHits t G ∧ C ⊆ binHits t G ∧ T' ⊆ binHits t G)).card : ℝ) /
              (Fintype.card (BinGen m n) : ℝ)) /
            (((A.card : ℝ)) / (Fintype.card (BinGen m n) : ℝ)) := by
          rw [div_div_div_cancel_right₀ (ne_of_gt htot_pos), Finset.card_filter, Nat.cast_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun G _ => ?_
          have hiff : (y ∈ S₁ G ∧ T ⊆ S₁ G) ↔ (y.1 ∈ binHits t G ∧ T' ⊆ binHits t G) := by
            constructor
            · rintro ⟨hyG, hTG⟩
              refine ⟨(Finset.mem_inter.mp (Finset.mem_subtype.mp hyG)).1, fun x hx => ?_⟩
              rcases Finset.mem_map.mp hx with ⟨z, hzT, rfl⟩
              exact (Finset.mem_inter.mp (Finset.mem_subtype.mp (hTG hzT))).1
            · rintro ⟨hyG, hTG⟩
              refine ⟨Finset.mem_subtype.mpr (Finset.mem_inter.mpr ⟨hyG, y.2⟩), fun z hzT =>
                Finset.mem_subtype.mpr (Finset.mem_inter.mpr ⟨hTG (Finset.mem_map.mpr ⟨z, hzT, rfl⟩), z.2⟩)⟩
          dsimp [w₁, A]
          by_cases h1 : y.1 ∈ binHits t G <;> by_cases h2 : C ⊆ binHits t G <;> by_cases h3 : T' ⊆ binHits t G <;>
            simp [hiff, h1, h2, h3, one_div]
        -- Monotonicity of `binReturnProb`: `P_{j - H.card} ≤ P_L` (since `j - H.card ≥ L`) and
        -- `P_{H.card + I.card} ≤ P_2` (always) or `≤ P_L` (if `y ∉ Short`, so `H.card + I.card ≥ L`)!
        have hP_dec : ∀ a₁ a₂ : ℕ, a₁ ≤ a₂ → binReturnProb n t a₂ ≤ binReturnProb n t a₁ := fun a₁ a₂ hle => by
          have hstep := (binary_radial_monotonicity n t).2.1
          have hd : ∀ d, binReturnProb n t (a₁ + d) ≤ binReturnProb n t a₁ := fun d => by
            induction d with
            | zero => simp
            | succ d ih => exact (hstep (a₁ + d)).trans ih
          have h := hd (a₂ - a₁); rwa [Nat.add_sub_cancel' hle] at h
        have hP_jh : binReturnProb n t (j - H.card) ≤ binReturnProb n t L := hP_dec L (j - H.card) (by omega)
        have hP_hi : binReturnProb n t (H.card + I.card) ≤ if y ∈ Short then binReturnProb n t 2 else binReturnProb n t L := by
          split_ifs with hyS
          · exact hP_dec 2 (H.card + I.card) hHI_ge2
          · have hgeL : L ≤ H.card + I.card := by
              by_contra hlt; push_neg at hlt
              exact hyS (mem_filter.mpr ⟨hy, H, hHC, I, hIT', hlt, hy_eq⟩)
            exact hP_dec L (H.card + I.card) hgeL
        have hP_nn : ∀ r, 0 ≤ binReturnProb n t r := fun r => le_trans (le_of_lt ha_pos) ((binary_radial_monotonicity n t).2.2 r)
        rw [hLHS_eq, hA_prob]
        calc (((Finset.univ.filter (fun G : BinGen m n => y.1 ∈ binHits t G ∧ C ⊆ binHits t G ∧ T' ⊆ binHits t G)).card : ℝ) /
              (Fintype.card (BinGen m n) : ℝ)) / (a ^ j * binReturnProb n t j)
            ≤ (a ^ (j + T'.card) * binReturnProb n t (H.card + I.card) * binReturnProb n t (j - H.card)) /
                (a ^ j * binReturnProb n t j) :=
              div_le_div_of_nonneg_right hprob (by positivity)
          _ = a ^ T.card * binReturnProb n t (H.card + I.card) * binReturnProb n t (j - H.card) / binReturnProb n t j := by
              rw [hT'_card, pow_add]; field_simp [ne_of_gt (pow_pos ha_pos j), ne_of_gt hPj_pos]
          _ ≤ a ^ T.card * (if y ∈ Short then binReturnProb n t 2 else binReturnProb n t L) *
                binReturnProb n t L / binReturnProb n t j := by
              refine div_le_div_of_nonneg_right ?_ (le_of_lt hPj_pos)
              have h1 := mul_le_mul hP_hi hP_jh (hP_nn _) (by split_ifs <;> exact hP_nn _)
              have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (le_of_lt ha_pos) T.card)
              linarith
      -- Sum `hy_bound` + `a^{|T| + 1}` over `y ∈ Cand = Short ∪ Long`!
      rw [hdep_sum₁, hdep_sum₂, ← Finset.sum_add_distrib]
      have hsplitC : Cand = Short ∪ Long := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
      have hdisjC : Disjoint Short Long := Finset.disjoint_sdiff
      rw [hsplitC, Finset.sum_union hdisjC]
      have hsumS : ∑ y ∈ Short, ((∑ G : BinGen m n, w₁ G * (if y ∈ S₁ G ∧ T ⊆ S₁ G then (1 : ℝ) else 0)) + a ^ (T.card + 1)) ≤
          a ^ T.card * ((L : ℝ) * ((m : ℝ) + 2) ^ L * (binReturnProb n t 2 * binReturnProb n t L / binReturnProb n t j + a)) := by
        calc ∑ y ∈ Short, _
            ≤ ∑ _y ∈ Short, (a ^ T.card * (binReturnProb n t 2 * binReturnProb n t L / binReturnProb n t j + a)) := by
              refine Finset.sum_le_sum fun y hy => ?_
              have hb := hy_bound y (Finset.filter_subset _ _ hy)
              rw [if_pos hy] at hb
              rw [pow_succ]
              have halg : a ^ T.card * binReturnProb n t 2 * binReturnProb n t L / binReturnProb n t j + a ^ T.card * a =
                  a ^ T.card * (binReturnProb n t 2 * binReturnProb n t L / binReturnProb n t j + a) := by ring
              linarith
          _ = (Short.card : ℝ) * (a ^ T.card * (binReturnProb n t 2 * binReturnProb n t L / binReturnProb n t j + a)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((L : ℝ) * ((m : ℝ) + 2) ^ L) * (a ^ T.card * (binReturnProb n t 2 * binReturnProb n t L / binReturnProb n t j + a)) := by
              refine mul_le_mul_of_nonneg_right hShort_card ?_
              have hP2_nn : 0 ≤ binReturnProb n t 2 := le_trans (le_of_lt ha_pos) ((binary_radial_monotonicity n t).2.2 2)
              have hPL_nn : 0 ≤ binReturnProb n t L := le_trans (le_of_lt ha_pos) ((binary_radial_monotonicity n t).2.2 L)
              exact mul_nonneg (pow_nonneg (le_of_lt ha_pos) _)
                (add_nonneg (div_nonneg (mul_nonneg hP2_nn hPL_nn) (le_of_lt hPj_pos)) (le_of_lt ha_pos))
          _ = _ := by ring
      have hsumL : ∑ y ∈ Long, ((∑ G : BinGen m n, w₁ G * (if y ∈ S₁ G ∧ T ⊆ S₁ G then (1 : ℝ) else 0)) + a ^ (T.card + 1)) ≤
          a ^ T.card * ((2 : ℝ) ^ (j + T.card) * (binReturnProb n t L * binReturnProb n t L / binReturnProb n t j + a)) := by
        calc ∑ y ∈ Long, _
            ≤ ∑ _y ∈ Long, (a ^ T.card * (binReturnProb n t L * binReturnProb n t L / binReturnProb n t j + a)) := by
              refine Finset.sum_le_sum fun y hy => ?_
              have hb := hy_bound y (Finset.mem_sdiff.mp hy).1
              rw [if_neg (Finset.mem_sdiff.mp hy).2] at hb
              rw [pow_succ]
              have halg : a ^ T.card * binReturnProb n t L * binReturnProb n t L / binReturnProb n t j + a ^ T.card * a =
                  a ^ T.card * (binReturnProb n t L * binReturnProb n t L / binReturnProb n t j + a) := by ring
              linarith
          _ = (Long.card : ℝ) * (a ^ T.card * (binReturnProb n t L * binReturnProb n t L / binReturnProb n t j + a)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((2 : ℝ) ^ (j + T.card)) * (a ^ T.card * (binReturnProb n t L * binReturnProb n t L / binReturnProb n t j + a)) := by
              refine mul_le_mul_of_nonneg_right hLong_card ?_
              have hPL_nn : 0 ≤ binReturnProb n t L := le_trans (le_of_lt ha_pos) ((binary_radial_monotonicity n t).2.2 L)
              exact mul_nonneg (pow_nonneg (le_of_lt ha_pos) _)
                (add_nonneg (div_nonneg (mul_nonneg hPL_nn hPL_nn) (le_of_lt hPj_pos)) (le_of_lt ha_pos))
          _ = _ := by ring
      linarith
  -- Sum `p^{|T|+1} * herr_T` over `T ∈ Ind`, grouped by `b = T.card ∈ {1, ..., m}`!
  have hsum_err : ∑ T ∈ Ind, p ^ (T.card + 1) *
        ((∑ G : BinGen m n, w₁ G * (if T ⊆ S₁ G then (depCount (K := ZMod 2) v (S₁ G) T : ℝ) else 0)) +
         (∑ D : Finset ↥L_out, w₂ D * (if T ⊆ S₂ D then (depCount (K := ZMod 2) v (S₂ D) T : ℝ) else 0))) ≤
      (L : ℝ) * ((m : ℝ) + 2) ^ L * (binReturnProb n t 2 * binReturnProb n t L / binReturnProb n t j + a) *
        Real.exp (p * lam) +
      (2 : ℝ) ^ j * (binReturnProb n t L * binReturnProb n t L / binReturnProb n t j + a) *
        Real.exp (2 * p * lam) := by
    let cShort := (L : ℝ) * ((m : ℝ) + 2) ^ L * (binReturnProb n t 2 * binReturnProb n t L / binReturnProb n t j + a)
    let cLong := (2 : ℝ) ^ j * (binReturnProb n t L * binReturnProb n t L / binReturnProb n t j + a)
    have hcS_nn : 0 ≤ cShort := by
      have hP2_nn : 0 ≤ binReturnProb n t 2 := le_trans (le_of_lt ha_pos) ((binary_radial_monotonicity n t).2.2 2)
      have hPL_nn : 0 ≤ binReturnProb n t L := le_trans (le_of_lt ha_pos) ((binary_radial_monotonicity n t).2.2 L)
      dsimp [cShort]; positivity
    have hcL_nn : 0 ≤ cLong := by
      have hPL_nn : 0 ≤ binReturnProb n t L := le_trans (le_of_lt ha_pos) ((binary_radial_monotonicity n t).2.2 L)
      dsimp [cLong]; positivity
    have h1 : ∑ T ∈ Ind, p ^ (T.card + 1) *
          ((∑ G : BinGen m n, w₁ G * (if T ⊆ S₁ G then (depCount (K := ZMod 2) v (S₁ G) T : ℝ) else 0)) +
           (∑ D : Finset ↥L_out, w₂ D * (if T ⊆ S₂ D then (depCount (K := ZMod 2) v (S₂ D) T : ℝ) else 0))) ≤
        ∑ T ∈ Ind, (cShort * (p ^ (T.card + 1) * a ^ T.card) + cLong * (p ^ (T.card + 1) * (2 * a) ^ T.card)) := by
      refine Finset.sum_le_sum fun T hT => ?_
      have hb := mul_le_mul_of_nonneg_left (herr_T T hT) (pow_nonneg hp0 (T.card + 1))
      by_cases h0 : T.card = 0
      · rw [if_pos h0, mul_zero] at hb
        exact hb.trans (by positivity)
      · rw [if_neg h0] at hb
        refine hb.trans_eq ?_
        dsimp [cShort, cLong]; rw [pow_add (2 : ℝ) j T.card, mul_pow]; ring
    -- Group `Ind` by `b = T.card ∈ range (m + 1)` and use `|Ind_b| ≤ (2^m - 1).choose b ≤ (2^m - 1)^b / b!`!
    have hInd_sub : ∀ T ∈ Ind, T.card < m + 1 := fun T hT => by
      have hT_ind : IsIndep (K := ZMod 2) v T := (mem_filter.mp hT).2
      have h1 := hT_ind.fintype_card_le_finrank
      have h2 := Submodule.finrank_quotient_add_finrank W
      rw [Fintype.card_coe] at h1
      rw [Module.finrank_fin_fun] at h2
      omega
    have hInd_card_b : ∀ b : ℕ, ((Ind.filter (fun T => T.card = b)).card : ℝ) * a ^ b ≤
        lam ^ b / (b.factorial : ℝ) := fun b => by
      have hle1 : (Ind.filter (fun T => T.card = b)).card ≤ L_out.card.choose b := by
        calc (Ind.filter (fun T => T.card = b)).card
            ≤ ((Finset.univ : Finset ↥L_out).powersetCard b).card := by
              refine Finset.card_le_card fun T hT => ?_
              exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_filter.mp hT).2⟩
          _ = L_out.card.choose b := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]
      have hle2 : L_out.card.choose b ≤ (2 ^ m - 1).choose b := Nat.choose_le_choose b (by
        have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
        omega)
      have hle3 : ((2 ^ m - 1).choose b : ℝ) * (b.factorial : ℝ) ≤ ((2 : ℝ) ^ m - 1) ^ b := by
        have hnat : (2 ^ m - 1).choose b * b.factorial ≤ (2 ^ m - 1) ^ b := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow _ _
        have h1m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
        have hcast : (((2 ^ m - 1 : ℕ) : ℝ)) = (2 : ℝ) ^ m - 1 := by
          rw [Nat.cast_sub h1m, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        rw [← hcast]; exact_mod_cast hnat
      have hfac_pos : (0 : ℝ) < (b.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos b
      rw [le_div_iff₀ hfac_pos]
      have hchoose_le : ((Ind.filter (fun T => T.card = b)).card : ℝ) * (b.factorial : ℝ) ≤ ((2 : ℝ) ^ m - 1) ^ b :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hle1.trans hle2) (le_of_lt hfac_pos)).trans hle3
      calc ((Ind.filter (fun T => T.card = b)).card : ℝ) * a ^ b * (b.factorial : ℝ)
          = ((Ind.filter (fun T => T.card = b)).card : ℝ) * (b.factorial : ℝ) * a ^ b := by ring
        _ ≤ ((2 : ℝ) ^ m - 1) ^ b * a ^ b := mul_le_mul_of_nonneg_right hchoose_le (pow_nonneg (le_of_lt ha_pos) b)
        _ = lam ^ b := by dsimp [lam]; rw [mul_pow]
    have hsum_exp : ∀ (c : ℝ), 0 ≤ c →
        ∑ T ∈ Ind, p ^ (T.card + 1) * (c * a) ^ T.card ≤ Real.exp (p * c * lam) := fun c hc => by
      have hpart : ∑ T ∈ Ind, p ^ (T.card + 1) * (c * a) ^ T.card =
          ∑ b ∈ range (m + 1), ((Ind.filter (fun T => T.card = b)).card : ℝ) * (p ^ (b + 1) * (c * a) ^ b) := by
        have hbi : Ind = (range (m + 1)).biUnion (fun b => Ind.filter (fun T => T.card = b)) := by
          ext T; simp only [mem_biUnion, mem_range, mem_filter]
          exact ⟨fun h => ⟨T.card, hInd_sub T h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
        conv_lhs => rw [hbi]
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_congr rfl (fun T hT => by rw [(mem_filter.mp hT).2]), Finset.sum_const, nsmul_eq_mul]
        · intro b₁ _ b₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left, mem_filter]
          intro T h1 h2; exact hne (h1.2.symm.trans h2.2)
      rw [hpart]
      calc ∑ b ∈ range (m + 1), ((Ind.filter (fun T => T.card = b)).card : ℝ) * (p ^ (b + 1) * (c * a) ^ b)
          ≤ ∑ b ∈ range (m + 1), (p * c * lam) ^ b / (b.factorial : ℝ) := by
            refine Finset.sum_le_sum fun b _ => ?_
            have hpb : p ^ (b + 1) ≤ p ^ b := by
              rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hp0 b) hp1
            have hstep1 : ((Ind.filter (fun T => T.card = b)).card : ℝ) * (p ^ (b + 1) * (c * a) ^ b) ≤
                (((Ind.filter (fun T => T.card = b)).card : ℝ) * a ^ b) * (p ^ b * c ^ b) := by
              rw [mul_pow]
              have hnn : 0 ≤ ((Ind.filter (fun T => T.card = b)).card : ℝ) * (c ^ b * a ^ b) := by positivity
              have := mul_le_mul_of_nonneg_right hpb hnn
              linarith
            have hstep2 := mul_le_mul_of_nonneg_right (hInd_card_b b) (show 0 ≤ p ^ b * c ^ b by positivity)
            refine hstep1.trans (hstep2.trans_eq ?_)
            rw [div_mul_eq_mul_div, ← mul_pow, ← mul_pow, show lam * (p * c) = p * c * lam by ring]
        _ ≤ Real.exp (p * c * lam) := by
            have hlam_nn : 0 ≤ lam := by
              dsimp [lam]; have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num); nlinarith
            exact Real.sum_le_exp_of_nonneg (by positivity) (m + 1)
    have hsum1 := hsum_exp 1 (by norm_num)
    have hsum2 := hsum_exp 2 (by norm_num)
    simp only [one_mul, mul_one] at hsum1
    calc ∑ T ∈ Ind, p ^ (T.card + 1) * _
        ≤ ∑ T ∈ Ind, (cShort * (p ^ (T.card + 1) * a ^ T.card) + cLong * (p ^ (T.card + 1) * (2 * a) ^ T.card)) := h1
      _ = cShort * (∑ T ∈ Ind, p ^ (T.card + 1) * a ^ T.card) +
          cLong * (∑ T ∈ Ind, p ^ (T.card + 1) * (2 * a) ^ T.card) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ cShort * Real.exp (p * lam) + cLong * Real.exp (2 * p * lam) := by
          have h2eq : p * 2 * lam = 2 * p * lam := by ring
          rw [h2eq] at hsum2
          exact add_le_add (mul_le_mul_of_nonneg_left hsum1 hcS_nn) (mul_le_mul_of_nonneg_left hsum2 hcL_nn)
  -- Combine `hsieve`, `hE1`, `hE2`, `hsum_err`!
  rw [hE1] at hsieve
  have hle := (le_abs_self _).trans hsieve
  linarith [hE2, hsum_err]

end ChebyshevAndQuotientSieve

section PlantedCircuitMain

/-- Elementary Stirling bound: for `x > 0` and `0 < k ≤ u < x`,
`x^k / k! ≤ exp(u * (1 + log(x / u)))`. -/
private lemma pow_div_factorial_le_exp_bound {x u : ℝ} {k : ℕ}
    (hk : 0 < k) (hku : (k : ℝ) ≤ u) (hux : u < x) :
    x ^ k / (k.factorial : ℝ) ≤ Real.exp (u * (1 + Real.log (x / u))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hu_pos : 0 < u := lt_of_lt_of_le hk_pos hku
  have hx_pos : 0 < x := lt_trans hu_pos hux
  -- Step 1: `k^k / k! ≤ exp k`, so `x^k / k! ≤ (e * x / k)^k = exp(k * (1 + log(x / k)))`
  have hfac : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have h1 := Real.sum_le_exp_of_nonneg (le_of_lt hk_pos) (k + 1)
    have h2 := Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    exact h2.trans h1
  have hstep1 : x ^ k / (k.factorial : ℝ) ≤ Real.exp ((k : ℝ) * (1 + Real.log (x / (k : ℝ)))) := by
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hxk : x ^ k / (k.factorial : ℝ) = ((k : ℝ) ^ k / (k.factorial : ℝ)) * (x / (k : ℝ)) ^ k := by
      rw [div_pow]; field_simp [ne_of_gt hk_pos, ne_of_gt hfac_pos]
    rw [hxk]
    have hexp_eq : Real.exp ((k : ℝ) * (1 + Real.log (x / (k : ℝ)))) =
        Real.exp (k : ℝ) * (x / (k : ℝ)) ^ k := by
      rw [mul_add, mul_one, Real.exp_add, Real.exp_nat_mul, Real.exp_log (div_pos hx_pos hk_pos)]
    rw [hexp_eq]
    exact mul_le_mul_of_nonneg_right hfac (pow_nonneg (le_of_lt (div_pos hx_pos hk_pos)) k)
  -- Step 2: `t ↦ t * (1 + log(x / t))` is increasing on `(0, x]` since its derivative is `log(x / t) ≥ 0`!
  have hmono : (k : ℝ) * (1 + Real.log (x / (k : ℝ))) ≤ u * (1 + Real.log (x / u)) := by
    rcases eq_or_lt_of_le hku with rfl | hlt
    · exact le_rfl
    · let f : ℝ → ℝ := fun t => t * (1 + Real.log (x / t))
      have hderiv : ∀ t ∈ Set.Icc (k : ℝ) u, HasDerivAt f (Real.log (x / t)) t := by
        intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le hk_pos ht.1
        have heq : f =ᶠ[nhds t] (fun s => s * (1 + Real.log x - Real.log s)) := by
          filter_upwards [IsOpen.mem_nhds (isOpen_Ioi (a := (0 : ℝ))) ht0] with s hs
          dsimp [f]; rw [Real.log_div (ne_of_gt hx_pos) (ne_of_gt hs)]; ring
        have hd1 : HasDerivAt (fun s => 1 + Real.log x - Real.log s) (-t⁻¹) t := by
          have := (hasDerivAt_const t (1 + Real.log x)).sub (Real.hasDerivAt_log (ne_of_gt ht0))
          rw [zero_sub] at this; exact this
        have hd2 := (hasDerivAt_id t).mul hd1
        have hd3 := hd2.congr_of_eventuallyEq heq
        convert hd3 using 1
        simp only [id_eq, one_mul]
        rw [Real.log_div (ne_of_gt hx_pos) (ne_of_gt ht0)]
        field_simp [ne_of_gt ht0]; ring
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => Real.log (x / t)) hlt
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
      have hc0 : 0 < c := lt_trans hk_pos hc.1
      have hcx : c < x := lt_trans hc.2 hux
      have hlog_nn : 0 ≤ Real.log (x / c) := Real.log_nonneg ((one_le_div hc0).mpr (le_of_lt hcx))
      rw [hslope, div_nonneg_iff] at hlog_nn
      rcases hlog_nn with ⟨h1, _⟩ | ⟨_, h2⟩ <;> dsimp [f] at * <;> linarith
  exact hstep1.trans (Real.exp_le_exp.mpr hmono)

/-- For `0 ≤ j ≤ j₁` with `(j₁ : ℝ) < x`, `x^j / j! ≤ x^{j₁} / j₁!`. -/
private lemma pow_div_factorial_mono_le {x : ℝ} {j j₁ : ℕ}
    (hx : 0 ≤ x) (hj : j ≤ j₁) (hj1 : (j₁ : ℝ) ≤ x) :
    x ^ j / (j.factorial : ℝ) ≤ x ^ j₁ / (j₁.factorial : ℝ) := by
  have hstep : ∀ d : ℕ, j + d ≤ j₁ → x ^ j / (j.factorial : ℝ) ≤ x ^ (j + d) / ((j + d).factorial : ℝ) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      refine hprev.trans ?_
      rw [← Nat.add_assoc, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hfac_pos : (0 : ℝ) < ((j + d).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (j + d)
      have hsucc_pos : (0 : ℝ) < ((j + d + 1 : ℕ) : ℝ) := by positivity
      have hle_x : ((j + d + 1 : ℕ) : ℝ) ≤ x := le_trans (by exact_mod_cast hd) hj1
      rw [div_le_div_iff₀ hfac_pos (mul_pos hsucc_pos hfac_pos)]
      have hnn : 0 ≤ x ^ (j + d) * ((j + d).factorial : ℝ) := by positivity
      nlinarith
  have h := hstep (j₁ - j) (by omega)
  rwa [Nat.add_sub_cancel' hj] at h

set_option maxHeartbeats 4000000 in
/-- **Theorem 2 (`thm:planted-circuit`), Part 1:**
If `t_n / n → δ ∈ [0.1, 1/2)` and eventually `λ_n = (2^{m_n} - 1) a_n ≤ 1.08 B_n`,
then `S(G)` is linearly independent with probability `1 - o(1)`. -/
theorem planted_circuit_indep_whp (t m : ℕ → ℕ) (δ : ℝ)
    (hδ0 : 1 / 10 ≤ δ) (hδ1 : δ < 1 / 2)
    (ht : Tendsto (fun n : ℕ => (t n : ℝ) / (n : ℝ)) atTop (nhds δ))
    (hlam : ∀ᶠ n : ℕ in atTop,
      let a : ℝ := ((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n
      let B : ℝ := -Real.log a
      ((2 : ℝ) ^ (m n) - 1) * a ≤ (27 / 25 : ℝ) * B) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun G : BinGen (m n) n =>
        LinearIndependent (ZMod 2) (fun x : ↥(binHits (t n) G) => x.1))).card : ℝ) /
      (Fintype.card (BinGen (m n) n) : ℝ)) atTop (nhds 1) := by
  -- Constants from the certified inequalities:
  let p : ℝ := 39 / 500
  let z : ℝ := 461 / 500
  let s : ℝ := 1001 / 1000
  let β : ℝ := 27 / 25
  have hcert := planted_circuit_exponent_certificates
  dsimp only at hcert
  rcases hcert with ⟨hE1, hE2, hE3⟩
  have hp0 : 0 ≤ p := by dsimp [p]; norm_num
  have hp1 : p ≤ 1 := by dsimp [p]; norm_num
  have hz_pos : 0 < z := by dsimp [z]; norm_num
  have hz_lt1 : z < 1 := by dsimp [z]; norm_num
  have hz_eq : z = 1 - p := by dsimp [p, z]; norm_num
  have hs_gt1 : 1 < s := by dsimp [s]; norm_num
  have hs_lt_2z : s < 2 * z := by dsimp [s, z]; norm_num
  -- Positivity of `log 2 - binEntNat δ` (since `δ ∈ [1/10, 1/2)`):
  have hgap_pos : 0 < Real.log 2 - binEntNat δ := by
    have h1 : binKLNat δ (1 / 2) = Real.log 2 - binEntNat δ := by
      have hlog2 : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
      have hδne : δ ≠ 0 := ne_of_gt (by linarith)
      have h1δne : 1 - δ ≠ 0 := ne_of_gt (by linarith)
      unfold binKLNat binEntNat
      rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
        Real.log_div hδne (by norm_num),
        Real.log_div h1δne (by norm_num), hlog2]
      ring
    rw [← h1]
    have hkl : 2 * (δ - 1 / 2) ^ 2 ≤ binKLNat δ (1 / 2) :=
      binKLNat_ge_two_sq (by linarith) (by linarith) (by norm_num) (by norm_num)
    have hsq : 0 < 2 * (δ - 1 / 2) ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero (by linarith))
    linarith
  set cB : ℝ := (Real.log 2 - binEntNat δ) / 2
  have hcB_pos : 0 < cB := by dsimp [cB]; linarith
  -- Eventually `cB * n ≤ B_n ≤ n * log 2` and `0 < t n`, `2 * t n < n`:
  have hB_bounds : ∀ᶠ n : ℕ in atTop,
      let a : ℝ := ((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n
      let B : ℝ := -Real.log a
      0 < t n ∧ 2 * t n < n ∧ cB * (n : ℝ) ≤ B ∧ B ≤ (n : ℝ) * Real.log 2 := by
    have hH_cont : ContinuousAt binEntNat δ := by
      unfold binEntNat
      exact (continuousAt_id.neg.mul (Real.continuousAt_log (by linarith))).sub
        ((continuousAt_const.sub continuousAt_id).mul
          ((continuousAt_const.sub continuousAt_id).log (show (1 : ℝ) - δ ≠ 0 by linarith)))
    have hH_ev := (hH_cont.tendsto.comp ht).eventually (gt_mem_nhds (show binEntNat δ < Real.log 2 - cB by dsimp [cB]; linarith))
    have ht_ev := ht.eventually (Ioo_mem_nhds (by linarith : (0 : ℝ) < δ) hδ1)
    filter_upwards [hH_ev, ht_ev, eventually_ge_atTop 2] with n hH htn hn2
    intro a B
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have ht0 : 0 < t n := by
      by_contra h0; push_neg at h0
      have : t n = 0 := by omega
      rw [this] at htn; simp at htn
    have ht2 : 2 * t n < n := by
      have h2 := htn.2; rw [div_lt_iff₀ hn_pos] at h2
      exact_mod_cast (show (2 : ℝ) * (t n : ℝ) < (n : ℝ) by linarith)
    have hK_pos : (0 : ℝ) < (hammingBall (ZMod 2) n (t n)).card := by
      exact_mod_cast card_hammingBall_pos (F := ZMod 2) n (t n)
    have hK_ub := card_binHammingBall_le_exp_ent n (t n) ht0 (by omega)
    have hB_lb : cB * (n : ℝ) ≤ B := by
      have hlogK : Real.log ((hammingBall (ZMod 2) n (t n)).card : ℝ) ≤ (n : ℝ) * binEntNat ((t n : ℝ) / (n : ℝ)) := by
        have := Real.log_le_log hK_pos hK_ub; rwa [Real.log_exp] at this
      have ha_log : Real.log a = Real.log ((hammingBall (ZMod 2) n (t n)).card : ℝ) - (n : ℝ) * Real.log 2 := by
        dsimp [a]; rw [Real.log_div (ne_of_gt hK_pos) (by positivity), Real.log_pow]
      dsimp [B]; rw [ha_log]
      have hH' : binEntNat ((t n : ℝ) / (n : ℝ)) < Real.log 2 - cB := hH
      nlinarith
    have hB_ub : B ≤ (n : ℝ) * Real.log 2 := by
      have hK_ge1 : (1 : ℝ) ≤ (hammingBall (ZMod 2) n (t n)).card := by
        exact_mod_cast card_hammingBall_pos (F := ZMod 2) n (t n)
      have ha_log : Real.log a = Real.log ((hammingBall (ZMod 2) n (t n)).card : ℝ) - (n : ℝ) * Real.log 2 := by
        dsimp [a]; rw [Real.log_div (ne_of_gt hK_pos) (by positivity), Real.log_pow]
      dsimp [B]; rw [ha_log]
      linarith [Real.log_nonneg hK_ge1]
    exact ⟨ht0, ht2, hB_lb, hB_ub⟩
  -- Retrieve `P_2` bound (with `ε_P2 = cB / 10000`) and long-return mixing bound `L = ⌈C₁ ln n⌉`:
  have hP2_ev := binary_P2_bound t δ hδ0 hδ1 ht (cB / 10000) (by positivity)
  obtain ⟨C₁, C₂, hC₁, hC₂, hPL_ev⟩ := binary_long_return_bound t δ (by linarith) hδ1 ht
  -- Show `1 - Pr[indep] = Pr[not indep] → 0`, i.e., `∀ ε > 0, ∀ᶠ n, Pr[not indep] ≤ ε`!
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- For any `n`, `1 - Pr[indep] = Pr[not indep]`
  have hcomp : ∀ n : ℕ,
      |((Finset.univ.filter (fun G : BinGen (m n) n =>
          LinearIndependent (ZMod 2) (fun x : ↥(binHits (t n) G) => x.1))).card : ℝ) /
        (Fintype.card (BinGen (m n) n) : ℝ) - 1| =
      ((Finset.univ.filter (fun G : BinGen (m n) n =>
          ¬ LinearIndependent (ZMod 2) (fun x : ↥(binHits (t n) G) => x.1))).card : ℝ) /
      (Fintype.card (BinGen (m n) n) : ℝ) := fun n => by
    have htot_pos : (0 : ℝ) < (Fintype.card (BinGen (m n) n) : ℝ) := by exact_mod_cast Fintype.card_pos
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BinGen (m n) n)))
      (p := fun G => LinearIndependent (ZMod 2) (fun x : ↥(binHits (t n) G) => x.1))
    rw [Finset.card_univ] at hadd
    have hadd_r : ((Finset.univ.filter (fun G : BinGen (m n) n =>
          LinearIndependent (ZMod 2) (fun x : ↥(binHits (t n) G) => x.1))).card : ℝ) +
        ((Finset.univ.filter (fun G : BinGen (m n) n =>
          ¬ LinearIndependent (ZMod 2) (fun x : ↥(binHits (t n) G) => x.1))).card : ℝ) =
        (Fintype.card (BinGen (m n) n) : ℝ) := by exact_mod_cast hadd
    have hdiff : ((Finset.univ.filter (fun G : BinGen (m n) n =>
          LinearIndependent (ZMod 2) (fun x : ↥(binHits (t n) G) => x.1))).card : ℝ) /
        (Fintype.card (BinGen (m n) n) : ℝ) - 1 =
        -(((Finset.univ.filter (fun G : BinGen (m n) n =>
          ¬ LinearIndependent (ZMod 2) (fun x : ↥(binHits (t n) G) => x.1))).card : ℝ) /
        (Fintype.card (BinGen (m n) n) : ℝ)) := by
      field_simp [ne_of_gt htot_pos]; linarith
    rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
  -- Show that all subexponential error factors are eventually dominated by `exp((cB / 10000) * n)` and small!
  -- Specifically, we need an `N` such that for all `n ≥ N`:
  -- (a) Chebyshev error `2 / ((s - 1)^2 * cB * n) < ε / 5`
  -- (b) Short-circuit error `3 * L * (1 + β * n)^ (3 * L) * exp(-0.16 * cB * n) < ε / 5`
  -- (c) Case 1 tail `exp(-cB * n / 2 + C₂ * (ln n)^2) < ε / 5`
  -- (d) Case 2 Term 1 `2 * exp(-(6/10000) * cB * n + C₂ * (ln n)^2) < ε / 5`
  -- (e) Case 2 Term 2 `2 * L * (3 * n + 2)^L * exp(-(19/10000) * cB * n + 2 * C₂ * (ln n)^2) < ε / 5`
  -- (f) Case 2 Term 3 `2 * (s * β * n + 1) * exp(-(2/1000) * cB * n + 3 * C₂ * (ln n)^2) < ε / 5`
  -- (g) `2^(s * β * B_n) * a_n ≤ 1` and `m n ≤ 3 * n` (from `λ_n ≤ β * B_n`)
  -- All of (b)-(f) follow from a single lemma: for any `c > 0`, `D > 0`, `(ln n)^2 / n → 0`,
  -- `(ln n) * ln(3n + 2) / n → 0`, so eventually `D * (ln n)^2 + (3 * L + 2) * ln(3n + 3) < c * n`!
  have hlog_sublin : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (nhds 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 (by norm_num)
      simpa using h
    exact h1.comp tendsto_natCast_atTop_atTop
  have hlog_dom : ∀ (c A : ℝ), 0 < c → ∀ᶠ n : ℕ in atTop,
      A * (Real.log (n : ℝ)) ^ 2 ≤ c * (n : ℝ) := fun c A hc => by
    have h1 := (hlog_sublin.const_mul |A|).eventually (gt_mem_nhds (show |A| * 0 < c by simpa using hc))
    filter_upwards [h1, eventually_ge_atTop 2] with n hn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h2 : |A| * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) < c := hn
    have h3 : A * (Real.log (n : ℝ)) ^ 2 ≤ |A| * (Real.log (n : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self A) (sq_nonneg _)
    rw [mul_div_assoc', div_lt_iff₀ hn_pos] at h2
    linarith
  have hexp_vanish : ∀ (c : ℝ), 0 < c → ∀ᶠ n : ℕ in atTop, Real.exp (-c * (n : ℝ)) < ε / 5 := fun c hc => by
    have h1 : Tendsto (fun n : ℕ => Real.exp (-c * (n : ℝ))) atTop (nhds 0) := by
      have h := Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_natCast_atTop_atTop)
      exact h
    exact h1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 5))
  have hinv_vanish : ∀ᶠ n : ℕ in atTop, 2 / ((s - 1) ^ 2 * cB * (n : ℝ)) < ε / 5 := by
    have h1 : Tendsto (fun n : ℕ => (2 / ((s - 1) ^ 2 * cB)) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [h1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 5))] with n hn
    simpa [div_div] using hn
  have hev_all : ∀ᶠ n : ℕ in atTop,
      let a : ℝ := ((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n
      let B : ℝ := -Real.log a
      let lam : ℝ := ((2 : ℝ) ^ (m n) - 1) * a
      let L : ℕ := Nat.ceil (C₁ * Real.log (n : ℝ))
      0 < t n ∧ 2 * t n < n ∧ cB * (n : ℝ) ≤ B ∧ B ≤ (n : ℝ) * Real.log 2 ∧
      lam ≤ β * B ∧
      binReturnProb n (t n) 2 ≤ Real.exp (-0.17 * B + (cB / 10000) * (n : ℝ)) ∧
      (∀ b : ℕ, C₁ * Real.log (n : ℝ) ≤ (b : ℝ) → binReturnProb n (t n) b ≤ Real.exp (-B + C₂ * (Real.log (n : ℝ)) ^ 2)) ∧
      2 / ((s - 1) ^ 2 * cB * (n : ℝ)) < ε / 5 ∧
      Real.exp (-(1 / 10000) * cB * (n : ℝ)) < ε / 5 ∧
      (3 * C₂ + 20 * C₁ + 50) * (Real.log (n : ℝ)) ^ 2 ≤ (1 / 10000) * cB * (n : ℝ) ∧
      2 ≤ L ∧ 1 ≤ Real.log (n : ℝ) ∧ 10 ≤ n ∧ (4 : ℝ) ≤ cB * (n : ℝ) := by
    have hL2 : ∀ᶠ n : ℕ in atTop, 2 ≤ Nat.ceil (C₁ * Real.log (n : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ => C₁ * Real.log (n : ℝ)) atTop atTop :=
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hC₁
      filter_upwards [h1.eventually (Filter.eventually_ge_atTop (2 : ℝ))] with n hn
      exact_mod_cast (show (2 : ℝ) ≤ (Nat.ceil (C₁ * Real.log (n : ℝ)) : ℝ) by linarith [Nat.le_ceil (C₁ * Real.log (n : ℝ))])
    have hlog1 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 3] with n hn
      rw [Real.le_log_iff_exp_le (by positivity)]
      have he3 : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
      exact le_of_lt (lt_of_lt_of_le he3 (by exact_mod_cast hn))
    have hcBn4 : ∀ᶠ n : ℕ in atTop, (4 : ℝ) ≤ cB * (n : ℝ) := by
      have h1 : Tendsto (fun n : ℕ => cB * (n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop hcB_pos
      exact h1.eventually (Filter.eventually_ge_atTop (4 : ℝ))
    filter_upwards [hB_bounds, hlam, hP2_ev, hPL_ev, hinv_vanish,
      hexp_vanish ((1 / 10000) * cB) (by positivity),
      hlog_dom ((1 / 10000) * cB) (3 * C₂ + 20 * C₁ + 50) (by positivity),
      hL2, hlog1, eventually_ge_atTop 10, hcBn4] with n hB hlam_n hP2_n hPL_n hinv hexp hdom hL2n hlog1n hn10 hcB4
    exact ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2, hlam_n, hP2_n, hPL_n, hinv, by simpa [neg_mul] using hexp, hdom, hL2n, hlog1n, hn10, hcB4⟩
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨N, hN⟩ := hev_all
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, hcomp n]
  obtain ⟨ht0, ht2, hB_lb, hB_ub, hlam_le, hP2_le, hPL_le, hinv_lt, hexp_lt, hdom_le, hL2, hlog1, hn10, hcB4⟩ := hN n hn
  set a : ℝ := ((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n
  set B : ℝ := -Real.log a
  set lam : ℝ := ((2 : ℝ) ^ (m n) - 1) * a
  set L : ℕ := Nat.ceil (C₁ * Real.log (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ha_pos : 0 < a := by
    dsimp [a]; have : 0 < (hammingBall (ZMod 2) n (t n)).card := card_hammingBall_pos n (t n); positivity
  have ha_eq : a = Real.exp (-B) := by dsimp [B]; rw [neg_neg, Real.exp_log ha_pos]
  have hB_pos : 0 < B := by linarith
  have hlam_nn : 0 ≤ lam := by
    dsimp [lam]; have : (1 : ℝ) ≤ (2 : ℝ) ^ (m n) := one_le_pow₀ (by norm_num); nlinarith
  have htot_pos : (0 : ℝ) < (Fintype.card (BinGen (m n) n) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hP_dec : ∀ a₁ a₂ : ℕ, a₁ ≤ a₂ → binReturnProb n (t n) a₂ ≤ binReturnProb n (t n) a₁ := fun a₁ a₂ hle => by
    have hstep := (binary_radial_monotonicity n (t n)).2.1
    have hd : ∀ d, binReturnProb n (t n) (a₁ + d) ≤ binReturnProb n (t n) a₁ := fun d => by
      induction d with
      | zero => simp
      | succ d ih => exact (hstep (a₁ + d)).trans ih
    have h := hd (a₂ - a₁); rwa [Nat.add_sub_cancel' hle] at h
  have hPL_all : ∀ b : ℕ, L ≤ b → binReturnProb n (t n) b ≤ Real.exp (-B + C₂ * (Real.log (n : ℝ)) ^ 2) := fun b hb =>
    hPL_le b (le_trans (Nat.le_ceil _) (by exact_mod_cast hb))
  -- Useful crude bounds on `L` and `m n`:
  have hL_le : (L : ℝ) ≤ (C₁ + 1) * Real.log (n : ℝ) := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ C₁ * Real.log (n : ℝ) by positivity)
    nlinarith
  have hm_le : (m n : ℝ) ≤ 3 * (n : ℝ) := by
    -- `2^(m n) - 1 ≤ β * B * exp(B) ≤ 2 * n * 2^n ≤ 2^(3n) - 1`
    have h1 : (2 : ℝ) ^ (m n) - 1 ≤ β * B * Real.exp B := by
      have := mul_le_mul_of_nonneg_right hlam_le (le_of_lt (Real.exp_pos B))
      have hcancel : a * Real.exp B = 1 := by rw [ha_eq, ← Real.exp_add]; simp
      dsimp [lam] at this
      calc (2 : ℝ) ^ (m n) - 1 = ((2 : ℝ) ^ (m n) - 1) * a * Real.exp B := by rw [mul_assoc, hcancel, mul_one]
        _ ≤ β * B * Real.exp B := this
    have h2 : Real.exp B ≤ (2 : ℝ) ^ n := by
      rw [show (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
      exact Real.exp_le_exp.mpr hB_ub
    have h3 : β * B ≤ (2 : ℝ) ^ n := by
      have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
      have h2n : 2 * (n : ℝ) ≤ (2 : ℝ) ^ n := by
        have hnat : 2 * n ≤ 2 ^ n := by
          clear * - hn10
          induction n with
          | zero => omega
          | succ k ih =>
            by_cases hk : k ≥ 10
            · have := ih hk; rw [pow_succ]; omega
            · interval_cases k <;> omega
        exact_mod_cast hnat
      dsimp [β]; nlinarith
    have h4 : (2 : ℝ) ^ (m n) ≤ (2 : ℝ) ^ (3 * n) := by
      have h2n1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hprod : β * B * Real.exp B ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n :=
        mul_le_mul h3 h2 (le_of_lt (Real.exp_pos B)) (by positivity)
      have hsq : (2 : ℝ) ^ n * (2 : ℝ) ^ n + 1 ≤ (2 : ℝ) ^ (3 * n) := by
        rw [show 3 * n = n + n + n by ring, pow_add, pow_add]
        have h2n2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
          have : 2 ≤ 2 ^ n := le_trans (by omega : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
          exact_mod_cast this
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
      linarith
    have hnat : m n ≤ 3 * n := by
      by_contra hgt; push_neg at hgt
      have hlt : (2 : ℝ) ^ (3 * n) < (2 : ℝ) ^ (m n) := pow_lt_pow_right₀ (by norm_num) hgt
      linarith
    exact_mod_cast hnat
  -- Helper: expected number of circuits of size `j + 1` (for `2 ≤ j ≤ m n`) is `≤ lam^j / (j+1)! * P_j`!
  have hcirc_ev : ∀ (S_j : Finset ℕ), (∀ j ∈ S_j, 2 ≤ j ∧ j ≤ m n) →
      ((Finset.univ.filter (fun G : BinGen (m n) n =>
        ∃ j ∈ S_j, ∃ C : Finset (Fin (m n) → ZMod 2), IsBinCircuit C ∧ C.card = j + 1 ∧ C ⊆ binHits (t n) G)).card : ℝ) /
      (Fintype.card (BinGen (m n) n) : ℝ) ≤
      ∑ j ∈ S_j, lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j := by
    intro S_j hSj
    let Circ (j : ℕ) := Finset.univ.filter (fun C : Finset (Fin (m n) → ZMod 2) => IsBinCircuit C ∧ C.card = j + 1)
    have hsub : Finset.univ.filter (fun G : BinGen (m n) n =>
          ∃ j ∈ S_j, ∃ C : Finset (Fin (m n) → ZMod 2), IsBinCircuit C ∧ C.card = j + 1 ∧ C ⊆ binHits (t n) G) ⊆
        S_j.biUnion (fun j => (Circ j).biUnion (fun C => Finset.univ.filter (fun G => C ⊆ binHits (t n) G))) := by
      intro G hG
      rcases (mem_filter.mp hG).2 with ⟨j, hj, C, hC, hCc, hCG⟩
      exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_biUnion.mpr ⟨C, mem_filter.mpr ⟨mem_univ _, hC, hCc⟩,
        mem_filter.mpr ⟨mem_univ _, hCG⟩⟩⟩
    have hcard : ((Finset.univ.filter (fun G : BinGen (m n) n =>
          ∃ j ∈ S_j, ∃ C : Finset (Fin (m n) → ZMod 2), IsBinCircuit C ∧ C.card = j + 1 ∧ C ⊆ binHits (t n) G)).card : ℝ) ≤
        ∑ j ∈ S_j, ∑ C ∈ Circ j, ((Finset.univ.filter (fun G : BinGen (m n) n => C ⊆ binHits (t n) G)).card : ℝ) := by
      have h1 := Finset.card_le_card hsub
      have h2 := h1.trans Finset.card_biUnion_le
      have h3 := h2.trans (Finset.sum_le_sum fun j _ => Finset.card_biUnion_le)
      exact_mod_cast h3
    calc _ ≤ (∑ j ∈ S_j, ∑ C ∈ Circ j, ((Finset.univ.filter (fun G : BinGen (m n) n => C ⊆ binHits (t n) G)).card : ℝ)) /
              (Fintype.card (BinGen (m n) n) : ℝ) := div_le_div_of_nonneg_right hcard (le_of_lt htot_pos)
      _ = ∑ j ∈ S_j, ∑ C ∈ Circ j, (((Finset.univ.filter (fun G : BinGen (m n) n => C ⊆ binHits (t n) G)).card : ℝ) /
            (Fintype.card (BinGen (m n) n) : ℝ)) := by simp_rw [Finset.sum_div]
      _ = ∑ j ∈ S_j, ((Circ j).card : ℝ) * (a ^ j * binReturnProb n (t n) j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hpr : ∀ C ∈ Circ j,
              ((Finset.univ.filter (fun G : BinGen (m n) n => C ⊆ binHits (t n) G)).card : ℝ) /
                (Fintype.card (BinGen (m n) n) : ℝ) = a ^ j * binReturnProb n (t n) j := by
            intro C hC
            have h := prob_circuit_subset_binHits (n := n) (t := t n) C (mem_filter.mp hC).2.1
            have hj_eq : C.card - 1 = j := by have := (mem_filter.mp hC).2.2; omega
            simpa only [hj_eq] using h
          rw [Finset.sum_congr rfl hpr, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S_j, lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hfac := card_binCircuits_mul_factorial_le (m n) j (hSj j hj).1
          have hfac_pos : (0 : ℝ) < ((j + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (j + 1)
          have hCirc_le : ((Circ j).card : ℝ) * a ^ j ≤ lam ^ j / ((j + 1).factorial : ℝ) := by
            rw [le_div_iff₀ hfac_pos]
            have h1 : ((Circ j).card : ℝ) * ((j + 1).factorial : ℝ) ≤ ((2 : ℝ) ^ (m n) - 1) ^ j := by
              have h1m : 1 ≤ 2 ^ (m n) := Nat.one_le_pow (m n) 2 (by omega)
              have hcast : (((2 ^ (m n) - 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (m n) - 1 := by
                rw [Nat.cast_sub h1m, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
              rw [← hcast]; exact_mod_cast hfac
            calc ((Circ j).card : ℝ) * a ^ j * ((j + 1).factorial : ℝ)
                = ((Circ j).card : ℝ) * ((j + 1).factorial : ℝ) * a ^ j := by ring
              _ ≤ ((2 : ℝ) ^ (m n) - 1) ^ j * a ^ j := mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt ha_pos) j)
              _ = lam ^ j := by dsimp [lam]; rw [mul_pow]
          have hPj_nn : 0 ≤ binReturnProb n (t n) j := le_trans (le_of_lt ha_pos) ((binary_radial_monotonicity n (t n)).2.2 j)
          calc ((Circ j).card : ℝ) * (a ^ j * binReturnProb n (t n) j)
              = (((Circ j).card : ℝ) * a ^ j) * binReturnProb n (t n) j := by ring
            _ ≤ lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j :=
                mul_le_mul_of_nonneg_right hCirc_le hPj_nn
  -- Short-circuit bound: for any `K_max ≤ 3 * L`, `∑_{j ∈ [2, K_max)} lam^j / (j+1)! * P_j < ε / 5`!
  have hshort_lt : ∀ K_max : ℕ, K_max ≤ 3 * L →
      ∑ j ∈ (range K_max).filter (fun j => 2 ≤ j ∧ j ≤ m n),
        lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j < ε / 5 := by
    intro K_max hKmax
    have hlog_3n : Real.log (3 * (n : ℝ) + 3) ≤ 3 * Real.log (n : ℝ) := by
      have h1 : 3 * (n : ℝ) + 3 ≤ (n : ℝ) ^ 3 := by
        have : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
        nlinarith [sq_nonneg ((n : ℝ) - 10)]
      calc Real.log (3 * (n : ℝ) + 3) ≤ Real.log ((n : ℝ) ^ 3) := Real.log_le_log (by positivity) h1
        _ = 3 * Real.log (n : ℝ) := by rw [Real.log_pow]; push_cast; rfl
    have hlam_le_n : lam ≤ (n : ℝ) := by
      have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
      dsimp [β] at hlam_le; nlinarith
    have hterm : ∀ j ∈ (range K_max).filter (fun j => 2 ≤ j ∧ j ≤ m n),
        lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j ≤
        ((n : ℝ) + 1) ^ (3 * L) * Real.exp (-0.17 * B + (cB / 10000) * (n : ℝ)) := by
      intro j hj
      have hj2 : 2 ≤ j := (mem_filter.mp hj).2.1
      have hjL : j ≤ 3 * L := le_of_lt (lt_of_lt_of_le (mem_range.mp (mem_filter.mp hj).1) hKmax)
      have h1 : lam ^ j / ((j + 1).factorial : ℝ) ≤ ((n : ℝ) + 1) ^ (3 * L) := by
        have hfac1 : (1 : ℝ) ≤ ((j + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (j + 1)
        calc lam ^ j / ((j + 1).factorial : ℝ) ≤ lam ^ j := div_le_self (pow_nonneg hlam_nn j) hfac1
          _ ≤ ((n : ℝ) + 1) ^ j := pow_le_pow_left₀ hlam_nn (by linarith) j
          _ ≤ ((n : ℝ) + 1) ^ (3 * L) := pow_le_pow_right₀ (by linarith) hjL
      have h2 : binReturnProb n (t n) j ≤ Real.exp (-0.17 * B + (cB / 10000) * (n : ℝ)) :=
        (hP_dec 2 j hj2).trans hP2_le
      have hPj_nn : 0 ≤ binReturnProb n (t n) j := le_trans (le_of_lt ha_pos) ((binary_radial_monotonicity n (t n)).2.2 j)
      exact mul_le_mul h1 h2 hPj_nn (by positivity)
    have hcard_le : (((range K_max).filter (fun j => 2 ≤ j ∧ j ≤ m n)).card : ℝ) ≤ (3 * (L : ℝ)) := by
      have : ((range K_max).filter (fun j => 2 ≤ j ∧ j ≤ m n)).card ≤ 3 * L :=
        (Finset.card_filter_le _ _).trans (by rw [Finset.card_range]; exact hKmax)
      exact_mod_cast this
    calc ∑ j ∈ (range K_max).filter (fun j => 2 ≤ j ∧ j ≤ m n),
          lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j
        ≤ ∑ _j ∈ (range K_max).filter (fun j => 2 ≤ j ∧ j ≤ m n),
            (((n : ℝ) + 1) ^ (3 * L) * Real.exp (-0.17 * B + (cB / 10000) * (n : ℝ))) := Finset.sum_le_sum hterm
      _ = (((range K_max).filter (fun j => 2 ≤ j ∧ j ≤ m n)).card : ℝ) *
            (((n : ℝ) + 1) ^ (3 * L) * Real.exp (-0.17 * B + (cB / 10000) * (n : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * (L : ℝ)) * (((n : ℝ) + 1) ^ (3 * L) * Real.exp (-0.17 * B + (cB / 10000) * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ ≤ Real.exp (-(1 / 10000) * cB * (n : ℝ)) := by
            have hpos : 0 < (3 * (L : ℝ)) * (((n : ℝ) + 1) ^ (3 * L) * Real.exp (-0.17 * B + (cB / 10000) * (n : ℝ))) := by
              have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
              positivity
            rw [← Real.exp_log hpos]
            apply Real.exp_le_exp.mpr
            have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
            rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)),
              Real.log_pow, Real.log_exp]
            have hlog3L : Real.log (3 * (L : ℝ)) ≤ 3 * (L : ℝ) := le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
            have hlogn1 : Real.log ((n : ℝ) + 1) ≤ 3 * Real.log (n : ℝ) :=
              le_trans (Real.log_le_log (by positivity) (by linarith)) hlog_3n
            have h1 : 3 * (L : ℝ) + ((3 * L : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) ≤
                (3 * C₂ + 20 * C₁ + 50) * (Real.log (n : ℝ)) ^ 2 := by
              push_cast
              have hL_bound : 3 * (L : ℝ) ≤ (3 * C₁ + 3) * Real.log (n : ℝ) := by nlinarith
              have hsq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
              nlinarith [hlog1, hlogn1, hL_bound, hsq, hC₁, hC₂]
            nlinarith [h1, hdom_le, hB_lb]
      _ < ε / 5 := hexp_lt
  -- Helper: any circuit `C ⊆ binHits (t n) G` has `2 ≤ C.card - 1 ≤ m n`!
  have hcirc_size : ∀ C : Finset (Fin (m n) → ZMod 2), IsBinCircuit C → 2 ≤ C.card - 1 ∧ C.card - 1 ≤ m n := fun C hC => by
    have h3 : 3 ≤ C.card := hC.1
    obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    have hind := hC.2.2.2 c₀ hc₀
    have hle := hind.fintype_card_le_finrank
    rw [Fintype.card_coe, Finset.card_erase_of_mem hc₀, Module.finrank_fin_fun] at hle
    exact ⟨by omega, hle⟩
  -- Split into Case 1 (`lam ≤ B / 2`) and Case 2 (`B / 2 < lam ≤ β * B`)!
  by_cases hcase : lam ≤ B / 2
  · -- Case 1: direct union bound over all circuits `2 ≤ j ≤ m n`!
    let S_all₀ := (range (m n + 1)).filter (fun j => 2 ≤ j ∧ j ≤ m n)
    have hsub_all : Finset.univ.filter (fun G : BinGen (m n) n =>
          ¬ LinearIndependent (ZMod 2) (fun x : ↥(binHits (t n) G) => x.1)) ⊆
        Finset.univ.filter (fun G : BinGen (m n) n =>
          ∃ j ∈ S_all₀,
            ∃ C : Finset (Fin (m n) → ZMod 2), IsBinCircuit C ∧ C.card = j + 1 ∧ C ⊆ binHits (t n) G) := by
      intro G hG
      have h0not : (0 : Fin (m n) → ZMod 2) ∉ binHits (t n) G := by simp [binHits]
      obtain ⟨C, hCS, hC⟩ := exists_circuit_of_not_linearIndependent (binHits (t n) G) h0not (mem_filter.mp hG).2
      have hsz := hcirc_size C hC
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨C.card - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsz.1, hsz.2⟩,
        C, hC, by have := hC.1; omega, hCS⟩
    have hle1 : ((Finset.univ.filter (fun G : BinGen (m n) n =>
          ¬ LinearIndependent (ZMod 2) (fun x : ↥(binHits (t n) G) => x.1))).card : ℝ) /
        (Fintype.card (BinGen (m n) n) : ℝ) ≤
        ∑ j ∈ S_all₀,
          lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j := by
      calc _ ≤ ((Finset.univ.filter (fun G : BinGen (m n) n =>
            ∃ j ∈ S_all₀,
              ∃ C : Finset (Fin (m n) → ZMod 2), IsBinCircuit C ∧ C.card = j + 1 ∧ C ⊆ binHits (t n) G)).card : ℝ) /
            (Fintype.card (BinGen (m n) n) : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_all) (le_of_lt htot_pos)
        _ ≤ _ := hcirc_ev S_all₀ (fun j hj => (Finset.mem_filter.mp hj).2)
    -- Split the sum at `L`: `< L` (via `hshort_lt L`) and `≥ L` (via `hPL_all` + `∑ lam^j / j! ≤ exp lam`)!
    let S_all := (range (m n + 1)).filter (fun j => 2 ≤ j ∧ j ≤ m n)
    have hsplit : ∑ j ∈ S_all, lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j =
        (∑ j ∈ S_all.filter (fun j => j < L), lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j) +
        (∑ j ∈ S_all.filter (fun j => ¬ j < L), lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j) :=
      (Finset.sum_filter_add_sum_filter_not S_all (fun j => j < L) _).symm
    have hpart1 : ∑ j ∈ S_all.filter (fun j => j < L), lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j < ε / 5 := by
      have hsub1 : S_all.filter (fun j => j < L) ⊆ (range L).filter (fun j => 2 ≤ j ∧ j ≤ m n) := by
        intro j hj; simp only [S_all, mem_filter, mem_range] at hj ⊢; exact ⟨hj.2, hj.1.2⟩
      have hle_sum : ∑ j ∈ S_all.filter (fun j => j < L), lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j ≤
          ∑ j ∈ (range L).filter (fun j => 2 ≤ j ∧ j ≤ m n), lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun j _ _ => by
          have : 0 ≤ binReturnProb n (t n) j := le_trans (le_of_lt ha_pos) ((binary_radial_monotonicity n (t n)).2.2 j)
          positivity
      exact lt_of_le_of_lt hle_sum (hshort_lt L (by omega))
    have hpart2 : ∑ j ∈ S_all.filter (fun j => ¬ j < L), lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j < ε / 5 := by
      calc ∑ j ∈ S_all.filter (fun j => ¬ j < L), lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j
          ≤ ∑ j ∈ S_all.filter (fun j => ¬ j < L), lam ^ j / (j.factorial : ℝ) * Real.exp (-B + C₂ * (Real.log (n : ℝ)) ^ 2) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hgeL : L ≤ j := not_lt.mp (mem_filter.mp hj).2
            have hfac_le : (j.factorial : ℝ) ≤ ((j + 1).factorial : ℝ) := by
              exact_mod_cast Nat.factorial_le (by omega)
            have h1 : lam ^ j / ((j + 1).factorial : ℝ) ≤ lam ^ j / (j.factorial : ℝ) :=
              div_le_div_of_nonneg_left (pow_nonneg hlam_nn j) (by exact_mod_cast Nat.factorial_pos j) hfac_le
            have h2 := hPL_all j hgeL
            have hPj_nn : 0 ≤ binReturnProb n (t n) j := le_trans (le_of_lt ha_pos) ((binary_radial_monotonicity n (t n)).2.2 j)
            exact mul_le_mul h1 h2 hPj_nn (by positivity)
        _ = (∑ j ∈ S_all.filter (fun j => ¬ j < L), lam ^ j / (j.factorial : ℝ)) * Real.exp (-B + C₂ * (Real.log (n : ℝ)) ^ 2) := by
            rw [Finset.sum_mul]
        _ ≤ Real.exp lam * Real.exp (-B + C₂ * (Real.log (n : ℝ)) ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
            have hsub2 : S_all.filter (fun j => ¬ j < L) ⊆ range (m n + 1) :=
              (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
            exact (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun j _ _ => by positivity).trans
              (Real.sum_le_exp_of_nonneg hlam_nn (m n + 1))
        _ = Real.exp (lam - B + C₂ * (Real.log (n : ℝ)) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(1 / 10000) * cB * (n : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hsq_nn : 0 ≤ (Real.log (n : ℝ)) ^ 2 := sq_nonneg _
            nlinarith [hcase, hdom_le, hB_lb, hC₁, hC₂]
        _ < ε / 5 := hexp_lt
    linarith
  · -- Case 2: `B / 2 < lam ≤ β * B`!
    push_neg at hcase
    let j₁ : ℕ := Nat.floor (s * lam)
    -- Event decomposition: `¬ indep` implies either (i) `|S| > s * lam`, or (ii) short circuit `2 ≤ j < 3L`,
    -- or (iii) long circuit `3L ≤ j ≤ min(m n, j₁)` on `{|S| ≤ s * lam}`!
    let EvBig := Finset.univ.filter (fun G : BinGen (m n) n => s * lam < ((binHits (t n) G).card : ℝ))
    let EvShort := Finset.univ.filter (fun G : BinGen (m n) n =>
      ∃ j ∈ (range (3 * L)).filter (fun j => 2 ≤ j ∧ j ≤ m n),
        ∃ C : Finset (Fin (m n) → ZMod 2), IsBinCircuit C ∧ C.card = j + 1 ∧ C ⊆ binHits (t n) G)
    let S_long := (range (min (m n) j₁ + 1)).filter (fun j => 3 * L ≤ j)
    let EvLong := Finset.univ.filter (fun G : BinGen (m n) n =>
      ((binHits (t n) G).card : ℝ) ≤ s * lam ∧
      ∃ j ∈ S_long, ∃ C : Finset (Fin (m n) → ZMod 2), IsBinCircuit C ∧ C.card = j + 1 ∧ C ⊆ binHits (t n) G)
    have hcov : Finset.univ.filter (fun G : BinGen (m n) n =>
          ¬ LinearIndependent (ZMod 2) (fun x : ↥(binHits (t n) G) => x.1)) ⊆
        EvBig ∪ EvShort ∪ EvLong := by
      intro G hG
      by_cases hbig : s * lam < ((binHits (t n) G).card : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hbig⟩))
      · push_neg at hbig
        have h0not : (0 : Fin (m n) → ZMod 2) ∉ binHits (t n) G := by simp [binHits]
        obtain ⟨C, hCS, hC⟩ := exists_circuit_of_not_linearIndependent (binHits (t n) G) h0not (mem_filter.mp hG).2
        have hsz := hcirc_size C hC
        set j := C.card - 1
        have hCc : C.card = j + 1 := by have := hC.1; omega
        by_cases hj3L : j < 3 * L
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          simp only [EvShort, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨j, ⟨Finset.mem_range.mpr hj3L, hsz.1, hsz.2⟩, C, hC, hCc, hCS⟩
        · push_neg at hj3L
          have hj_le_j1 : j ≤ j₁ := by
            have hCle : (C.card : ℝ) ≤ ((binHits (t n) G).card : ℝ) := by exact_mod_cast Finset.card_le_card hCS
            have hj_le_s : (j : ℝ) ≤ s * lam := by
              have : (j : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast (by omega : j ≤ C.card)
              linarith
            exact Nat.le_floor hj_le_s
          refine Finset.mem_union_right _ ?_
          simp only [EvLong, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hbig, j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj3L⟩, C, hC, hCc, hCS⟩
    -- Bound (i) `EvBig`: Chebyshev!
    have hBig_lt : (EvBig.card : ℝ) / (Fintype.card (BinGen (m n) n) : ℝ) < ε / 5 := by
      have hm1 : 1 ≤ m n := by
        by_contra hm0
        have hm_eq : m n = 0 := by omega
        have hlam0 : lam = 0 := by dsimp [lam]; rw [hm_eq]; norm_num
        linarith
      have hcheb := binHits_chebyshev (m := m n) (n := n) (t := t n) hm1 (s := s) hs_gt1
      have hle : 1 / ((s - 1) ^ 2 * lam) ≤ 2 / ((s - 1) ^ 2 * cB * (n : ℝ)) := by
        have hden1 : 0 < (s - 1) ^ 2 * lam := mul_pos (sq_pos_of_ne_zero (by linarith)) (by linarith)
        have hden2 : 0 < (s - 1) ^ 2 * cB * (n : ℝ) := by positivity
        rw [div_le_div_iff₀ hden1 hden2]
        have : cB * (n : ℝ) ≤ 2 * lam := by linarith
        nlinarith [sq_pos_of_ne_zero (show s - 1 ≠ 0 by linarith)]
      exact lt_of_le_of_lt (hcheb.trans hle) hinv_lt
    -- Bound (ii) `EvShort`: `hshort_lt (3 * L)`!
    have hShort_lt : (EvShort.card : ℝ) / (Fintype.card (BinGen (m n) n) : ℝ) < ε / 5 := by
      have hle : (EvShort.card : ℝ) / (Fintype.card (BinGen (m n) n) : ℝ) ≤
          ∑ j ∈ (range (3 * L)).filter (fun j => 2 ≤ j ∧ j ≤ m n),
            lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j := by
        convert hcirc_ev ((range (3 * L)).filter (fun j => 2 ≤ j ∧ j ≤ m n))
          (fun j hj => (Finset.mem_filter.mp hj).2)
      exact lt_of_le_of_lt hle (hshort_lt (3 * L) le_rfl)
    -- Bound (iii) `EvLong`: apply `quotient_stopped_sieve_cond_pgf` to each long circuit `C`!
    have hLong_lt : (EvLong.card : ℝ) / (Fintype.card (BinGen (m n) n) : ℝ) < 3 * (ε / 5) := by
      let Circ (j : ℕ) := Finset.univ.filter (fun C : Finset (Fin (m n) → ZMod 2) => IsBinCircuit C ∧ C.card = j + 1)
      have hsubL : EvLong ⊆ S_long.biUnion (fun j => (Circ j).biUnion (fun C =>
          Finset.univ.filter (fun G : BinGen (m n) n => ((binHits (t n) G).card : ℝ) ≤ s * lam ∧ C ⊆ binHits (t n) G))) := by
        intro G hG
        rcases (mem_filter.mp hG).2 with ⟨hbig, j, hj, C, hC, hCc, hCG⟩
        exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_biUnion.mpr ⟨C, mem_filter.mpr ⟨mem_univ _, hC, hCc⟩,
          mem_filter.mpr ⟨mem_univ _, hbig, hCG⟩⟩⟩
      -- For each `j ∈ S_long` and `C ∈ Circ j`, apply exponential Markov on `z^{|S \ W|}` + `quotient_stopped_sieve_cond_pgf`!
      have hC_markov : ∀ j ∈ S_long, ∀ C ∈ Circ j,
          ((Finset.univ.filter (fun G : BinGen (m n) n => ((binHits (t n) G).card : ℝ) ≤ s * lam ∧ C ⊆ binHits (t n) G)).card : ℝ) /
            (Fintype.card (BinGen (m n) n) : ℝ) ≤
          a ^ j * binReturnProb n (t n) j *
            (z ^ j * Real.exp (s * lam * Real.log (1 / z)) *
              (Real.exp (-p * lam + p * (2 : ℝ) ^ j * a) +
               (L : ℝ) * ((m n : ℝ) + 2) ^ L * (binReturnProb n (t n) 2 * binReturnProb n (t n) L / binReturnProb n (t n) j + a) *
                 Real.exp (p * lam) +
               (2 : ℝ) ^ j * (binReturnProb n (t n) L * binReturnProb n (t n) L / binReturnProb n (t n) j + a) *
                 Real.exp (2 * p * lam))) := by
        intro j hj C hCmem
        have hj3L : 3 * L ≤ j := (mem_filter.mp hj).2
        have hC : IsBinCircuit C := (mem_filter.mp hCmem).2.1
        have hCc : C.card = j + 1 := (mem_filter.mp hCmem).2.2
        let W := Submodule.span (ZMod 2) (C : Set (Fin (m n) → ZMod 2))
        let L_out := Finset.univ.filter (fun x : Fin (m n) → ZMod 2 => x ∉ W)
        let A := Finset.univ.filter (fun G : BinGen (m n) n => C ⊆ binHits (t n) G)
        have hA_prob : (A.card : ℝ) / (Fintype.card (BinGen (m n) n) : ℝ) = a ^ j * binReturnProb n (t n) j := by
          have h := prob_circuit_subset_binHits (n := n) (t := t n) C hC
          dsimp only at h
          have hj_eq : C.card - 1 = j := by omega
          rw [hj_eq] at h
          exact h
        have hPj_pos : 0 < binReturnProb n (t n) j := lt_of_lt_of_le ha_pos ((binary_radial_monotonicity n (t n)).2.2 j)
        have hA_pos : (0 : ℝ) < (A.card : ℝ) := by
          have : 0 < a ^ j * binReturnProb n (t n) j := mul_pos (pow_pos ha_pos j) hPj_pos
          rw [← hA_prob] at this
          exact (div_pos_iff_of_pos_right htot_pos).mp this
        -- On `{|S| ≤ s * lam ∧ C ⊆ S}`, `|S ∩ L_out| ≤ |S| - |C| ≤ s * lam - j`, so `z^{s * lam - j} ≤ z^{|S ∩ L_out|}`!
        have hmarkov_num : ((Finset.univ.filter (fun G : BinGen (m n) n =>
              ((binHits (t n) G).card : ℝ) ≤ s * lam ∧ C ⊆ binHits (t n) G)).card : ℝ) ≤
            z ^ j * Real.exp (s * lam * Real.log (1 / z)) *
              (∑ G ∈ A, z ^ (binHits (t n) G ∩ L_out).card) := by
          -- Equivalently: `z^{s * lam - j} = z^{-j} * exp(-s * lam * log(1/z))`, so multiply by `z^j * exp(s * lam * log(1/z))`!
          have hinv_eq : Real.exp (-(s * lam * Real.log (1 / z))) * Real.exp (s * lam * Real.log (1 / z)) = 1 := by
            rw [← Real.exp_add]; simp
          have hz_ge : ∀ G ∈ Finset.univ.filter (fun G : BinGen (m n) n =>
              ((binHits (t n) G).card : ℝ) ≤ s * lam ∧ C ⊆ binHits (t n) G),
              1 ≤ z ^ j * Real.exp (s * lam * Real.log (1 / z)) * z ^ (binHits (t n) G ∩ L_out).card := by
            intro G hG
            have hG_le : ((binHits (t n) G).card : ℝ) ≤ s * lam := (mem_filter.mp hG).2.1
            have hCG : C ⊆ binHits (t n) G := (mem_filter.mp hG).2.2
            -- `C` and `binHits (t n) G ∩ L_out` are disjoint subsets of `binHits (t n) G`!
            have hdisj_CL : Disjoint C (binHits (t n) G ∩ L_out) := Finset.disjoint_left.mpr fun x hxC hxL =>
              (mem_filter.mp (Finset.mem_inter.mp hxL).2).2 (Submodule.subset_span (Finset.mem_coe.mpr hxC))
            have hcard_le : C.card + (binHits (t n) G ∩ L_out).card ≤ (binHits (t n) G).card := by
              rw [← Finset.card_union_of_disjoint hdisj_CL]
              exact Finset.card_le_card (Finset.union_subset hCG Finset.inter_subset_left)
            have hsum_le : (j : ℝ) + ((binHits (t n) G ∩ L_out).card : ℝ) ≤ s * lam := by
              have : j + (binHits (t n) G ∩ L_out).card ≤ (binHits (t n) G).card := by omega
              have h1 : (j : ℝ) + ((binHits (t n) G ∩ L_out).card : ℝ) ≤ ((binHits (t n) G).card : ℝ) := by
                exact_mod_cast this
              linarith
            -- `z^j * z^{|S ∩ L_out|} = exp((j + |S ∩ L_out|) * log z) ≥ exp(s * lam * log z) = exp(-s * lam * log(1/z))`!
            have hpow_eq : z ^ j * z ^ (binHits (t n) G ∩ L_out).card =
                Real.exp (((j : ℝ) + ((binHits (t n) G ∩ L_out).card : ℝ)) * Real.log z) := by
              rw [← pow_add, ← Real.rpow_natCast, Real.rpow_def_of_pos hz_pos]
              congr 1; push_cast; ring
            have hlog_neg : Real.log z < 0 := Real.log_neg hz_pos hz_lt1
            have hlog_inv : Real.log (1 / z) = -Real.log z := by
              rw [one_div, Real.log_inv]
            calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
              _ ≤ Real.exp ((s * lam - ((j : ℝ) + ((binHits (t n) G ∩ L_out).card : ℝ))) * Real.log (1 / z)) := by
                  apply Real.exp_le_exp.mpr
                  exact mul_nonneg (by linarith) (by rw [hlog_inv]; linarith)
              _ = Real.exp (s * lam * Real.log (1 / z)) *
                    Real.exp (((j : ℝ) + ((binHits (t n) G ∩ L_out).card : ℝ)) * Real.log z) := by
                  rw [← Real.exp_add]; congr 1; rw [hlog_inv]; ring
              _ = z ^ j * Real.exp (s * lam * Real.log (1 / z)) * z ^ (binHits (t n) G ∩ L_out).card := by
                  rw [← hpow_eq]; ring
          have hsubA : Finset.univ.filter (fun G : BinGen (m n) n =>
              ((binHits (t n) G).card : ℝ) ≤ s * lam ∧ C ⊆ binHits (t n) G) ⊆ A := by
            intro G hG; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hG).2.2⟩
          calc ((Finset.univ.filter (fun G : BinGen (m n) n =>
                ((binHits (t n) G).card : ℝ) ≤ s * lam ∧ C ⊆ binHits (t n) G)).card : ℝ)
              = ∑ _G ∈ Finset.univ.filter (fun G : BinGen (m n) n =>
                  ((binHits (t n) G).card : ℝ) ≤ s * lam ∧ C ⊆ binHits (t n) G), (1 : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ ∑ G ∈ Finset.univ.filter (fun G : BinGen (m n) n =>
                  ((binHits (t n) G).card : ℝ) ≤ s * lam ∧ C ⊆ binHits (t n) G),
                  (z ^ j * Real.exp (s * lam * Real.log (1 / z)) * z ^ (binHits (t n) G ∩ L_out).card) :=
                Finset.sum_le_sum hz_ge
            _ ≤ ∑ G ∈ A, (z ^ j * Real.exp (s * lam * Real.log (1 / z)) * z ^ (binHits (t n) G ∩ L_out).card) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsubA fun G _ _ => by positivity
            _ = z ^ j * Real.exp (s * lam * Real.log (1 / z)) * (∑ G ∈ A, z ^ (binHits (t n) G ∩ L_out).card) := by
                rw [← Finset.mul_sum]
        have hpgf := quotient_stopped_sieve_cond_pgf (n := n) (t := t n) C hC hCc hL2 hj3L p hp0 hp1
        rw [← hz_eq] at hpgf
        calc ((Finset.univ.filter (fun G : BinGen (m n) n => ((binHits (t n) G).card : ℝ) ≤ s * lam ∧ C ⊆ binHits (t n) G)).card : ℝ) /
              (Fintype.card (BinGen (m n) n) : ℝ)
            ≤ (z ^ j * Real.exp (s * lam * Real.log (1 / z)) * (∑ G ∈ A, z ^ (binHits (t n) G ∩ L_out).card)) /
              (Fintype.card (BinGen (m n) n) : ℝ) := div_le_div_of_nonneg_right hmarkov_num (le_of_lt htot_pos)
          _ = ((A.card : ℝ) / (Fintype.card (BinGen (m n) n) : ℝ)) *
              (z ^ j * Real.exp (s * lam * Real.log (1 / z)) * ((∑ G ∈ A, z ^ (binHits (t n) G ∩ L_out).card) / (A.card : ℝ))) := by
              have hA_cancel : (A.card : ℝ) * ((∑ G ∈ A, z ^ (binHits (t n) G ∩ L_out).card) / (A.card : ℝ)) =
                  ∑ G ∈ A, z ^ (binHits (t n) G ∩ L_out).card := mul_div_cancel₀ _ (ne_of_gt hA_pos)
              conv_lhs => rw [← hA_cancel]
              ring
          _ = a ^ j * binReturnProb n (t n) j *
              (z ^ j * Real.exp (s * lam * Real.log (1 / z)) * ((∑ G ∈ A, z ^ (binHits (t n) G ∩ L_out).card) / (A.card : ℝ))) := by
              rw [hA_prob]
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hpgf (mul_nonneg (pow_nonneg (le_of_lt hz_pos) j) (le_of_lt (Real.exp_pos _))))
                (mul_nonneg (pow_nonneg (le_of_lt ha_pos) j) (le_of_lt hPj_pos))
      -- Sum over `j ∈ S_long` and `C ∈ Circ j`!
      have hLong_sum : (EvLong.card : ℝ) / (Fintype.card (BinGen (m n) n) : ℝ) ≤
          ∑ j ∈ S_long, lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j *
            (z ^ j * Real.exp (s * lam * Real.log (1 / z)) *
              (Real.exp (-p * lam + p * (2 : ℝ) ^ j * a) +
               (L : ℝ) * ((m n : ℝ) + 2) ^ L * (binReturnProb n (t n) 2 * binReturnProb n (t n) L / binReturnProb n (t n) j + a) *
                 Real.exp (p * lam) +
               (2 : ℝ) ^ j * (binReturnProb n (t n) L * binReturnProb n (t n) L / binReturnProb n (t n) j + a) *
                 Real.exp (2 * p * lam))) := by
        have hcardL : (EvLong.card : ℝ) ≤ ∑ j ∈ S_long, ∑ C ∈ Circ j,
            ((Finset.univ.filter (fun G : BinGen (m n) n => ((binHits (t n) G).card : ℝ) ≤ s * lam ∧ C ⊆ binHits (t n) G)).card : ℝ) := by
          have h1 := (Finset.card_le_card hsubL).trans Finset.card_biUnion_le
          have h2 := h1.trans (Finset.sum_le_sum fun j _ => Finset.card_biUnion_le)
          exact_mod_cast h2
        calc (EvLong.card : ℝ) / (Fintype.card (BinGen (m n) n) : ℝ)
            ≤ ∑ j ∈ S_long, ∑ C ∈ Circ j,
                (((Finset.univ.filter (fun G : BinGen (m n) n => ((binHits (t n) G).card : ℝ) ≤ s * lam ∧ C ⊆ binHits (t n) G)).card : ℝ) /
                  (Fintype.card (BinGen (m n) n) : ℝ)) := by
              have := div_le_div_of_nonneg_right hcardL (le_of_lt htot_pos)
              simpa [Finset.sum_div] using this
          _ ≤ ∑ j ∈ S_long, ((Circ j).card : ℝ) * (a ^ j * binReturnProb n (t n) j *
                (z ^ j * Real.exp (s * lam * Real.log (1 / z)) *
                  (Real.exp (-p * lam + p * (2 : ℝ) ^ j * a) +
                   (L : ℝ) * ((m n : ℝ) + 2) ^ L * (binReturnProb n (t n) 2 * binReturnProb n (t n) L / binReturnProb n (t n) j + a) *
                     Real.exp (p * lam) +
                   (2 : ℝ) ^ j * (binReturnProb n (t n) L * binReturnProb n (t n) L / binReturnProb n (t n) j + a) *
                     Real.exp (2 * p * lam)))) := by
              refine Finset.sum_le_sum fun j hj => ?_
              calc ∑ C ∈ Circ j, _ ≤ ∑ _C ∈ Circ j, _ := Finset.sum_le_sum fun C hC => hC_markov j hj C hC
                _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj2 : 2 ≤ j := by have := (mem_filter.mp hj).2; omega
              have hfac := card_binCircuits_mul_factorial_le (m n) j hj2
              have hfac_pos : (0 : ℝ) < ((j + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (j + 1)
              have hCirc_le : ((Circ j).card : ℝ) * a ^ j ≤ lam ^ j / ((j + 1).factorial : ℝ) := by
                rw [le_div_iff₀ hfac_pos]
                have h1m : 1 ≤ 2 ^ (m n) := Nat.one_le_pow (m n) 2 (by omega)
                have h1 : ((Circ j).card : ℝ) * ((j + 1).factorial : ℝ) ≤ ((2 : ℝ) ^ (m n) - 1) ^ j := by
                  have hcast : (((2 ^ (m n) - 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (m n) - 1 := by
                    rw [Nat.cast_sub h1m, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
                  rw [← hcast]; exact_mod_cast hfac
                calc ((Circ j).card : ℝ) * a ^ j * ((j + 1).factorial : ℝ)
                    = ((Circ j).card : ℝ) * ((j + 1).factorial : ℝ) * a ^ j := by ring
                  _ ≤ ((2 : ℝ) ^ (m n) - 1) ^ j * a ^ j := mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt ha_pos) j)
                  _ = lam ^ j := by dsimp [lam]; rw [mul_pow]
              have hPj_nn : 0 ≤ binReturnProb n (t n) j := le_trans (le_of_lt ha_pos) ((binary_radial_monotonicity n (t n)).2.2 j)
              have hP2_nn : 0 ≤ binReturnProb n (t n) 2 := le_trans (le_of_lt ha_pos) ((binary_radial_monotonicity n (t n)).2.2 2)
              have hPL_nn : 0 ≤ binReturnProb n (t n) L := le_trans (le_of_lt ha_pos) ((binary_radial_monotonicity n (t n)).2.2 L)
              let br : ℝ := binReturnProb n (t n) j *
                  (z ^ j * Real.exp (s * lam * Real.log (1 / z)) *
                    (Real.exp (-p * lam + p * (2 : ℝ) ^ j * a) +
                     (L : ℝ) * ((m n : ℝ) + 2) ^ L * (binReturnProb n (t n) 2 * binReturnProb n (t n) L / binReturnProb n (t n) j + a) *
                       Real.exp (p * lam) +
                     (2 : ℝ) ^ j * (binReturnProb n (t n) L * binReturnProb n (t n) L / binReturnProb n (t n) j + a) *
                       Real.exp (2 * p * lam)))
              have hbr_nn : 0 ≤ br := by
                dsimp only [br]
                refine mul_nonneg hPj_nn (mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hz_pos) _) (le_of_lt (Real.exp_pos _))) ?_)
                refine add_nonneg (add_nonneg (le_of_lt (Real.exp_pos _)) ?_) ?_
                · exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) _))
                    (add_nonneg (div_nonneg (mul_nonneg hP2_nn hPL_nn) hPj_nn) (le_of_lt ha_pos))) (le_of_lt (Real.exp_pos _))
                · exact mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
                    (add_nonneg (div_nonneg (mul_nonneg hPL_nn hPL_nn) hPj_nn) (le_of_lt ha_pos))) (le_of_lt (Real.exp_pos _))
              have hL_eq : ((Circ j).card : ℝ) * (a ^ j * binReturnProb n (t n) j *
                    (z ^ j * Real.exp (s * lam * Real.log (1 / z)) *
                      (Real.exp (-p * lam + p * (2 : ℝ) ^ j * a) +
                       (L : ℝ) * ((m n : ℝ) + 2) ^ L * (binReturnProb n (t n) 2 * binReturnProb n (t n) L / binReturnProb n (t n) j + a) *
                         Real.exp (p * lam) +
                       (2 : ℝ) ^ j * (binReturnProb n (t n) L * binReturnProb n (t n) L / binReturnProb n (t n) j + a) *
                         Real.exp (2 * p * lam)))) =
                  (((Circ j).card : ℝ) * a ^ j) * br := by dsimp only [br]; ring
              have hR_eq : lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j *
                    (z ^ j * Real.exp (s * lam * Real.log (1 / z)) *
                      (Real.exp (-p * lam + p * (2 : ℝ) ^ j * a) +
                       (L : ℝ) * ((m n : ℝ) + 2) ^ L * (binReturnProb n (t n) 2 * binReturnProb n (t n) L / binReturnProb n (t n) j + a) *
                         Real.exp (p * lam) +
                       (2 : ℝ) ^ j * (binReturnProb n (t n) L * binReturnProb n (t n) L / binReturnProb n (t n) j + a) *
                         Real.exp (2 * p * lam))) =
                  (lam ^ j / ((j + 1).factorial : ℝ)) * br := by dsimp only [br]; ring
              rw [hL_eq, hR_eq]
              exact mul_le_mul_of_nonneg_right hCirc_le hbr_nn
      -- Bound each of the three terms in `hLong_sum` by `< ε / 5`!
      have hlog_invz_pos : 0 < Real.log (1 / z) := Real.log_pos (by dsimp [z]; norm_num)
      have h2ja_le1 : ∀ j ∈ S_long, (2 : ℝ) ^ j * a ≤ 1 := fun j hj => by
        have hj_le : (j : ℝ) ≤ s * lam := le_trans (by exact_mod_cast (by have := mem_range.mp (mem_filter.mp hj).1; omega : j ≤ j₁))
          (Nat.floor_le (by positivity))
        have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
        rw [ha_eq, show (2 : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log 2) by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)], ← Real.exp_add]
        exact Real.exp_le_one_iff.mpr (by dsimp [s, β] at *; nlinarith)
      have hSlong_fac : ∀ j : ℕ, lam ^ j / ((j + 1).factorial : ℝ) * z ^ j ≤ (z * lam) ^ j / (j.factorial : ℝ) := fun j => by
        rw [div_mul_eq_mul_div, ← mul_pow, mul_comm lam z]
        exact div_le_div_of_nonneg_left (pow_nonneg (mul_nonneg (le_of_lt hz_pos) hlam_nn) j)
          (by exact_mod_cast Nat.factorial_pos j) (by exact_mod_cast Nat.factorial_le (by omega))
      have hSlong_sum_exp : ∑ j ∈ S_long, (z * lam) ^ j / (j.factorial : ℝ) ≤ Real.exp (z * lam) := by
        have hsub : S_long ⊆ range (min (m n) j₁ + 1) := Finset.filter_subset _ _
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by positivity).trans
          (Real.sum_le_exp_of_nonneg (by positivity) _)
      -- Term 1 `< ε / 5`:
      have hT1 : ∑ j ∈ S_long, lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j *
          (z ^ j * Real.exp (s * lam * Real.log (1 / z)) * Real.exp (-p * lam + p * (2 : ℝ) ^ j * a)) < ε / 5 := by
        have hterm1 : ∀ j ∈ S_long,
            lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j *
              (z ^ j * Real.exp (s * lam * Real.log (1 / z)) * Real.exp (-p * lam + p * (2 : ℝ) ^ j * a)) ≤
            ((z * lam) ^ j / (j.factorial : ℝ)) *
              Real.exp (-B + C₂ * (Real.log (n : ℝ)) ^ 2 + s * lam * Real.log (1 / z) - p * lam + 1) := by
          intro j hj
          have hjL : L ≤ j := by have := (mem_filter.mp hj).2; omega
          have hP := hPL_all j hjL
          have h2a := h2ja_le1 j hj
          have hexp1 : Real.exp (-p * lam + p * (2 : ℝ) ^ j * a) ≤ Real.exp (-p * lam + 1) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have hfac := hSlong_fac j
          have hPj_nn : 0 ≤ binReturnProb n (t n) j := le_trans (le_of_lt ha_pos) ((binary_radial_monotonicity n (t n)).2.2 j)
          calc lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j *
                (z ^ j * Real.exp (s * lam * Real.log (1 / z)) * Real.exp (-p * lam + p * (2 : ℝ) ^ j * a))
              = (lam ^ j / ((j + 1).factorial : ℝ) * z ^ j) *
                (binReturnProb n (t n) j * Real.exp (s * lam * Real.log (1 / z)) * Real.exp (-p * lam + p * (2 : ℝ) ^ j * a)) := by ring
            _ ≤ ((z * lam) ^ j / (j.factorial : ℝ)) *
                (Real.exp (-B + C₂ * (Real.log (n : ℝ)) ^ 2) * Real.exp (s * lam * Real.log (1 / z)) * Real.exp (-p * lam + 1)) := by
                refine mul_le_mul hfac ?_ (by positivity) (by positivity)
                exact mul_le_mul (mul_le_mul_of_nonneg_right hP (le_of_lt (Real.exp_pos _))) hexp1
                  (le_of_lt (Real.exp_pos _)) (by positivity)
            _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
        calc ∑ j ∈ S_long, _
            ≤ ∑ j ∈ S_long, (((z * lam) ^ j / (j.factorial : ℝ)) *
                Real.exp (-B + C₂ * (Real.log (n : ℝ)) ^ 2 + s * lam * Real.log (1 / z) - p * lam + 1)) :=
              Finset.sum_le_sum hterm1
          _ = (∑ j ∈ S_long, (z * lam) ^ j / (j.factorial : ℝ)) *
                Real.exp (-B + C₂ * (Real.log (n : ℝ)) ^ 2 + s * lam * Real.log (1 / z) - p * lam + 1) := by
              rw [Finset.sum_mul]
          _ ≤ Real.exp (z * lam) * Real.exp (-B + C₂ * (Real.log (n : ℝ)) ^ 2 + s * lam * Real.log (1 / z) - p * lam + 1) :=
              mul_le_mul_of_nonneg_right hSlong_sum_exp (le_of_lt (Real.exp_pos _))
          _ = Real.exp (lam * (1 - 2 * p + s * Real.log (1 / z)) - B + C₂ * (Real.log (n : ℝ)) ^ 2 + 1) := by
              rw [← Real.exp_add, hz_eq]; congr 1; ring
          _ ≤ Real.exp (-(1 / 10000) * cB * (n : ℝ)) := by
              apply Real.exp_le_exp.mpr
              have hc1_pos : 0 < 1 - 2 * p + s * Real.log (1 / z) := by dsimp [p, s]; nlinarith
              have hlam_bound : lam * (1 - 2 * p + s * Real.log (1 / z)) - B ≤ (β * (1 - 2 * p + s * Real.log (1 / z)) - 1) * B := by
                have := mul_le_mul_of_nonneg_right hlam_le (le_of_lt hc1_pos); linarith
              have hsq_ge1 : 1 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
              nlinarith [hE1, hlam_bound, hdom_le, hB_lb, hC₁, hC₂, hsq_ge1]
          _ < ε / 5 := hexp_lt
      -- Term 2 `< ε / 5`:
      have hT2 : ∑ j ∈ S_long, lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j *
          (z ^ j * Real.exp (s * lam * Real.log (1 / z)) *
            ((L : ℝ) * ((m n : ℝ) + 2) ^ L * (binReturnProb n (t n) 2 * binReturnProb n (t n) L / binReturnProb n (t n) j + a) *
              Real.exp (p * lam))) < ε / 5 := by
        have hterm2 : ∀ j ∈ S_long,
            lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j *
              (z ^ j * Real.exp (s * lam * Real.log (1 / z)) *
                ((L : ℝ) * ((m n : ℝ) + 2) ^ L * (binReturnProb n (t n) 2 * binReturnProb n (t n) L / binReturnProb n (t n) j + a) *
                  Real.exp (p * lam))) ≤
            ((z * lam) ^ j / (j.factorial : ℝ)) *
              (2 * (L : ℝ) * (3 * (n : ℝ) + 2) ^ L *
                Real.exp (-1.17 * B + (cB / 10000) * (n : ℝ) + C₂ * (Real.log (n : ℝ)) ^ 2 +
                  s * lam * Real.log (1 / z) + p * lam)) := by
          intro j hj
          have hjL : L ≤ j := by have := (mem_filter.mp hj).2; omega
          have hPj_pos : 0 < binReturnProb n (t n) j := lt_of_lt_of_le ha_pos ((binary_radial_monotonicity n (t n)).2.2 j)
          have hPL := hPL_all L le_rfl
          have hPj := hPL_all j hjL
          -- `P_j * (P_2 * P_L / P_j + a) = P_2 * P_L + P_j * a ≤ 2 * exp(-1.17 B + (cB/10000) n + C₂ (ln n)^2)`!
          have hcomb : binReturnProb n (t n) j * (binReturnProb n (t n) 2 * binReturnProb n (t n) L / binReturnProb n (t n) j + a) ≤
              2 * Real.exp (-1.17 * B + (cB / 10000) * (n : ℝ) + C₂ * (Real.log (n : ℝ)) ^ 2) := by
            have heq : binReturnProb n (t n) j * (binReturnProb n (t n) 2 * binReturnProb n (t n) L / binReturnProb n (t n) j + a) =
                binReturnProb n (t n) 2 * binReturnProb n (t n) L + binReturnProb n (t n) j * a := by
              field_simp [ne_of_gt hPj_pos]
            rw [heq]
            have h1 : binReturnProb n (t n) 2 * binReturnProb n (t n) L ≤
                Real.exp (-1.17 * B + (cB / 10000) * (n : ℝ) + C₂ * (Real.log (n : ℝ)) ^ 2) := by
              have hP2_nn : 0 ≤ binReturnProb n (t n) 2 := le_trans (le_of_lt ha_pos) ((binary_radial_monotonicity n (t n)).2.2 2)
              have hPL_nn : 0 ≤ binReturnProb n (t n) L := le_trans (le_of_lt ha_pos) ((binary_radial_monotonicity n (t n)).2.2 L)
              refine (mul_le_mul hP2_le hPL hPL_nn (le_of_lt (Real.exp_pos _))).trans_eq ?_
              rw [← Real.exp_add]; congr 1; ring
            have h2 : binReturnProb n (t n) j * a ≤
                Real.exp (-1.17 * B + (cB / 10000) * (n : ℝ) + C₂ * (Real.log (n : ℝ)) ^ 2) := by
              rw [ha_eq]
              refine (mul_le_mul_of_nonneg_right hPj (le_of_lt (Real.exp_pos _))).trans ?_
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by nlinarith)
            linarith
          have hm2 : ((m n : ℝ) + 2) ^ L ≤ (3 * (n : ℝ) + 2) ^ L :=
            pow_le_pow_left₀ (by positivity) (by linarith) L
          have hfac := hSlong_fac j
          calc lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j *
                (z ^ j * Real.exp (s * lam * Real.log (1 / z)) *
                  ((L : ℝ) * ((m n : ℝ) + 2) ^ L * (binReturnProb n (t n) 2 * binReturnProb n (t n) L / binReturnProb n (t n) j + a) *
                    Real.exp (p * lam)))
              = (lam ^ j / ((j + 1).factorial : ℝ) * z ^ j) *
                (((L : ℝ) * ((m n : ℝ) + 2) ^ L) *
                  (binReturnProb n (t n) j * (binReturnProb n (t n) 2 * binReturnProb n (t n) L / binReturnProb n (t n) j + a)) *
                  (Real.exp (s * lam * Real.log (1 / z)) * Real.exp (p * lam))) := by ring
            _ ≤ ((z * lam) ^ j / (j.factorial : ℝ)) *
                (((L : ℝ) * (3 * (n : ℝ) + 2) ^ L) *
                  (2 * Real.exp (-1.17 * B + (cB / 10000) * (n : ℝ) + C₂ * (Real.log (n : ℝ)) ^ 2)) *
                  (Real.exp (s * lam * Real.log (1 / z)) * Real.exp (p * lam))) := by
                have hP2_nn : 0 ≤ binReturnProb n (t n) 2 := le_trans (le_of_lt ha_pos) ((binary_radial_monotonicity n (t n)).2.2 2)
                have hPL_nn : 0 ≤ binReturnProb n (t n) L := le_trans (le_of_lt ha_pos) ((binary_radial_monotonicity n (t n)).2.2 L)
                have hcomb_nn : 0 ≤ binReturnProb n (t n) j * (binReturnProb n (t n) 2 * binReturnProb n (t n) L / binReturnProb n (t n) j + a) :=
                  mul_nonneg (le_of_lt hPj_pos) (add_nonneg (div_nonneg (mul_nonneg hP2_nn hPL_nn) (le_of_lt hPj_pos)) (le_of_lt ha_pos))
                have hinner : ((L : ℝ) * ((m n : ℝ) + 2) ^ L) *
                      (binReturnProb n (t n) j * (binReturnProb n (t n) 2 * binReturnProb n (t n) L / binReturnProb n (t n) j + a)) ≤
                    ((L : ℝ) * (3 * (n : ℝ) + 2) ^ L) *
                      (2 * Real.exp (-1.17 * B + (cB / 10000) * (n : ℝ) + C₂ * (Real.log (n : ℝ)) ^ 2)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hm2 (Nat.cast_nonneg _)) hcomb hcomb_nn (by positivity)
                refine mul_le_mul hfac (mul_le_mul_of_nonneg_right hinner (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))))
                  (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) _)) hcomb_nn)
                    (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))) (by positivity)
            _ = _ := by
                have hexp3 : Real.exp (-1.17 * B + (cB / 10000) * (n : ℝ) + C₂ * (Real.log (n : ℝ)) ^ 2) *
                      (Real.exp (s * lam * Real.log (1 / z)) * Real.exp (p * lam)) =
                    Real.exp (-1.17 * B + (cB / 10000) * (n : ℝ) + C₂ * (Real.log (n : ℝ)) ^ 2 +
                      s * lam * Real.log (1 / z) + p * lam) := by
                  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
                rw [← hexp3]; ring
        calc ∑ j ∈ S_long, _
            ≤ (∑ j ∈ S_long, (z * lam) ^ j / (j.factorial : ℝ)) *
                (2 * (L : ℝ) * (3 * (n : ℝ) + 2) ^ L *
                  Real.exp (-1.17 * B + (cB / 10000) * (n : ℝ) + C₂ * (Real.log (n : ℝ)) ^ 2 +
                    s * lam * Real.log (1 / z) + p * lam)) := by
              rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm2
          _ ≤ Real.exp (z * lam) * (2 * (L : ℝ) * (3 * (n : ℝ) + 2) ^ L *
                Real.exp (-1.17 * B + (cB / 10000) * (n : ℝ) + C₂ * (Real.log (n : ℝ)) ^ 2 +
                  s * lam * Real.log (1 / z) + p * lam)) :=
              mul_le_mul_of_nonneg_right hSlong_sum_exp (by positivity)
          _ ≤ Real.exp (-(1 / 10000) * cB * (n : ℝ)) := by
              have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
              have hpos : 0 < Real.exp (z * lam) * (2 * (L : ℝ) * (3 * (n : ℝ) + 2) ^ L *
                Real.exp (-1.17 * B + (cB / 10000) * (n : ℝ) + C₂ * (Real.log (n : ℝ)) ^ 2 +
                  s * lam * Real.log (1 / z) + p * lam)) := by positivity
              rw [← Real.exp_log hpos]
              apply Real.exp_le_exp.mpr
              rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (by positivity), Real.log_exp,
                Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_exp,
                Real.log_mul (by positivity) (by positivity), Real.log_pow]
              have hlog2L : Real.log (2 * (L : ℝ)) ≤ 2 * (L : ℝ) :=
                le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
              have hlog3n : Real.log (3 * (n : ℝ) + 2) ≤ 3 * Real.log (n : ℝ) := by
                have h1 : 3 * (n : ℝ) + 2 ≤ (n : ℝ) ^ 3 := by
                  have : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
                  nlinarith [sq_nonneg ((n : ℝ) - 10)]
                calc Real.log (3 * (n : ℝ) + 2) ≤ Real.log ((n : ℝ) ^ 3) := Real.log_le_log (by positivity) h1
                  _ = 3 * Real.log (n : ℝ) := by rw [Real.log_pow]; push_cast; rfl
              have hc2_pos : 0 < 1 + s * Real.log (1 / z) := by dsimp [s]; nlinarith
              have hlam_b : lam * (1 + s * Real.log (1 / z)) - 117 / 100 * B ≤
                  (β * (1 + s * Real.log (1 / z)) - 117 / 100) * B := by
                have := mul_le_mul_of_nonneg_right hlam_le (le_of_lt hc2_pos); linarith
              have hsq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
              have hpoly_b : 2 * (L : ℝ) + (L : ℝ) * Real.log (3 * (n : ℝ) + 2) + C₂ * (Real.log (n : ℝ)) ^ 2 ≤
                  (3 * C₂ + 20 * C₁ + 50) * (Real.log (n : ℝ)) ^ 2 := by
                have hL1 : 2 * (L : ℝ) ≤ (2 * C₁ + 2) * (Real.log (n : ℝ)) ^ 2 := by nlinarith [hL_le, hsq]
                have hL2' : (L : ℝ) * Real.log (3 * (n : ℝ) + 2) ≤ (3 * C₁ + 3) * (Real.log (n : ℝ)) ^ 2 := by
                  have h1 : (L : ℝ) * Real.log (3 * (n : ℝ) + 2) ≤ (L : ℝ) * (3 * Real.log (n : ℝ)) :=
                    mul_le_mul_of_nonneg_left hlog3n (Nat.cast_nonneg _)
                  have h2 : (L : ℝ) * (3 * Real.log (n : ℝ)) ≤ ((C₁ + 1) * Real.log (n : ℝ)) * (3 * Real.log (n : ℝ)) :=
                    mul_le_mul_of_nonneg_right hL_le (by positivity)
                  linarith
                have hC_nn : 0 ≤ (2 * C₂ + 15 * C₁ + 45) * (Real.log (n : ℝ)) ^ 2 := by positivity
                linarith
              rw [hz_eq]
              have hE2B : (β * (1 + s * Real.log (1 / z)) - 117 / 100) * B ≤ (-2 / 1000) * B :=
                mul_le_mul_of_nonneg_right (le_of_lt hE2) (le_of_lt hB_pos)
              have hzp : z * lam + (-1.17 * B + (cB / 10000) * (n : ℝ) + C₂ * (Real.log (n : ℝ)) ^ 2 +
                    s * lam * Real.log (1 / z) + p * lam) =
                  (lam * (1 + s * Real.log (1 / z)) - 117 / 100 * B) + (cB / 10000) * (n : ℝ) + C₂ * (Real.log (n : ℝ)) ^ 2 := by
                rw [hz_eq]; ring
              linarith [hlam_b, hE2B, hpoly_b, hdom_le, hB_lb, hlog2L]
          _ < ε / 5 := hexp_lt
      -- Term 3 `< ε / 5`:
      have hT3 : ∑ j ∈ S_long, lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j *
          (z ^ j * Real.exp (s * lam * Real.log (1 / z)) *
            ((2 : ℝ) ^ j * (binReturnProb n (t n) L * binReturnProb n (t n) L / binReturnProb n (t n) j + a) *
              Real.exp (2 * p * lam))) < ε / 5 := by
        -- For every `j ∈ S_long`, `(2 z lam)^j / j! ≤ (2 z lam)^{j₁} / j₁! ≤ exp(s lam (1 + log(2 z / s)))`!
        have hj1_pos : 0 < j₁ := by
          have : (1 : ℝ) ≤ s * lam := by dsimp [s]; linarith
          exact Nat.floor_pos.mpr this
        have hj1_le_slam : (j₁ : ℝ) ≤ s * lam := Nat.floor_le (by positivity)
        have hslam_lt_2zlam : s * lam < 2 * z * lam := mul_lt_mul_of_pos_right hs_lt_2z (by linarith)
        have hstirling : (2 * z * lam) ^ j₁ / (j₁.factorial : ℝ) ≤
            Real.exp (s * lam * (1 + Real.log (2 * z / s))) := by
          have h := pow_div_factorial_le_exp_bound hj1_pos hj1_le_slam hslam_lt_2zlam
          have hrat : 2 * z * lam / (s * lam) = 2 * z / s :=
            mul_div_mul_right (2 * z) s (ne_of_gt (show 0 < lam by linarith))
          rwa [hrat] at h
        have hterm3 : ∀ j ∈ S_long,
            lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j *
              (z ^ j * Real.exp (s * lam * Real.log (1 / z)) *
                ((2 : ℝ) ^ j * (binReturnProb n (t n) L * binReturnProb n (t n) L / binReturnProb n (t n) j + a) *
                  Real.exp (2 * p * lam))) ≤
            2 * Real.exp (lam * (2 * p + s * (1 + Real.log (2 / s))) - 2 * B + 2 * C₂ * (Real.log (n : ℝ)) ^ 2) := by
          intro j hj
          have hjL : L ≤ j := by have := (mem_filter.mp hj).2; omega
          have hj_le_j1 : j ≤ j₁ := by have := mem_range.mp (mem_filter.mp hj).1; omega
          have hPj_pos : 0 < binReturnProb n (t n) j := lt_of_lt_of_le ha_pos ((binary_radial_monotonicity n (t n)).2.2 j)
          have hPL := hPL_all L le_rfl
          have hPj := hPL_all j hjL
          have hcomb : binReturnProb n (t n) j * (binReturnProb n (t n) L * binReturnProb n (t n) L / binReturnProb n (t n) j + a) ≤
              2 * Real.exp (-2 * B + 2 * C₂ * (Real.log (n : ℝ)) ^ 2) := by
            have heq : binReturnProb n (t n) j * (binReturnProb n (t n) L * binReturnProb n (t n) L / binReturnProb n (t n) j + a) =
                binReturnProb n (t n) L * binReturnProb n (t n) L + binReturnProb n (t n) j * a := by
              field_simp [ne_of_gt hPj_pos]
            rw [heq]
            have hPL_nn : 0 ≤ binReturnProb n (t n) L := le_trans (le_of_lt ha_pos) ((binary_radial_monotonicity n (t n)).2.2 L)
            have h1 : binReturnProb n (t n) L * binReturnProb n (t n) L ≤
                Real.exp (-2 * B + 2 * C₂ * (Real.log (n : ℝ)) ^ 2) := by
              refine (mul_le_mul hPL hPL hPL_nn (le_of_lt (Real.exp_pos _))).trans_eq ?_
              rw [← Real.exp_add]; congr 1; ring
            have h2 : binReturnProb n (t n) j * a ≤
                Real.exp (-2 * B + 2 * C₂ * (Real.log (n : ℝ)) ^ 2) := by
              rw [ha_eq]
              refine (mul_le_mul_of_nonneg_right hPj (le_of_lt (Real.exp_pos _))).trans ?_
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (Real.log (n : ℝ)), hC₂])
            linarith
          have hfac3 : lam ^ j / ((j + 1).factorial : ℝ) * z ^ j * (2 : ℝ) ^ j ≤
              Real.exp (s * lam * (1 + Real.log (2 * z / s))) := by
            have h1 : lam ^ j / ((j + 1).factorial : ℝ) * z ^ j * (2 : ℝ) ^ j ≤ (2 * z * lam) ^ j / (j.factorial : ℝ) := by
              rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_pow, ← mul_pow,
                show lam * z * 2 = 2 * z * lam by ring]
              exact div_le_div_of_nonneg_left (pow_nonneg (by positivity) j) (by exact_mod_cast Nat.factorial_pos j)
                (by exact_mod_cast Nat.factorial_le (by omega))
            have h2 := pow_div_factorial_mono_le (show 0 ≤ 2 * z * lam by positivity) hj_le_j1 (le_of_lt (lt_of_le_of_lt hj1_le_slam hslam_lt_2zlam))
            exact h1.trans (h2.trans hstirling)
          have hlog_cancel : s * lam * (1 + Real.log (2 * z / s)) + s * lam * Real.log (1 / z) =
              s * lam * (1 + Real.log (2 / s)) := by
            have h2s : 0 < (2 : ℝ) / s := by dsimp [s]; norm_num
            have h1 : Real.log (2 * z / s) + Real.log (1 / z) = Real.log (2 / s) := by
              rw [← Real.log_mul (by positivity) (by positivity)]
              congr 1; field_simp [ne_of_gt hz_pos, ne_of_gt (show 0 < s by dsimp [s]; norm_num)]
            nlinarith
          calc lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j *
                (z ^ j * Real.exp (s * lam * Real.log (1 / z)) *
                  ((2 : ℝ) ^ j * (binReturnProb n (t n) L * binReturnProb n (t n) L / binReturnProb n (t n) j + a) *
                    Real.exp (2 * p * lam)))
              = (lam ^ j / ((j + 1).factorial : ℝ) * z ^ j * (2 : ℝ) ^ j) *
                ((binReturnProb n (t n) j * (binReturnProb n (t n) L * binReturnProb n (t n) L / binReturnProb n (t n) j + a)) *
                  (Real.exp (s * lam * Real.log (1 / z)) * Real.exp (2 * p * lam))) := by ring
            _ ≤ Real.exp (s * lam * (1 + Real.log (2 * z / s))) *
                ((2 * Real.exp (-2 * B + 2 * C₂ * (Real.log (n : ℝ)) ^ 2)) *
                  (Real.exp (s * lam * Real.log (1 / z)) * Real.exp (2 * p * lam))) := by
                have hPL_nn : 0 ≤ binReturnProb n (t n) L := le_trans (le_of_lt ha_pos) ((binary_radial_monotonicity n (t n)).2.2 L)
                have hcomb_nn : 0 ≤ binReturnProb n (t n) j * (binReturnProb n (t n) L * binReturnProb n (t n) L / binReturnProb n (t n) j + a) :=
                  mul_nonneg (le_of_lt hPj_pos) (add_nonneg (div_nonneg (mul_nonneg hPL_nn hPL_nn) (le_of_lt hPj_pos)) (le_of_lt ha_pos))
                have hexp_nn : 0 ≤ Real.exp (s * lam * Real.log (1 / z)) * Real.exp (2 * p * lam) :=
                  mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
                exact mul_le_mul hfac3 (mul_le_mul_of_nonneg_right hcomb hexp_nn)
                  (mul_nonneg hcomb_nn hexp_nn) (le_of_lt (Real.exp_pos _))
            _ = 2 * Real.exp (lam * (2 * p + s * (1 + Real.log (2 / s))) - 2 * B + 2 * C₂ * (Real.log (n : ℝ)) ^ 2) := by
                have h1 : Real.exp (s * lam * (1 + Real.log (2 * z / s))) *
                    (2 * Real.exp (-2 * B + 2 * C₂ * (Real.log (n : ℝ)) ^ 2) *
                      (Real.exp (s * lam * Real.log (1 / z)) * Real.exp (2 * p * lam))) =
                    2 * Real.exp ((s * lam * (1 + Real.log (2 * z / s)) + s * lam * Real.log (1 / z)) +
                      2 * p * lam - 2 * B + 2 * C₂ * (Real.log (n : ℝ)) ^ 2) := by
                  calc Real.exp (s * lam * (1 + Real.log (2 * z / s))) *
                        (2 * Real.exp (-2 * B + 2 * C₂ * (Real.log (n : ℝ)) ^ 2) *
                          (Real.exp (s * lam * Real.log (1 / z)) * Real.exp (2 * p * lam)))
                      = 2 * (Real.exp (s * lam * (1 + Real.log (2 * z / s))) *
                          Real.exp (-2 * B + 2 * C₂ * (Real.log (n : ℝ)) ^ 2) *
                          Real.exp (s * lam * Real.log (1 / z)) * Real.exp (2 * p * lam)) := by ring
                    _ = 2 * Real.exp ((s * lam * (1 + Real.log (2 * z / s)) + s * lam * Real.log (1 / z)) +
                          2 * p * lam - 2 * B + 2 * C₂ * (Real.log (n : ℝ)) ^ 2) := by
                        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
                rw [h1, hlog_cancel]; congr 2; ring
        have hSlong_card : (S_long.card : ℝ) ≤ 3 * (n : ℝ) + 1 := by
          have h1 : S_long.card ≤ m n + 1 :=
            (Finset.card_filter_le _ _).trans (by rw [Finset.card_range]; exact Nat.add_le_add_right (min_le_left _ _) 1)
          have h2 : (S_long.card : ℝ) ≤ (m n : ℝ) + 1 := by exact_mod_cast h1
          linarith
        calc ∑ j ∈ S_long, _
            ≤ ∑ _j ∈ S_long, (2 * Real.exp (lam * (2 * p + s * (1 + Real.log (2 / s))) - 2 * B + 2 * C₂ * (Real.log (n : ℝ)) ^ 2)) :=
              Finset.sum_le_sum hterm3
          _ = (S_long.card : ℝ) * (2 * Real.exp (lam * (2 * p + s * (1 + Real.log (2 / s))) - 2 * B + 2 * C₂ * (Real.log (n : ℝ)) ^ 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (3 * (n : ℝ) + 1) * (2 * Real.exp (lam * (2 * p + s * (1 + Real.log (2 / s))) - 2 * B + 2 * C₂ * (Real.log (n : ℝ)) ^ 2)) :=
              mul_le_mul_of_nonneg_right hSlong_card (by positivity)
          _ ≤ Real.exp (-(1 / 10000) * cB * (n : ℝ)) := by
              have hpos : 0 < (3 * (n : ℝ) + 1) * (2 * Real.exp (lam * (2 * p + s * (1 + Real.log (2 / s))) - 2 * B + 2 * C₂ * (Real.log (n : ℝ)) ^ 2)) := by positivity
              rw [← Real.exp_log hpos]
              apply Real.exp_le_exp.mpr
              rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
              have hlog3n : Real.log (3 * (n : ℝ) + 1) ≤ 3 * Real.log (n : ℝ) := by
                have h1 : 3 * (n : ℝ) + 1 ≤ (n : ℝ) ^ 3 := by
                  have : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
                  nlinarith [sq_nonneg ((n : ℝ) - 10)]
                calc Real.log (3 * (n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 3) := Real.log_le_log (by positivity) h1
                  _ = 3 * Real.log (n : ℝ) := by rw [Real.log_pow]; push_cast; rfl
              have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
              have hc3_pos : 0 < 2 * p + s * (1 + Real.log (2 / s)) := by
                have : 0 < Real.log (2 / s) := Real.log_pos (by dsimp [s]; norm_num)
                dsimp [p, s]; nlinarith
              have hlam_b : lam * (2 * p + s * (1 + Real.log (2 / s))) - 2 * B ≤
                  (β * (2 * p + s * (1 + Real.log (2 / s))) - 2) * B := by
                have := mul_le_mul_of_nonneg_right hlam_le (le_of_lt hc3_pos); linarith
              have hE3B : (β * (2 * p + s * (1 + Real.log (2 / s))) - 2) * B ≤ (-2 / 1000) * B :=
                mul_le_mul_of_nonneg_right (le_of_lt hE3) (le_of_lt hB_pos)
              have hsq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
              have hsq1 : 1 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
              have hC_nn : 0 ≤ (C₂ + 20 * C₁ + 46) * (Real.log (n : ℝ)) ^ 2 := by positivity
              linarith [hE3B, hlam_b, hdom_le, hB_lb, hlog3n, hlog2, hsq, hsq1, hC_nn]
          _ < ε / 5 := hexp_lt
      -- Split `hLong_sum` into `hT1 + hT2 + hT3`!
      have hsplit3 : ∑ j ∈ S_long, lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j *
            (z ^ j * Real.exp (s * lam * Real.log (1 / z)) *
              (Real.exp (-p * lam + p * (2 : ℝ) ^ j * a) +
               (L : ℝ) * ((m n : ℝ) + 2) ^ L * (binReturnProb n (t n) 2 * binReturnProb n (t n) L / binReturnProb n (t n) j + a) *
                 Real.exp (p * lam) +
               (2 : ℝ) ^ j * (binReturnProb n (t n) L * binReturnProb n (t n) L / binReturnProb n (t n) j + a) *
                 Real.exp (2 * p * lam))) =
          (∑ j ∈ S_long, lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j *
            (z ^ j * Real.exp (s * lam * Real.log (1 / z)) * Real.exp (-p * lam + p * (2 : ℝ) ^ j * a))) +
          (∑ j ∈ S_long, lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j *
            (z ^ j * Real.exp (s * lam * Real.log (1 / z)) *
              ((L : ℝ) * ((m n : ℝ) + 2) ^ L * (binReturnProb n (t n) 2 * binReturnProb n (t n) L / binReturnProb n (t n) j + a) *
                Real.exp (p * lam)))) +
          (∑ j ∈ S_long, lam ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j *
            (z ^ j * Real.exp (s * lam * Real.log (1 / z)) *
              ((2 : ℝ) ^ j * (binReturnProb n (t n) L * binReturnProb n (t n) L / binReturnProb n (t n) j + a) *
                Real.exp (2 * p * lam)))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith [hLong_sum, hsplit3, hT1, hT2, hT3]
    -- Combine `EvBig`, `EvShort`, `EvLong`: `< ε / 5 + ε / 5 + 3 * (ε / 5) = ε`!
    have hcard_tot : ((Finset.univ.filter (fun G : BinGen (m n) n =>
          ¬ LinearIndependent (ZMod 2) (fun x : ↥(binHits (t n) G) => x.1))).card : ℝ) ≤
        (EvBig.card : ℝ) + (EvShort.card : ℝ) + (EvLong.card : ℝ) := by
      have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      have h2 := h1.trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      exact_mod_cast h2
    have hdiv_le : ((Finset.univ.filter (fun G : BinGen (m n) n =>
          ¬ LinearIndependent (ZMod 2) (fun x : ↥(binHits (t n) G) => x.1))).card : ℝ) /
        (Fintype.card (BinGen (m n) n) : ℝ) ≤
        (EvBig.card : ℝ) / (Fintype.card (BinGen (m n) n) : ℝ) +
        (EvShort.card : ℝ) / (Fintype.card (BinGen (m n) n) : ℝ) +
        (EvLong.card : ℝ) / (Fintype.card (BinGen (m n) n) : ℝ) := by
      have := div_le_div_of_nonneg_right hcard_tot (le_of_lt htot_pos)
      linarith [add_div (EvBig.card : ℝ) (EvShort.card : ℝ) (Fintype.card (BinGen (m n) n) : ℝ),
        add_div ((EvBig.card : ℝ) + (EvShort.card : ℝ)) (EvLong.card : ℝ) (Fintype.card (BinGen (m n) n) : ℝ)]
    linarith

/-- **Theorem 2 (`thm:planted-circuit`), Part 2 (`eq:054-bound`):**
If `t_n / n → δ ∈ [0.1, 1/2)`, then for all sufficiently large `n` and every integer `k ≥ 1`
satisfying `2^k ≤ 0.54 * B_n * 2^n / V_2(n, t_n)`, there exists a binary linear `[n, k, t_n + 1]_2`
code. -/
theorem planted_circuit_code_exists (t : ℕ → ℕ) (δ : ℝ)
    (hδ0 : 1 / 10 ≤ δ) (hδ1 : δ < 1 / 2)
    (ht : Tendsto (fun n : ℕ => (t n : ℝ) / (n : ℝ)) atTop (nhds δ)) :
    ∀ᶠ n : ℕ in atTop,
      let a : ℝ := ((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n
      let B : ℝ := -Real.log a
      ∀ k : ℕ, 1 ≤ k →
        (2 : ℝ) ^ k ≤ (27 / 50 : ℝ) * B * ((2 : ℝ) ^ n / ((hammingBall (ZMod 2) n (t n)).card : ℝ)) →
        ∃ W : Submodule (ZMod 2) (Fin n → ZMod 2),
          Module.finrank (ZMod 2) ↥W = k ∧
          ∀ y ∈ W, y ≠ 0 → t n < hammingWt y := by
  -- For each `n`, let `kmax n` be the largest `k` satisfying `2^k ≤ 0.54 * B * 2^n / |K|`, and set `m n = kmax n + 1`!
  -- Wait: if there is ANY `k` satisfying the inequality, then `k ≤ kmax n`, and a `kmax n`-dim subspace
  -- contains a `k`-dim subspace! Even simpler: apply `planted_circuit_indep_whp` to `m n = kmax n + 1`
  -- where `kmax n = Nat.floor (Real.logb 2 (0.54 * B * 2^n / |K|))`!
  let kmax : ℕ → ℕ := fun n =>
    let a : ℝ := ((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n
    let B : ℝ := -Real.log a
    Nat.floor (Real.log ((27 / 50 : ℝ) * B / a) / Real.log 2)
  have hlam : ∀ᶠ n : ℕ in atTop,
      let a : ℝ := ((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n
      let B : ℝ := -Real.log a
      ((2 : ℝ) ^ (kmax n + 1) - 1) * a ≤ (27 / 25 : ℝ) * B := by
    -- Eventually `B ≥ 2`, so `27 / 50 * B / a ≥ 1` and `2^{kmax n} ≤ (27/50) * B / a`!
    have hgap : 0 < Real.log 2 - binEntNat δ := by
      have h1 : binKLNat δ (1 / 2) = Real.log 2 - binEntNat δ := by
        have hlog2 : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
        have hδne : δ ≠ 0 := ne_of_gt (by linarith)
        have h1δne : 1 - δ ≠ 0 := ne_of_gt (by linarith)
        unfold binKLNat binEntNat
        rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
          Real.log_div hδne (by norm_num),
          Real.log_div h1δne (by norm_num), hlog2]
        ring
      rw [← h1]
      have hkl : 2 * (δ - 1 / 2) ^ 2 ≤ binKLNat δ (1 / 2) :=
        binKLNat_ge_two_sq (by linarith) (by linarith) (by norm_num) (by norm_num)
      have hsq : 0 < 2 * (δ - 1 / 2) ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero (by linarith))
      linarith
    let c₀ : ℝ := (Real.log 2 - binEntNat δ) / 2
    have hc₀ : 0 < c₀ := by dsimp [c₀]; linarith
    have hH_cont : ContinuousAt binEntNat δ := by
      unfold binEntNat
      exact (continuousAt_id.neg.mul (Real.continuousAt_log (by linarith))).sub
        ((continuousAt_const.sub continuousAt_id).mul
          ((continuousAt_const.sub continuousAt_id).log (show (1 : ℝ) - δ ≠ 0 by linarith)))
    have hH_ev := (hH_cont.tendsto.comp ht).eventually (gt_mem_nhds (show binEntNat δ < Real.log 2 - c₀ by dsimp [c₀]; linarith))
    have hht := ht.eventually (Ioo_mem_nhds (by linarith : (0 : ℝ) < δ) hδ1)
    have hN2 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ c₀ * (n : ℝ) :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc₀).eventually (Filter.eventually_ge_atTop (2 : ℝ))
    filter_upwards [hht, hH_ev, hN2, eventually_ge_atTop 2] with n htn hH hc2 hn2
    intro a B
    have ha_pos : 0 < a := by
      dsimp [a]; have : 0 < (hammingBall (ZMod 2) n (t n)).card := card_hammingBall_pos n (t n); positivity
    have hK_pos : (0 : ℝ) < ((hammingBall (ZMod 2) n (t n)).card : ℝ) := by
      exact_mod_cast card_hammingBall_pos (F := ZMod 2) n (t n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have ht0 : 0 < t n := by
      by_contra h0; push_neg at h0; have : t n = 0 := by omega
      rw [this] at htn; simp at htn
    have ht2 : 2 * t n < n := by
      have h2 := htn.2; rw [div_lt_iff₀ hn_pos] at h2
      exact_mod_cast (show (2 : ℝ) * (t n : ℝ) < (n : ℝ) by linarith)
    have hK_ub := card_binHammingBall_le_exp_ent n (t n) ht0 (by omega)
    have hB_ge2 : 2 ≤ B := by
      have hlogK : Real.log ((hammingBall (ZMod 2) n (t n)).card : ℝ) ≤ (n : ℝ) * binEntNat ((t n : ℝ) / (n : ℝ)) := by
        have := Real.log_le_log hK_pos hK_ub; rwa [Real.log_exp] at this
      have ha_log : Real.log a = Real.log ((hammingBall (ZMod 2) n (t n)).card : ℝ) - (n : ℝ) * Real.log 2 := by
        dsimp [a]; rw [Real.log_div (ne_of_gt hK_pos) (by positivity), Real.log_pow]
      have hH' : binEntNat ((t n : ℝ) / (n : ℝ)) < Real.log 2 - c₀ := hH
      dsimp [B]; rw [ha_log]; nlinarith
    have ha_le1 : a ≤ 1 := by
      dsimp [a]; rw [div_le_one (by positivity)]
      have hle : (hammingBall (ZMod 2) n (t n)).card ≤ Fintype.card (Fin n → ZMod 2) := Finset.card_le_univ _
      rw [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hle; exact_mod_cast hle
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hval : 1 ≤ (27 / 50 : ℝ) * B / a := by rw [le_div_iff₀ ha_pos]; linarith
    have hlog_nn : 0 ≤ Real.log ((27 / 50 : ℝ) * B / a) / Real.log 2 :=
      div_nonneg (Real.log_nonneg hval) (le_of_lt hlog2_pos)
    have hpow : (2 : ℝ) ^ (kmax n) ≤ (27 / 50 : ℝ) * B / a := by
      have hle : (kmax n : ℝ) ≤ Real.log ((27 / 50 : ℝ) * B / a) / Real.log 2 := Nat.floor_le hlog_nn
      have hmul_le : (kmax n : ℝ) * Real.log 2 ≤ Real.log ((27 / 50 : ℝ) * B / a) := (le_div_iff₀ hlog2_pos).mp hle
      calc (2 : ℝ) ^ (kmax n) = Real.exp ((kmax n : ℝ) * Real.log 2) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
        _ ≤ Real.exp (Real.log ((27 / 50 : ℝ) * B / a)) := Real.exp_le_exp.mpr hmul_le
        _ = (27 / 50 : ℝ) * B / a := Real.exp_log (by positivity)
    rw [pow_succ]
    have hmul := mul_le_mul_of_nonneg_right hpow (le_of_lt ha_pos)
    rw [div_mul_cancel₀ _ (ne_of_gt ha_pos)] at hmul
    linarith
  have hwhp := planted_circuit_indep_whp t (fun n => kmax n + 1) δ hδ0 hδ1 ht hlam
  have hpos_ev := hwhp.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hpos_ev] with n hn
  intro a B k hk1 hk_bound
  have hcard_pos : 0 < (Finset.univ.filter (fun G : BinGen (kmax n + 1) n =>
      LinearIndependent (ZMod 2) (fun x : ↥(binHits (t n) G) => x.1))).card := by
    have htot_pos : (0 : ℝ) < (Fintype.card (BinGen (kmax n + 1) n) : ℝ) := by exact_mod_cast Fintype.card_pos
    have h1 : (0 : ℝ) < ((Finset.univ.filter (fun G : BinGen (kmax n + 1) n =>
        LinearIndependent (ZMod 2) (fun x : ↥(binHits (t n) G) => x.1))).card : ℝ) :=
      (div_pos_iff_of_pos_right htot_pos).mp hn
    exact_mod_cast h1
  obtain ⟨G, hG⟩ := Finset.card_pos.mp hcard_pos
  obtain ⟨W_max, hW_dim, hW_dist⟩ := exists_linear_code_of_hits_indep G (mem_filter.mp hG).2
  -- Show `k ≤ kmax n` from `hk_bound`, then extract a `k`-dimensional submodule `W ≤ W_max`!
  have hk_le : k ≤ kmax n := by
    have ha_pos : 0 < a := by
      dsimp [a]; have : 0 < (hammingBall (ZMod 2) n (t n)).card := card_hammingBall_pos n (t n); positivity
    have hrhs : (27 / 50 : ℝ) * B * ((2 : ℝ) ^ n / ((hammingBall (ZMod 2) n (t n)).card : ℝ)) =
        (27 / 50 : ℝ) * B / a := by
      dsimp [a]; rw [div_div_eq_mul_div, mul_div_assoc]
    rw [hrhs] at hk_bound
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_le : (k : ℝ) ≤ Real.log ((27 / 50 : ℝ) * B / a) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hk_bound
      rwa [Real.log_pow] at h1
    exact Nat.le_floor hlog_le
  -- Extract a `k`-dimensional submodule `W ≤ W_max` via `Module.finBasis`!
  let b := Module.finBasis (ZMod 2) ↥W_max
  let S : Finset (Fin (Module.finrank (ZMod 2) ↥W_max)) := Finset.univ.filter (fun i => i.1 < k)
  have hScard : S.card = k := by
    have hbij : S.card = (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun i hi => ⟨i.1, (mem_filter.mp hi).2⟩)
        (fun _ _ => mem_univ _)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, j.2⟩, rfl⟩)
    simpa using hbij
  let W : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    Submodule.span (ZMod 2) ((fun i : ↥S => (b i.1).1) '' Set.univ)
  have hW_sub : W ≤ W_max := Submodule.span_le.mpr (by rintro _ ⟨i, _, rfl⟩; exact (b i.1).2)
  have hW_ind : LinearIndependent (ZMod 2) (fun i : ↥S => (b i.1).1) := by
    have h1 : LinearIndependent (ZMod 2) (fun i : ↥S => b i.1) :=
      b.linearIndependent.comp (fun i : ↥S => i.1) Subtype.val_injective
    exact h1.map' W_max.subtype W_max.ker_subtype
  refine ⟨W, ?_, fun y hy hy0 => hW_dist y (hW_sub hy) hy0⟩
  have hrange : ((fun i : ↥S => (b i.1).1) '' Set.univ) = Set.range (fun i : ↥S => (b i.1).1) := Set.image_univ
  rw [show W = Submodule.span (ZMod 2) (Set.range (fun i : ↥S => (b i.1).1)) by dsimp [W]; rw [hrange],
    finrank_span_eq_card hW_ind, Fintype.card_coe, hScard]

end PlantedCircuitMain

end InfoTheory.PaperProofs.GilbertVarshamovStoppedSieve
