import InfoTheory.PaperProofs.LrcAvailabilityBipartiteMooreSupport.Hall
import InfoTheory.PaperProofs.LrcAvailabilityBipartiteMooreSupport.Mds
import InfoTheory.PaperProofs.LrcAvailabilityBipartiteMooreSupport.Moore
import InfoTheory.PaperProofs.LrcAvailabilityBipartiteMooreSupport.Switching

/-! Theorem 2(b), `K_{r+1,r+1}`, and Theorem 3, biregular switching. -/

open Finset Module

namespace InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore

open scoped Classical

/-- Lemma 1 with its conclusion on `d_max`. -/
theorem dMax_of_system {n m k r t : ℕ} (A : Fin m → Finset (Fin n)) (hr : 2 ≤ r) (ht : 2 ≤ t)
    (hk : 2 ≤ k) (hm : m + k ≤ n) (hA : ∀ c, (A c).card ≤ r + 1)
    (hdeg : ∀ v, t ≤ deg A v) (h4 : ∀ c c', c ≠ c' → (A c ∩ A c').card ≤ 1)
    (hs : ∀ U : Finset (Fin m), U.Nonempty → U.card < jPar k r → U.card ≤ (nbhd A U).card)
    (hl : ∀ U : Finset (Fin m), U.Nonempty → jPar k r ≤ U.card →
      U.card + k ≤ (nbhd A U).card) :
    IsGreatest (distSet n k r t) (dMax n k r t) ∧ (dMax n k r t : ℤ) = boundD n k r := by
  obtain ⟨Q, hQ⟩ := hall_completion A hr ht hk (Fintype.card_fin n) (by simpa using hm) hA hdeg
    (fun c c' h => by convert h4 c c' h) hs hl
  obtain ⟨p, hpQ, hp⟩ := Nat.exists_infinite_primes (Q + 1)
  have := Fact.mk hp
  obtain ⟨H, -, -, h1, h2, h3⟩ := hQ (ZMod p) (by rw [Nat.card_eq_fintype_card, ZMod.card]; omega)
  have h0 : 0 < finrank (ZMod p) (kernelCode H) := by omega
  have hc := converse hr (h2.twoChecks ht) h1 hk
  have hcn : Fintype.card (Fin n) = n := Fintype.card_fin n
  -- the distance is positive, so the truncated subtraction is exact
  obtain ⟨c, -, c0, cw⟩ := exists_minDist h0
  have hpos : 0 < minDist (kernelCode H) := by
    rw [← cw, Finset.card_pos, Finset.nonempty_iff_ne_empty]
    exact fun e => c0 ((supp_eq_empty c).mp e)
  exact dMax_eq hr ht hk ⟨ZMod p, inferInstance, inferInstance, _, h1, h2, rfl⟩ (by omega)

/-! ### The code of `K_{3,3}` -/

/-- Binary `3 × 3` arrays with zero row and column sums: the cycle space of `K_{3,3}`. -/
def k33Code (F : Type*) [Field F] : Submodule F (Fin 3 × Fin 3 → F) where
  carrier := {x | (∀ a, ∑ b, x (a, b) = 0) ∧ ∀ b, ∑ a, x (a, b) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun a => by simp [Finset.sum_add_distrib, h1, h3],
      fun b => by simp [Finset.sum_add_distrib, h2, h4]⟩
  smul_mem' := by
    rintro s x ⟨h1, h2⟩
    exact ⟨fun a => by simp [← Finset.mul_sum, h1], fun b => by simp [← Finset.mul_sum, h2]⟩

theorem k33_spec (F : Type*) [Field F] : 4 ≤ finrank F (k33Code F) ∧
    HasAvailability (k33Code F) 2 2 ∧ ∀ x ∈ k33Code F, x ≠ 0 → 4 ≤ (supp x).card := by
  refine ⟨?_, ?_, ?_⟩
  · let g : Fin 3 → Fin 3 → (Fin 4 → F) → F := fun a b y =>
      (![![y 0, y 1, -y 0 - y 1], ![y 2, y 3, -y 2 - y 3],
        ![-y 0 - y 2, -y 1 - y 3, y 0 + y 1 + y 2 + y 3]] : Fin 3 → Fin 3 → F) a b
    let Φ : (Fin 4 → F) →ₗ[F] (Fin 3 × Fin 3 → F) :=
      { toFun := fun y p => g p.1 p.2 y
        map_add' := fun x y => by
          ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [g] <;> ring
        map_smul' := fun s x => by
          ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [g] <;> ring }
    have hinj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      have h0 := congrFun hy (0, 0)
      have h1 := congrFun hy (0, 1)
      have h2 := congrFun hy (1, 0)
      have h3 := congrFun hy (1, 1)
      simp [Φ, g] at h0 h1 h2 h3
      ext c; fin_cases c <;> simp [h0, h1, h2, h3]
    have hle : LinearMap.range Φ ≤ k33Code F := by
      rintro _ ⟨y, rfl⟩
      refine ⟨fun a => ?_, fun b => ?_⟩
      · fin_cases a <;> simp [Φ, g, Fin.sum_univ_three] <;> ring
      · fin_cases b <;> simp [Φ, g, Fin.sum_univ_three] <;> ring
    have := Submodule.finrank_mono hle
    rwa [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin] at this
  · rintro ⟨a, b⟩
    refine ⟨![(univ.erase b).image (fun b' => (a, b')), (univ.erase a).image (fun a' => (a', b))],
      fun s => ?_, fun s s' h => ?_⟩
    · fin_cases s
      · refine ⟨Finset.card_image_le.trans (by simp), recoverable_of_determined (by simp)
          fun x hx hz => ?_⟩
        have h1 := hx.1 a
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), Finset.sum_eq_zero (s := univ.erase b)
          fun b' hb' => hz _ (Finset.mem_image_of_mem _ hb')] at h1
        simpa using h1
      · refine ⟨Finset.card_image_le.trans (by simp), recoverable_of_determined (by simp)
          fun x hx hz => ?_⟩
        have h1 := hx.2 b
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Finset.sum_eq_zero (s := univ.erase a)
          fun a' ha' => hz _ (Finset.mem_image_of_mem _ ha')] at h1
        simpa using h1
    · have hd : Disjoint ((univ.erase b).image (fun b' => (a, b')))
          ((univ.erase a).image (fun a' => (a', b))) := by
        rw [Finset.disjoint_left]
        intro p hp hp'
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hp hp'
        obtain ⟨b', hb', rfl⟩ := hp
        obtain ⟨a', ha', h'⟩ := hp'
        exact ha' (Prod.ext_iff.mp h').1
      fin_cases s <;> fin_cases s'
      · exact absurd rfl h
      · exact hd
      · exact hd.symm
      · exact absurd rfl h
  · intro x hx hx0
    have hrow : ∀ a b, x (a, b) ≠ 0 → ∃ b', b' ≠ b ∧ x (a, b') ≠ 0 := by
      intro a b h
      by_contra hn
      push Not at hn
      have h1 := hx.1 a
      rw [Finset.sum_eq_single b (fun b' _ hb => hn b' hb) (by simp)] at h1
      exact h h1
    have hcol : ∀ a b, x (a, b) ≠ 0 → ∃ a', a' ≠ a ∧ x (a', b) ≠ 0 := by
      intro a b h
      by_contra hn
      push Not at hn
      have h1 := hx.2 b
      rw [Finset.sum_eq_single a (fun a' _ ha => hn a' ha) (by simp)] at h1
      exact h h1
    obtain ⟨⟨a, b⟩, h1⟩ : ∃ p, x p ≠ 0 := by
      by_contra h; push Not at h; exact hx0 (funext h)
    obtain ⟨b', hb', h2⟩ := hrow a b h1
    obtain ⟨a', ha', h3⟩ := hcol a b h1
    obtain ⟨a'', ha'', h4⟩ := hcol a b' h2
    have hsub : ({(a, b), (a, b'), (a', b), (a'', b')} : Finset (Fin 3 × Fin 3)) ⊆ supp x := by
      intro p hp
      rcases (by simpa using hp : p = (a, b) ∨ p = (a, b') ∨ p = (a', b) ∨ p = (a'', b')) with
        rfl | rfl | rfl | rfl <;> simpa
    refine le_trans (le_of_eq ?_) (Finset.card_le_card hsub)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · simp [hb'.symm]
    · simp [ha'.symm, ha''.symm]
    · simp [hb'.symm, ha'.symm]

/-- A code with a subcode of every smaller dimension. -/
theorem exists_subcode {F ι : Type*} [Field F] [Fintype ι] (C : Submodule F (ι → F)) {k : ℕ}
    (hk : k ≤ finrank F C) : ∃ D ≤ C, finrank F D = k := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hk
  have hg := hf.map' C.subtype C.ker_subtype
  refine ⟨Submodule.span F (Set.range (C.subtype ∘ f)), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (f i).2
  · rw [finrank_span_eq_card hg, Fintype.card_fin]

/-- Vertex stars of `K_{r+1,r+1}`, as sets of edges. -/
def star (r : ℕ) : Fin (r + 1) ⊕ Fin (r + 1) → Finset (Fin (r + 1) × Fin (r + 1)) :=
  Sum.elim (fun a => univ.filter (fun p => p.1 = a)) (fun b => univ.filter (fun p => p.2 = b))

theorem star_count {r a b : ℕ} (hr : 3 ≤ r) (ha : a ≤ r + 1) (hb : b ≤ r + 1) (hab : 3 ≤ a + b) :
    a + b + (3 * r - 2) + (r + 1 - a) * (r + 1 - b) ≤ (r + 1) * (r + 1) := by
  obtain ⟨a', ha'⟩ : ∃ a', r + 1 = a + a' := ⟨r + 1 - a, by omega⟩
  obtain ⟨b', hb'⟩ : ∃ b', r + 1 = b + b' := ⟨r + 1 - b, by omega⟩
  rw [show r + 1 - a = a' by omega, show r + 1 - b = b' by omega]
  suffices (a : ℤ) + b + (3 * r - 2) + a' * b' ≤ (r + 1) * (r + 1) by
    have h : ((3 * r - 2 : ℕ) : ℤ) = 3 * r - 2 := by omega
    exact_mod_cast (by push_cast [h]; linarith :
      ((a + b + (3 * r - 2 : ℕ) + a' * b' : ℕ) : ℤ) ≤ ((r + 1) * (r + 1) : ℕ))
  have ea : (a' : ℤ) = r + 1 - a := by omega
  have eb : (b' : ℤ) = r + 1 - b := by omega
  rw [ea, eb]
  have hr' : (3 : ℤ) ≤ r := by exact_mod_cast hr
  have hb1 : (b : ℤ) ≤ r + 1 := by exact_mod_cast hb
  have hb0 : (0 : ℤ) ≤ b := by positivity
  -- `(a + b) r - a b ≥ 3 r - 2`
  suffices 3 * (r : ℤ) - 2 ≤ (a + b) * r - a * b by nlinarith
  rcases Nat.lt_or_ge a 3 with h | h
  · interval_cases a
    · have : (3 : ℤ) ≤ b := by omega
      push_cast; nlinarith
    · have : (2 : ℤ) ≤ b := by omega
      push_cast; nlinarith
    · have : (1 : ℤ) ≤ b := by omega
      push_cast; nlinarith
  · have h3 : (3 : ℤ) ≤ a := by exact_mod_cast h
    rcases Nat.lt_or_ge r a with h' | h'
    · have : (a : ℤ) = r + 1 := by omega
      rw [this]; nlinarith
    · have : (a : ℤ) ≤ r := by exact_mod_cast h'
      nlinarith [mul_nonneg hb0 (sub_nonneg.mpr this)]

/-- Theorem 2(b): `d_max((r+1)², 3r-2, r, 2) = r² - r + 2 = D = d_TBF`, and
`(r+1)² = B*(r, 2, 3)`. -/
theorem kpart_tight {r : ℕ} (hr : 2 ≤ r) :
    Bstar r 2 3 = (r + 1) ^ 2 ∧
    IsGreatest (distSet ((r + 1) ^ 2) (3 * r - 2) r 2) (dMax ((r + 1) ^ 2) (3 * r - 2) r 2) ∧
    dMax ((r + 1) ^ 2) (3 * r - 2) r 2 = r ^ 2 - r + 2 ∧
    (dMax ((r + 1) ^ 2) (3 * r - 2) r 2 : ℤ) = boundD ((r + 1) ^ 2) (3 * r - 2) r ∧
    boundD ((r + 1) ^ 2) (3 * r - 2) r = boundTBF ((r + 1) ^ 2) (3 * r - 2) r 2 := by
  have hj : jPar (3 * r - 2) r = 3 := by
    have := jPar_crit (r := r) (j := 3) hr
    rwa [show 1 + 3 * (r - 1) = 3 * r - 2 by omega] at this
  have hB : Bstar r 2 3 = (r + 1) ^ 2 := by
    simp [Bstar, Finset.sum_range_succ]; ring
  have hT : boundD ((r + 1) ^ 2) (3 * r - 2) r = boundTBF ((r + 1) ^ 2) (3 * r - 2) r 2 := by
    rw [boundD_eq_TBF_iff _ 2 hr (by omega), hj]; omega
  have hmain : IsGreatest (distSet ((r + 1) ^ 2) (3 * r - 2) r 2)
      (dMax ((r + 1) ^ 2) (3 * r - 2) r 2) ∧
      (dMax ((r + 1) ^ 2) (3 * r - 2) r 2 : ℤ) = boundD ((r + 1) ^ 2) (3 * r - 2) r := by
    rcases Nat.lt_or_ge r 3 with h | h
    · obtain rfl : r = 2 := by omega
      have := Fact.mk Nat.prime_two
      obtain ⟨h1, h2, h3⟩ := k33_spec (ZMod 2)
      obtain ⟨C, hC, hCk⟩ := exists_subcode _ h1
      have hCa := h2.mono hC
      have hd : 4 ≤ minDist C := le_minDist (by omega) fun x hx h0 => h3 x (hC hx) h0
      have hup := converse le_rfl (hCa.twoChecks le_rfl) hCk (by norm_num)
      have hj' : jPar 4 2 = 3 := hj
      rw [hj'] at hup
      simp only [Fintype.card_prod, Fintype.card_fin] at hup
      refine dMax_eq le_rfl le_rfl (by norm_num) (d := minDist C)
        (mem_distSet (by simp) C hCk hCa rfl) ?_
      rw [hj]; norm_num; omega
    · let e : Fin (2 * (r + 1)) ≃ Fin (r + 1) ⊕ Fin (r + 1) :=
        (finCongr (by ring)).trans finSumFinEquiv.symm
      let g : Fin (r + 1) × Fin (r + 1) ≃ Fin ((r + 1) ^ 2) :=
        finProdFinEquiv.trans (finCongr (by ring))
      let A : Fin (2 * (r + 1)) → Finset (Fin ((r + 1) ^ 2)) := fun c =>
        (star r (e c)).map g.toEmbedding
      have hsq : (r + 1) ^ 2 = (r + 1) * (r + 1) := sq _
      have hmem : ∀ c v, v ∈ A c ↔ g.symm v ∈ star r (e c) := fun c v => by
        simp only [A, Finset.mem_map_equiv]
      have hcard : ∀ s, (star r s).card = r + 1 := by
        rintro (a | b)
        · have : star r (Sum.inl a) = ({a} : Finset (Fin (r + 1))) ×ˢ univ := by
            ext p; rw [Finset.mem_product]; simp [star]
          rw [this, Finset.card_product]; simp
        · have : star r (Sum.inr b) = univ ×ˢ ({b} : Finset (Fin (r + 1))) := by
            ext p; rw [Finset.mem_product]; simp [star]
          rw [this, Finset.card_product]; simp
      -- neighbourhoods
      have hnb : ∀ U : Finset (Fin (2 * (r + 1))), ∃ a b, a ≤ r + 1 ∧ b ≤ r + 1 ∧
          U.card = a + b ∧ (nbhd A U).card + (r + 1 - a) * (r + 1 - b) = (r + 1) * (r + 1) := by
        intro U
        let X : Finset (Fin (r + 1)) := univ.filter (fun a => e.symm (Sum.inl a) ∈ U)
        let Y : Finset (Fin (r + 1)) := univ.filter (fun b => e.symm (Sum.inr b) ∈ U)
        refine ⟨X.card, Y.card, by simpa using Finset.card_le_univ X,
          by simpa using Finset.card_le_univ Y, ?_, ?_⟩
        · have h1 : U.map e.toEmbedding = X.disjSum Y := by
            ext s
            rw [Finset.mem_map_equiv]
            rcases s with a | b <;> simp [X, Y]
          rw [← Finset.card_map e.toEmbedding, h1, Finset.card_disjSum]
        · have h1 : (univ \ nbhd A U).map g.symm.toEmbedding = (univ \ X) ×ˢ (univ \ Y) := by
            ext ⟨a, b⟩
            rw [Finset.mem_map_equiv, Finset.mem_sdiff, mem_nbhd, Finset.mem_product,
              Finset.mem_sdiff, Finset.mem_sdiff]
            simp only [Finset.mem_univ, true_and, hmem, Equiv.symm_symm, Equiv.symm_apply_apply, X,
              Y, Finset.mem_filter]
            constructor
            · intro h
              exact ⟨fun h' => h ⟨_, h', by simp [star]⟩, fun h' => h ⟨_, h', by simp [star]⟩⟩
            · rintro ⟨h1, h2⟩ ⟨c, hc, h3⟩
              rcases hs : e c with a' | b'
              · rw [hs] at h3
                have : a = a' := by simpa [star] using h3
                rw [this, ← hs, Equiv.symm_apply_apply] at h1
                exact h1 hc
              · rw [hs] at h3
                have : b = b' := by simpa [star] using h3
                rw [this, ← hs, Equiv.symm_apply_apply] at h2
                exact h2 hc
          have h2 := congrArg Finset.card h1
          rw [Finset.card_map, Finset.card_product, Finset.card_sdiff_of_subset
            (Finset.subset_univ _), Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_sdiff_of_subset (Finset.subset_univ _)] at h2
          simp only [Finset.card_univ, Fintype.card_fin] at h2
          have h3 := Finset.card_le_univ (nbhd A U)
          rw [Fintype.card_fin] at h3
          rw [← h2, ← hsq]; omega
      refine dMax_of_system A hr le_rfl (by omega) ?_ (fun c => ?_) (fun v => ?_)
        (fun c c' hcc => ?_) (fun U hU hUj => ?_) (fun U hU hUj => ?_)
      · rw [hsq]
        have : 2 * (r + 1) + (3 * r - 2) = 5 * r := by omega
        rw [this]; nlinarith
      · rw [Finset.card_map, hcard]
      · have : ({e.symm (Sum.inl (g.symm v).1), e.symm (Sum.inr (g.symm v).2)} :
            Finset (Fin (2 * (r + 1)))) ⊆ univ.filter (fun c => v ∈ A c) := by
          intro c hc
          rcases (by simpa using hc : c = _ ∨ c = _) with rfl | rfl <;> simp [hmem, star]
        have := Finset.card_le_card this
        rw [Finset.card_pair (by simp)] at this
        unfold deg; convert this
      · refine Finset.card_le_one.mpr fun v hv v' hv' => ?_
        rw [Finset.mem_inter, hmem, hmem] at hv hv'
        have hne : e c ≠ e c' := fun h => hcc (e.injective h)
        apply g.symm.injective
        rcases h1 : e c with a | b <;> rcases h2 : e c' with a' | b' <;>
          rw [h1, h2] at hv hv' hne <;> simp [star] at hv hv' hne
        · exact absurd (hv.1.symm.trans hv.2) hne
        · exact Prod.ext (hv.1.trans hv'.1.symm) (hv.2.trans hv'.2.symm)
        · exact Prod.ext (hv.2.trans hv'.2.symm) (hv.1.trans hv'.1.symm)
        · exact absurd (hv.1.symm.trans hv.2) hne
      · rw [hj] at hUj
        obtain ⟨c, hc⟩ := hU
        have h0 : (A c).card = r + 1 := by rw [Finset.card_map, hcard]
        have h1 := Finset.card_le_card (s := A c) (t := nbhd A U)
          fun v hv => (mem_nbhd A).mpr ⟨c, hc, hv⟩
        omega
      · rw [hj] at hUj
        obtain ⟨a, b, ha, hb, hab, h1⟩ := hnb U
        have := star_count h ha hb (by omega)
        omega
  refine ⟨hB, hmain.1, ?_, hmain.2, hT⟩
  have h1 := hmain.2
  unfold boundD at h1
  rw [hj] at h1
  have h2 : r ≤ r ^ 2 := by nlinarith
  have h3 : ((3 * r - 2 : ℕ) : ℤ) = 3 * r - 2 := by omega
  have h4 : ((r ^ 2 - r + 2 : ℕ) : ℤ) = (r : ℤ) ^ 2 - r + 2 := by push_cast [h2]; ring
  have : (dMax ((r + 1) ^ 2) (3 * r - 2) r 2 : ℤ) = ((r ^ 2 - r + 2 : ℕ) : ℤ) := by
    rw [h1, h4, h3]; push_cast; ring
  exact_mod_cast this

/-! ### Theorem 3 -/

/-- The minimal-violator check count `U_min(r, h)`. -/
def Umin (r h : ℕ) : ℕ :=
  if h % 2 = 0 then 1 + (r + 1) * ((r ^ (h / 2) - 1) / (r - 1))
  else 2 * ((r ^ (h / 2 + 1) - 1) / (r - 1))

/-- A system in which every reached coordinate is met twice and which is sparse up to `h` has at
least `U_min(r, h)` checks. -/
theorem Umin_le {L R : Type*} [Fintype L] [Fintype R] {A : L → Finset R} {r h : ℕ} (hr : 2 ≤ r)
    (hA : ∀ c, (A c).card = r + 1) (hS : Sparse A r h) (hdeg : ∀ v, 0 < deg A v → 2 ≤ deg A v)
    [Nonempty L] : Umin r h ≤ Fintype.card L := by
  obtain ⟨c₀⟩ := ‹Nonempty L›
  unfold Umin
  split_ifs with hpar
  · have := checks_total (B := {c₀}) (N₀ := A c₀) hA (by simp [nbhd]) (by rw [hA]; simp) hS hdeg
      (fun u hu => Finset.card_pos.mpr ⟨c₀, by simpa using hu⟩) (h / 2) (by simp; omega)
    refine le_trans (le_of_eq ?_) (this.trans (Finset.card_le_univ _))
    rw [← Nat.geomSum_eq hr, hA, Finset.card_singleton, Finset.mul_sum]
    simp
  · obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (A c₀).card by rw [hA]; omega)
    have := checks_total (B := ∅) (N₀ := {v}) hA (by simp [nbhd]) (by simp) hS hdeg
      (fun u hu => by
        rw [Finset.mem_singleton] at hu; subst hu
        exact Finset.card_pos.mpr ⟨c₀, by simpa using hv⟩) (h / 2 + 1) (by simp; omega)
    refine le_trans (le_of_eq ?_) (this.trans (Finset.card_le_univ _))
    rw [← Nat.geomSum_eq hr, Finset.mul_sum]
    simp

/-- A sparse biregular system satisfies the Hall conditions of Lemma 1. -/
theorem no_violator {n m k r t b h : ℕ} {A : Fin m → Finset (Fin n)} (hr : 2 ≤ r)
    (htr : t ≤ r) (hb : b ≤ r) (hA : ∀ c, (A c).card = r + 1) (_ht : ∀ v, t ≤ deg A v)
    (hex : excess A t univ = b) (hS : Sparse A r h)
    (hh : t * (k - 1) + r + 1 ≤ (r + 1 - t) * Umin r h) (hk : 2 ≤ k)
    (hhj : jPar k r ≤ h) (U : Finset (Fin m)) (hU : U.Nonempty) (hUj : jPar k r ≤ U.card) :
    U.card + k ≤ (nbhd A U).card := by
  have hsmall : ∀ X : Finset (Fin m), X.Nonempty → jPar k r ≤ X.card → X.card ≤ h →
      X.card + k ≤ (nbhd A X).card := by
    intro X hX h1 h2
    have h3 := hS X hX h2
    have h4 := (jPar_le (k := k) hr).mp h1
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_mul, one_mul] at h3
    simp only [Nat.add_sub_cancel] at h4
    omega
  by_contra hviol
  obtain ⟨X, hX, hmin⟩ := Finset.exists_min_image
    ((univ : Finset (Finset (Fin m))).filter (fun X => X.Nonempty ∧ jPar k r ≤ X.card ∧
      ¬ X.card + k ≤ (nbhd A X).card)) Finset.card ⟨U, by simp [hU, hUj]; omega⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX hmin
  obtain ⟨hXne, hXj, hXv⟩ := hX
  have hj1 := one_le_jPar hr hk
  have hXh : h < X.card := by
    by_contra h'; exact hXv (hsmall X hXne hXj (not_lt.mp h'))
  let B : X → Finset (Fin n) := fun c => A c
  have hBn : ∀ Y : Finset X, nbhd B Y = nbhd A (Y.map (Function.Embedding.subtype _)) := by
    intro Y; ext v
    rw [mem_nbhd, mem_nbhd]
    constructor
    · rintro ⟨c, hc, hv⟩; exact ⟨c, Finset.mem_map_of_mem _ hc, hv⟩
    · rintro ⟨c, hc, hv⟩
      obtain ⟨c', hc', rfl⟩ := Finset.mem_map.mp hc
      exact ⟨c', hc', hv⟩
  have hBS : Sparse B r h := by
    intro Y hY hYh
    have := hS (Y.map (Function.Embedding.subtype _)) (hY.map) (by simpa using hYh)
    rwa [Finset.card_map, ← hBn] at this
  have hBd : ∀ v, deg B v = (X.filter (fun c => v ∈ A c)).card := by
    intro v
    rw [deg, ← Finset.card_map (Function.Embedding.subtype (fun c => c ∈ X))]
    congr 1
    ext c
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right, B]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2⟩
  have hdeg : ∀ v, 0 < deg B v → 2 ≤ deg B v := by
    intro v hv
    by_contra hlt
    rw [hBd] at hv hlt
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (show (X.filter (fun c => v ∈ A c)).card = 1 by omega)
    have hcX : c ∈ X ∧ v ∈ A c := by
      have : c ∈ X.filter (fun c => v ∈ A c) := by rw [hc]; simp
      simpa using this
    have h1 := Finset.card_erase_of_mem hcX.1
    have h2 : (nbhd A (X.erase c)).card + 1 ≤ (nbhd A X).card := by
      refine Finset.card_lt_card ⟨nbhd_mono A (Finset.erase_subset _ _), fun hsub => ?_⟩
      obtain ⟨c', hc', hv'⟩ := (mem_nbhd A).mp (hsub ((mem_nbhd A).mpr ⟨c, hcX.1, hcX.2⟩))
      rw [Finset.mem_erase] at hc'
      have : c' ∈ X.filter (fun c => v ∈ A c) := by simp [hc'.2, hv']
      rw [hc, Finset.mem_singleton] at this
      exact hc'.1 this
    have hXj' : jPar k r < X.card := lt_of_le_of_lt hhj hXh
    have := hmin (X.erase c) ⟨Finset.card_pos.mp (by omega), by omega, by omega⟩
    omega
  have hne : Nonempty X := hXne.to_subtype
  have hcount := Umin_le hr (fun c : X => hA c) hBS hdeg
  rw [Fintype.card_coe] at hcount
  have hedge : (r + 1) * X.card ≤ t * (nbhd A X).card + b := by
    have h1 : ∑ v ∈ nbhd A X, (X.filter (fun c => v ∈ A c)).card = ∑ c ∈ X, (A c).card := by
      have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := X) (t := nbhd A X) (fun c v => v ∈ A c)
      simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
      refine this.symm.trans (Finset.sum_congr rfl fun c hc => congrArg Finset.card ?_)
      ext v
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hv => (mem_nbhd A).mpr ⟨c, hc, hv⟩
    rw [Finset.sum_congr rfl (fun c _ => hA c)] at h1
    calc (r + 1) * X.card = ∑ v ∈ nbhd A X, (X.filter (fun c => v ∈ A c)).card := by
          rw [h1]; simp [mul_comm]
      _ ≤ ∑ v ∈ nbhd A X, (t + (deg A v - t)) := Finset.sum_le_sum fun v _ => by
          have : (X.filter (fun c => v ∈ A c)).card ≤ deg A v := by
            unfold deg
            refine Finset.card_le_card fun c hc => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
            exact hc.2
          omega
      _ = t * (nbhd A X).card + excess A t (nbhd A X) := by
          rw [Finset.sum_add_distrib, excess]; simp [mul_comm]
      _ ≤ t * (nbhd A X).card + b := by
          rw [← hex]; exact Nat.add_le_add_left (excess_mono (Finset.subset_univ _)) _
  have h1 : t * (nbhd A X).card ≤ t * (X.card + (k - 1)) := Nat.mul_le_mul_left t (by omega)
  have h2 : (r + 1 - t) * Umin r h ≤ (r + 1 - t) * X.card := Nat.mul_le_mul_left _ hcount
  have h3 : (r + 1 - t) * X.card + t * X.card = (r + 1) * X.card := by
    rw [← Nat.add_mul]; congr 1; omega
  rw [mul_add] at h1
  omega

/-- The padding `b = ⌈nt/(r+1)⌉(r+1) - nt`. -/
def pad (n r t : ℕ) : ℕ := (n * t) ⌈/⌉ (r + 1) * (r + 1) - n * t

theorem pad_spec (n r t : ℕ) : (n * t) ⌈/⌉ (r + 1) * (r + 1) = n * t + pad n r t ∧ pad n r t ≤ r := by
  have h1 : n * t ≤ (r + 1) * ((n * t) ⌈/⌉ (r + 1)) :=
    (ceilDiv_le_iff_le_mul (Nat.succ_pos r)).mp le_rfl
  have h2 : (r + 1) * ((n * t) ⌈/⌉ (r + 1)) < n * t + (r + 1) := by
    by_contra h
    rcases Nat.eq_zero_or_pos ((n * t) ⌈/⌉ (r + 1)) with h0 | h0
    · rw [h0] at h; omega
    · obtain ⟨a, ha⟩ : ∃ a, (n * t) ⌈/⌉ (r + 1) = a + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
      have h3 : ¬ (n * t) ⌈/⌉ (r + 1) ≤ a := by omega
      rw [ceilDiv_le_iff_le_mul (Nat.succ_pos r)] at h3
      rw [ha, mul_add] at h
      simp only [Nat.succ_eq_add_one] at h3
      omega
  unfold pad
  rw [Nat.mul_comm (r + 1)] at h1 h2
  omega

/-- Theorem 3: for `2 ≤ t ≤ r`, `k ≥ 2`, `h ≥ max(2, j)` with
`(r+1-t) U_min(r,h) ≥ t(k-1) + r + 1`, and `nt + b ≥ 2(r+1)(t+b) Σ_{i<h} [r(t-1)]^i`,
`d_max(n,k,r,t) = D`; then `d_TBF` is attained iff `t(k-1)+1 > (j-1)(t(r-1)+1)`. -/
theorem switching_theorem {n k r t h : ℕ} (ht : 2 ≤ t) (htr : t ≤ r) (hk : 2 ≤ k) (hh2 : 2 ≤ h)
    (hhj : jPar k r ≤ h) (hh : t * (k - 1) + r + 1 ≤ (r + 1 - t) * Umin r h)
    (hn : 2 * (r + 1) * (t + pad n r t) * ∑ i ∈ range h, (r * (t - 1)) ^ i ≤ n * t + pad n r t) :
    (IsGreatest (distSet n k r t) (dMax n k r t) ∧ (dMax n k r t : ℤ) = boundD n k r) ∧
      ((dMax n k r t : ℤ) = boundTBF n k r t ↔
        (jPar k r - 1) * (t * (r - 1) + 1) < t * (k - 1) + 1) := by
  have hr : 2 ≤ r := ht.trans htr
  obtain ⟨hp1, hp2⟩ := pad_spec n r t
  set b := pad n r t with hb
  set m := (n * t) ⌈/⌉ (r + 1) with hmdef
  set G := ∑ i ∈ range h, (r * (t - 1)) ^ i with hG
  have hG1 : 1 ≤ G := by
    rw [hG, ← Nat.succ_pred_eq_of_pos (show 0 < h by omega), Finset.sum_range_succ']
    simp
  have hnr : r + 1 ≤ n := by
    by_contra hlt
    have h1 : n * t ≤ r * t := Nat.mul_le_mul_right t (by omega)
    have h2 : 2 * (r + 1) * (t + b) ≤ 2 * (r + 1) * (t + b) * G := Nat.le_mul_of_pos_right _ hG1
    nlinarith
  obtain ⟨A₀, a1, a2, -, a4⟩ := exists_start (r := r) (n := n) (m := m) (t := t) (b := b) hnr hp2 hp1
  obtain ⟨A, b1, b2, b3⟩ := exists_sparse (h := h) (by omega) ht (by omega) A₀ a1 a2 a4.le (by
    rw [Fintype.card_fin, mul_comm (r + 1) m, hp1]
    refine le_trans (le_of_eq ?_) hn
    ring)
  have hex : excess A t univ = b := by
    rw [← a4]; exact Finset.sum_congr rfl fun v _ => by rw [b2]
  have hdeg : ∀ v, t ≤ deg A v := fun v => by rw [b2]; exact a2 v
  have hviol := no_violator (k := k) hr htr hp2 b1 hdeg hex b3 hh hk hhj
  have hmj : jPar k r ≤ m := by
    by_contra hlt
    have hm0 : 0 < m := by
      by_contra h0
      rw [Nat.eq_zero_of_not_pos h0] at hp1
      have : 0 < n * t := Nat.mul_pos (by omega) (by omega)
      omega
    have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
    have h1 := b3 univ hne (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    have h2 := Finset.card_le_univ (nbhd A univ)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    rw [Fintype.card_fin] at h2
    have h3 : 2 * n ≤ n * t := by rw [mul_comm]; exact Nat.mul_le_mul_left n ht
    have h4 : 2 * m ≤ r * m := Nat.mul_le_mul_right m hr
    have h5 : m * (r + 1) = r * m + m := by ring
    omega
  have hmain : IsGreatest (distSet n k r t) (dMax n k r t) ∧ (dMax n k r t : ℤ) = boundD n k r := by
    refine dMax_of_system A hr ht hk ?_ (fun c => (b1 c).le) hdeg (fun c c' hcc => ?_)
      (fun U hU hUj => ?_) hviol
    · have hj1 := one_le_jPar hr hk
      have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have h1 := hviol univ hne (by simpa using hmj)
      have h2 := Finset.card_le_univ (nbhd A univ)
      simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
      omega
    · have h1 := b3 {c, c'} (by simp) (by rw [Finset.card_pair hcc]; omega)
      have h2 : (nbhd A {c, c'}).card ≤ (A c ∪ A c').card := by
        refine Finset.card_le_card fun v hv => ?_
        obtain ⟨x, hx, hvx⟩ := (mem_nbhd A).mp hv
        rw [Finset.mem_union]
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Or.inl hvx
        · rw [Finset.mem_singleton] at hx; subst hx; exact Or.inr hvx
      have h3 := Finset.card_union_add_card_inter (A c) (A c')
      rw [Finset.card_pair hcc] at h1
      rw [b1, b1] at h3
      omega
    · have h1 := b3 U hU (by omega)
      have h2 : 2 * U.card ≤ r * U.card := Nat.mul_le_mul_right _ hr
      omega
  exact ⟨hmain, by rw [hmain.2]; exact boundD_eq_TBF_iff n t hr hk⟩

/-- The two simpler sufficient blocklength conditions quoted in Theorem 3. -/
theorem switching_conditions {n r t h : ℕ}
    (hn : 2 * (r + 1) * (t + r) * ∑ i ∈ range h, (r * (t - 1)) ^ i ≤ n * t ∨
      (r + 1 ∣ n * t ∧ 2 * (r + 1) * ∑ i ∈ range h, (r * (t - 1)) ^ i ≤ n)) :
    2 * (r + 1) * (t + pad n r t) * ∑ i ∈ range h, (r * (t - 1)) ^ i ≤ n * t + pad n r t := by
  obtain ⟨h1, h2⟩ := pad_spec n r t
  rcases hn with h | ⟨⟨a, ha⟩, h⟩
  · refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)) (h.trans (Nat.le_add_right _ _))
    omega
  · have hp : pad n r t = 0 := by
      have : (r + 1) ∣ pad n r t := by
        have h3 : (r + 1) ∣ n * t + pad n r t := h1 ▸ Dvd.intro_left _ rfl
        exact (Nat.dvd_add_right (Dvd.intro a ha.symm)).mp h3
      exact Nat.eq_zero_of_dvd_of_lt this (by omega)
    rw [hp]
    have := Nat.mul_le_mul_right t h
    refine le_trans (le_of_eq ?_) this
    ring

end InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore
