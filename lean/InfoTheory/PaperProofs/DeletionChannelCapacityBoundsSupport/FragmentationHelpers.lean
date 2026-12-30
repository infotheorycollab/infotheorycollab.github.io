import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.MultinomialEntropy

/-!
# Helper Lemmas for Theorem 4 (Multibranch Fragmentation)

Provides reusable conditional-entropy and `Fin m`-product DMC subadditivity lemmas,
run-length encoding identities (`runs`, `A₂`, `A₃`), chunked multinomial entropy,
deterministic trace reconstructions `(Z, S) → Y` and `(Y, T) → Z`, and the routing-mask
factorization `sum_wUD_given_D_route`.
-/

namespace InfoTheory.PaperProofs.DeletionChannelCapacityBounds

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known

/-! ### Reusable conditional-entropy and product-channel helpers -/

/-- Conditioning on a function of `Y` increases conditional entropy: `H(X | Y) ≤ H(X | f(Y))`. -/
theorem condEntropy_map_right_ge {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β)) (f : β → γ) :
    condEntropy P ≤ condEntropy (P.map (fun p => (p.1, f p.2))) := by
  have hdpi := mutualInfo_map_right_le P f
  have hfst : (P.map (fun p => (p.1, f p.2))).fst = P.fst := by
    classical
    apply probDist_ext; intro a
    simp only [ProbDist.fst, ProbDist.map]
    have h1 :
        ∑ c : γ, ∑ p : α × β, (if (p.1, f p.2) = (a, c) then P.pmf p else 0) =
        ∑ b : β, P.pmf (a, b) := by
      calc ∑ c : γ, ∑ p : α × β, (if (p.1, f p.2) = (a, c) then P.pmf p else 0)
          = ∑ p : α × β, ∑ c : γ, (if p.1 = a ∧ f p.2 = c then P.pmf p else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ => ?_
            simp [Prod.mk.injEq]
        _ = ∑ p : α × β, if p.1 = a then P.pmf p else 0 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hpa : p.1 = a
            · simp only [hpa, true_and]
              rw [Finset.sum_eq_single (f p.2)]
              · simp
              · intro c _ hc; simp [Ne.symm hc]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp [hpa]
        _ = ∑ b : β, P.pmf (a, b) := by
            rw [Fintype.sum_prod_type]
            rw [Finset.sum_eq_single a]
            · simp
            · intro a' _ ha'; simp [ha']
            · intro h; exact absurd (Finset.mem_univ a) h
    convert h1
  unfold mutualInfo at hdpi
  unfold condEntropy
  change shannonEntropy (P.map (fun p => (p.1, f p.2))).fst +
      shannonEntropy (P.map (fun p => (p.1, f p.2))).snd -
      shannonEntropy (P.map (fun p => (p.1, f p.2))) ≤ _ at hdpi
  rw [hfst] at hdpi
  linarith

/-- Chain rule for conditional entropy when `P(a, b) = P_B(b) * Q(b)(a)`. -/
theorem condEntropy_eq_sum_cond {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist (α × β)) (Q : β → ProbDist α)
    (h : ∀ a b, P.pmf (a, b) = P.snd.pmf b * (Q b).pmf a) :
    condEntropy P = ∑ b : β, P.snd.pmf b * shannonEntropy (Q b) := by
  unfold condEntropy shannonEntropy
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h1 : ∀ b : β, ∑ a : α, negPLogP (P.pmf (a, b)) =
      negPLogP (P.snd.pmf b) + P.snd.pmf b * ∑ a : α, negPLogP ((Q b).pmf a) := fun b => by
    have hterm : ∀ a : α, negPLogP (P.pmf (a, b)) =
        (Q b).pmf a * negPLogP (P.snd.pmf b) + P.snd.pmf b * negPLogP ((Q b).pmf a) := fun a => by
      rw [h a b, negPLogP_mul_eq (P.snd.nonneg b) ((Q b).nonneg a)]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, (Q b).sum_one, one_mul,
      ← Finset.mul_sum]
  simp_rw [h1, Finset.sum_add_distrib]
  ring

/-- `H((X, f(X, Y)) | Y) = H(X | Y)`. -/
theorem condEntropy_pair_det {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β)) (f : α → β → γ) :
    condEntropy (P.map (fun p => ((p.1, f p.1 p.2), p.2))) = condEntropy P := by
  unfold condEntropy
  have hinj : Function.Injective (fun p : α × β => ((p.1, f p.1 p.2), p.2)) := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1.1 h.2
  have hsnd : (P.map (fun p => ((p.1, f p.1 p.2), p.2))).snd = P.snd := by
    classical
    apply probDist_ext; intro b
    simp only [ProbDist.snd, ProbDist.map]
    rw [Finset.sum_comm]
    have h1 :
        ∑ p : α × β, ∑ ac : α × γ, (if ((p.1, f p.1 p.2), p.2) = (ac, b) then P.pmf p else 0) =
        ∑ a : α, P.pmf (a, b) := by
      calc ∑ p : α × β, ∑ ac : α × γ, (if ((p.1, f p.1 p.2), p.2) = (ac, b) then P.pmf p else 0)
          = ∑ p : α × β, if p.2 = b then P.pmf p else 0 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hpb : p.2 = b
            · rw [Finset.sum_eq_single (p.1, f p.1 p.2)]
              · simp [hpb]
              · intro ac _ hac; simp [Prod.mk.injEq, Ne.symm hac]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [if_neg hpb]
              apply Finset.sum_eq_zero; intro ac _; simp [Prod.mk.injEq, hpb]
        _ = ∑ a : α, P.pmf (a, b) := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            rw [Finset.sum_eq_single b]
            · simp
            · intro b' _ hb'; simp [hb']
            · intro h; exact absurd (Finset.mem_univ b) h
    convert h1
  rw [shannonEntropy_map_injective P _ hinj, hsnd]

/-- `H(X | Y, Z) = H(X, Z | Y) - H(Z | Y)`. -/
theorem condEntropy_chain {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β × γ)) :
    condEntropy (P.map (fun t => (t.1, (t.2.1, t.2.2)))) =
      condEntropy (P.map (fun t => ((t.1, t.2.2), t.2.1))) -
      condEntropy (P.map (fun t => (t.2.2, t.2.1))) := by
  unfold condEntropy
  have he1 : shannonEntropy (P.map (fun t => (t.1, (t.2.1, t.2.2)))) = shannonEntropy P := by
    apply shannonEntropy_map_injective
    intro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h; simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  have he2 : shannonEntropy (P.map (fun t => ((t.1, t.2.2), t.2.1))) = shannonEntropy P := by
    apply shannonEntropy_map_injective
    intro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h; simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1.1 (Prod.ext h.2 h.1.2)
  have hsnd1 : shannonEntropy (P.map (fun t => (t.1, (t.2.1, t.2.2)))).snd =
      shannonEntropy (P.map (fun t => (t.2.2, t.2.1))) := by
    let sw : (β × γ) ≃ (γ × β) := Equiv.prodComm β γ
    have hmap : (P.map (fun t => (t.1, (t.2.1, t.2.2)))).snd.map sw =
        P.map (fun t => (t.2.2, t.2.1)) := by
      classical
      apply probDist_ext; intro ⟨c, b⟩
      simp only [ProbDist.map, ProbDist.snd]
      rw [Finset.sum_eq_single (b, c)]
      · simp only [sw, Equiv.prodComm_apply, Prod.swap_prod_mk, ↓reduceIte]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hbc : t.2.1 = b ∧ t.2.2 = c
        · rw [Finset.sum_eq_single t.1]
          · simp [hbc.1, hbc.2]
          · intro a _ ha
            have hne : (t.1, (t.2.1, t.2.2)) ≠ (a, (b, c)) := fun h => ha (Prod.mk.inj h).1.symm
            rw [if_neg hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero]
          · simp only [Prod.mk.injEq]
            rw [if_neg (fun h => hbc ⟨h.2, h.1⟩)]
          · intro a _
            simp only [Prod.mk.injEq]
            rw [if_neg (fun h => hbc ⟨h.2.1, h.2.2⟩)]
      · intro p _ hne
        have : sw p ≠ (c, b) := fun h => hne (sw.injective (by simpa [sw] using h))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hmap, shannonEntropy_map_equiv]
  have hsnd2 : (P.map (fun t => ((t.1, t.2.2), t.2.1))).snd =
      (P.map (fun t => (t.2.2, t.2.1))).snd := by
    classical
    apply probDist_ext; intro b
    simp only [ProbDist.snd, ProbDist.map]
    rw [Finset.sum_comm]
    trans (∑ t : α × β × γ, if t.2.1 = b then P.pmf t else 0)
    · refine Finset.sum_congr rfl fun t _ => ?_
      by_cases htb : t.2.1 = b
      · rw [Finset.sum_eq_single (t.1, t.2.2)]
        · simp [htb]
        · intro ac _ hac
          have hne : ((t.1, t.2.2), t.2.1) ≠ (ac, b) := fun h => hac (Prod.mk.inj h).1.symm
          rw [if_neg hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg htb]
        apply Finset.sum_eq_zero; intro ac _
        have hne : ((t.1, t.2.2), t.2.1) ≠ (ac, b) := fun h => htb (Prod.mk.inj h).2
        rw [if_neg hne]
    · symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases htb : t.2.1 = b
      · rw [Finset.sum_eq_single t.2.2]
        · simp [htb]
        · intro c _ hc
          have hne : (t.2.2, t.2.1) ≠ (c, b) := fun h => hc (Prod.mk.inj h).1.symm
          rw [if_neg hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg htb]
        apply Finset.sum_eq_zero; intro c _
        have hne : (t.2.2, t.2.1) ≠ (c, b) := fun h => htb (Prod.mk.inj h).2
        rw [if_neg hne]
  rw [he1, he2, hsnd1, hsnd2]
  ring

/-- Product of `m` independent DMCs `W i : DMC (α i) (β i)`. -/
noncomputable def piDMC {m : ℕ} {α β : Fin m → Type*}
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (W : ∀ i : Fin m, DMC (α i) (β i)) :
    DMC (∀ i : Fin m, α i) (∀ i : Fin m, β i) where
  trans x y := ∏ i : Fin m, (W i).trans (x i) (y i)
  nonneg x y := Finset.prod_nonneg fun i _ => (W i).nonneg (x i) (y i)
  sum_one x := by
    rw [← Fintype.prod_sum (fun i b => (W i).trans (x i) b)]
    simp [(W _).sum_one]

/-- Mutual information subadditivity over a `Fin m`-indexed product of independent DMCs. -/
theorem piDMC_mutualInfo_le {m : ℕ} {α β : Fin m → Type*}
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (W : ∀ i : Fin m, DMC (α i) (β i)) (P : ProbDist (∀ i : Fin m, α i)) :
    mutualInfo ((piDMC W).joint P) ≤
      ∑ i : Fin m, mutualInfo ((W i).joint (P.map (fun x => x i))) := by
  induction m with
  | zero =>
    have h0 : mutualInfo ((piDMC W).joint P) = 0 := by
      unfold mutualInfo shannonEntropy
      let x0 : ∀ i : Fin 0, α i := fun i => Fin.elim0 i
      let y0 : ∀ i : Fin 0, β i := fun i => Fin.elim0 i
      rw [Fintype.sum_subsingleton _ x0, Fintype.sum_subsingleton _ y0,
        Fintype.sum_subsingleton _ (x0, y0)]
      have h1 : ((piDMC W).joint P).fst.pmf x0 = 1 := by
        have ht := ((piDMC W).joint P).fst.sum_one; rwa [Fintype.sum_subsingleton _ x0] at ht
      have h2 : ((piDMC W).joint P).snd.pmf y0 = 1 := by
        have ht := ((piDMC W).joint P).snd.sum_one; rwa [Fintype.sum_subsingleton _ y0] at ht
      have h3 : ((piDMC W).joint P).pmf (x0, y0) = 1 := by
        have ht := ((piDMC W).joint P).sum_one; rwa [Fintype.sum_subsingleton _ (x0, y0)] at ht
      rw [h1, h2, h3]; simp [negPLogP, log2]
    simp [h0]
  | succ m ih =>
    let eα : (∀ i : Fin (m + 1), α i) ≃ (α 0 × (∀ i : Fin m, α i.succ)) :=
      { toFun := fun x => (x 0, fun i => x i.succ)
        invFun := fun p i => Fin.cases p.1 p.2 i
        left_inv := fun x => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨_, _⟩ => by ext <;> rfl }
    let eβ : (∀ i : Fin (m + 1), β i) ≃ (β 0 × (∀ i : Fin m, β i.succ)) :=
      { toFun := fun y => (y 0, fun i => y i.succ)
        invFun := fun p i => Fin.cases p.1 p.2 i
        left_inv := fun y => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨_, _⟩ => by ext <;> rfl }
    let Wtail : DMC (∀ i : Fin m, α i.succ) (∀ i : Fin m, β i.succ) :=
      piDMC (fun i => W i.succ)
    let P' : ProbDist (α 0 × (∀ i : Fin m, α i.succ)) := P.map eα
    have hprod_eq :
        ((piDMC W).joint P).map (fun p => (eα p.1, eβ p.2)) =
        (prodDMC (W 0) Wtail).joint P' := by
      classical
      apply probDist_ext
      intro ⟨⟨x0, xt⟩, ⟨y0, yt⟩⟩
      simp only [ProbDist.map, DMC.joint, prodDMC, piDMC, Wtail, P']
      let x := eα.symm (x0, xt)
      let y := eβ.symm (y0, yt)
      rw [Finset.sum_eq_single (x, y)]
      · rw [Finset.sum_eq_single x]
        · have hx0 : x 0 = x0 := rfl
          have hy0 : y 0 = y0 := rfl
          simp only [eα.apply_symm_apply, eβ.apply_symm_apply, ↓reduceIte, Fin.prod_univ_succ,
            hx0, hy0]
          have htail : ∏ i : Fin m, (W i.succ).trans (x i.succ) (y i.succ) =
              ∏ i : Fin m, (W i.succ).trans (xt i) (yt i) := by
            refine Finset.prod_congr rfl fun i _ => rfl
          have heαx : eα x = (x0, xt) := eα.apply_symm_apply (x0, xt)
          have heβy : eβ y = (y0, yt) := eβ.apply_symm_apply (y0, yt)
          rw [htail, if_pos (Prod.ext heαx heβy), if_pos heαx]
        · intro x' _ hx'
          have : eα x' ≠ (x0, xt) := fun h => hx' (eα.injective (h.trans (eα.apply_symm_apply _).symm))
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro ⟨x', y'⟩ _ hne
        have : (eα x', eβ y') ≠ ((x0, xt), (y0, yt)) := fun h => by
          apply hne
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (eα.injective (h.1.trans (eα.apply_symm_apply _).symm))
            (eβ.injective (h.2.trans (eβ.apply_symm_apply _).symm))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hMI_eq : mutualInfo ((piDMC W).joint P) =
        mutualInfo ((prodDMC (W 0) Wtail).joint P') := by
      rw [← hprod_eq]
      let eXY := Equiv.prodCongr eα eβ
      unfold mutualInfo
      have h1 : shannonEntropy (((piDMC W).joint P).map eXY) =
          shannonEntropy ((piDMC W).joint P) := shannonEntropy_map_equiv _ eXY
      have h2 : (((piDMC W).joint P).map eXY).fst = ((piDMC W).joint P).fst.map eα := by
        classical
        apply probDist_ext; intro a'
        simp only [ProbDist.fst, ProbDist.map, eXY, Equiv.prodCongr_apply, Prod.map_apply]
        rw [Finset.sum_comm]
        have hstep :
            ∑ p : (∀ i, α i) × (∀ i, β i), ∑ b' : β 0 × (∀ i : Fin m, β i.succ),
              (if (eα p.1, eβ p.2) = (a', b') then ((piDMC W).joint P).pmf p else 0) =
            ∑ a : ∀ i, α i, if eα a = a' then ∑ b : ∀ i, β i, ((piDMC W).joint P).pmf (a, b) else 0 := by
          calc _ = ∑ p : (∀ i, α i) × (∀ i, β i), if eα p.1 = a' then ((piDMC W).joint P).pmf p else 0 := by
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.sum_eq_single (eβ p.2)]
                · simp
                · intro b' _ hb'; simp [Prod.mk.injEq, Ne.symm hb']
                · intro h; exact absurd (Finset.mem_univ _) h
            _ = _ := by
                rw [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun a _ => ?_
                by_cases h : eα a = a'
                · simp only [h, ↓reduceIte]
                · simp only [h, ↓reduceIte, Finset.sum_const_zero]
        trans (∑ a : ∀ i, α i, if eα a = a' then ∑ b : ∀ i, β i, ((piDMC W).joint P).pmf (a, b) else 0)
        · refine (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun b' _ => ?_).trans hstep
          change (if (eα p.1, eβ p.2) = (a', b') then _ else _) = _
          by_cases h : (eα p.1, eβ p.2) = (a', b')
          · rw [if_pos h]
          · rw [if_neg h]
        · refine Finset.sum_congr rfl fun a _ => ?_
          by_cases h : eα a = a'
          · rw [if_pos h, if_pos h]
          · rw [if_neg h, if_neg h]
      have h3 : (((piDMC W).joint P).map eXY).snd = ((piDMC W).joint P).snd.map eβ := by
        classical
        apply probDist_ext; intro b'
        simp only [ProbDist.snd, ProbDist.map, eXY, Equiv.prodCongr_apply, Prod.map_apply]
        rw [Finset.sum_comm]
        have hstep :
            ∑ p : (∀ i, α i) × (∀ i, β i), ∑ a' : α 0 × (∀ i : Fin m, α i.succ),
              (if (eα p.1, eβ p.2) = (a', b') then ((piDMC W).joint P).pmf p else 0) =
            ∑ b : ∀ i, β i, if eβ b = b' then ∑ a : ∀ i, α i, ((piDMC W).joint P).pmf (a, b) else 0 := by
          calc _ = ∑ p : (∀ i, α i) × (∀ i, β i), if eβ p.2 = b' then ((piDMC W).joint P).pmf p else 0 := by
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.sum_eq_single (eα p.1)]
                · simp
                · intro a' _ ha'; simp [Prod.mk.injEq, Ne.symm ha']
                · intro h; exact absurd (Finset.mem_univ _) h
            _ = _ := by
                rw [Fintype.sum_prod_type, Finset.sum_comm]
                refine Finset.sum_congr rfl fun b _ => ?_
                by_cases h : eβ b = b'
                · simp only [h, ↓reduceIte]
                · simp only [h, ↓reduceIte, Finset.sum_const_zero]
        trans (∑ b : ∀ i, β i, if eβ b = b' then ∑ a : ∀ i, α i, ((piDMC W).joint P).pmf (a, b) else 0)
        · refine (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a' _ => ?_).trans hstep
          change (if (eα p.1, eβ p.2) = (a', b') then _ else _) = _
          by_cases h : (eα p.1, eβ p.2) = (a', b')
          · rw [if_pos h]
          · rw [if_neg h]
        · refine Finset.sum_congr rfl fun b _ => ?_
          by_cases h : eβ b = b'
          · rw [if_pos h, if_pos h]
          · rw [if_neg h, if_neg h]
      change _ = shannonEntropy (((piDMC W).joint P).map eXY).fst +
          shannonEntropy (((piDMC W).joint P).map eXY).snd -
          shannonEntropy (((piDMC W).joint P).map eXY)
      rw [h1, h2, h3, shannonEntropy_map_equiv, shannonEntropy_map_equiv]
    rw [hMI_eq, Fin.sum_univ_succ]
    have hsplit := prodDMC_mutualInfo_le (W 0) Wtail P'
    have hfst_eq : P'.fst = P.map (fun x => x 0) := by
      classical
      apply probDist_ext; intro a0
      simp only [ProbDist.fst, ProbDist.map, P', eα, Equiv.coe_fn_mk]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (fun i : Fin m => x i.succ)]
      · simp
      · intro xt _ hxt
        have hne : (x 0, fun i : Fin m => x i.succ) ≠ (a0, xt) := fun h => hxt (Prod.mk.inj h).2.symm
        rw [if_neg hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsnd_eq : P'.snd = P.map (fun x (i : Fin m) => x i.succ) := by
      classical
      apply probDist_ext; intro xt
      simp only [ProbDist.snd, ProbDist.map, P', eα, Equiv.coe_fn_mk]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (x 0)]
      · simp
      · intro a0 _ ha0
        have hne : (x 0, fun i : Fin m => x i.succ) ≠ (a0, xt) := fun h => ha0 (Prod.mk.inj h).1.symm
        rw [if_neg hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hih := ih (fun i => W i.succ) P'.snd
    have hmap_comp : ∀ i : Fin m, P'.snd.map (fun x => x i) = P.map (fun x => x i.succ) := fun i => by
      rw [hsnd_eq]
      classical
      apply probDist_ext; intro ai
      simp only [ProbDist.map]
      have hstep :
          ∑ xt : ∀ j : Fin m, α j.succ,
            (if xt i = ai then ∑ x : ∀ j : Fin (m + 1), α j, if (fun j : Fin m => x j.succ) = xt then P.pmf x else 0 else 0) =
          ∑ x : ∀ j : Fin (m + 1), α j, if x i.succ = ai then P.pmf x else 0 := by
        calc _ = ∑ xt : ∀ j : Fin m, α j.succ, ∑ x : ∀ j : Fin (m + 1), α j,
                  if xt i = ai ∧ (fun j : Fin m => x j.succ) = xt then P.pmf x else 0 := by
                refine Finset.sum_congr rfl fun xt _ => by by_cases h : xt i = ai <;> simp [h]
          _ = ∑ x : ∀ j : Fin (m + 1), α j, ∑ xt : ∀ j : Fin m, α j.succ,
                  if xt i = ai ∧ (fun j : Fin m => x j.succ) = xt then P.pmf x else 0 := Finset.sum_comm
          _ = _ := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.sum_eq_single (fun j : Fin m => x j.succ)]
                · simp
                · intro xt _ hxt; simp [Ne.symm hxt]
                · intro h; exact absurd (Finset.mem_univ _) h
      convert hstep
    simp_rw [hmap_comp] at hih
    rw [hfst_eq] at hsplit
    unfold DMC.mutualInfo at hsplit
    linarith

/-! ### Run-length encoding and chunked route counts -/

/-- Maximal constant runs `(bit, length)` of a binary list. -/
def runs : List Bool → List (Bool × ℕ)
  | [] => []
  | b :: bs =>
    match runs bs with
    | (b', ℓ) :: rest => if b = b' then (b', ℓ + 1) :: rest else (b, 1) :: (b', ℓ) :: rest
    | [] => [(b, 1)]

lemma runs_pos_len (l : List Bool) : ∀ p ∈ runs l, 0 < p.2 := by
  induction l with
  | nil => simp [runs]
  | cons b bs ih =>
    simp only [runs]
    cases h : runs bs with
    | nil => simp
    | cons hd rest =>
      rcases hd with ⟨b', ℓ⟩
      have hℓ : 0 < ℓ := ih (b', ℓ) (by rw [h]; simp)
      by_cases hbb : b = b'
      · simp only [hbb, ↓reduceIte, List.mem_cons]
        rintro p (rfl | hp)
        · omega
        · exact ih p (by rw [h]; simp [hp])
      · simp only [hbb, ↓reduceIte, List.mem_cons]
        rintro p (rfl | rfl | hp)
        · omega
        · exact hℓ
        · exact ih p (by rw [h]; simp [hp])

lemma runs_sum_length (l : List Bool) : ((runs l).map Prod.snd).sum = l.length := by
  induction l with
  | nil => simp [runs]
  | cons b bs ih =>
    simp only [runs]
    cases h : runs bs with
    | nil =>
      rw [h] at ih; simp at ih; simp [ih]; omega
    | cons hd rest =>
      rcases hd with ⟨b', ℓ⟩
      rw [h] at ih
      simp only [List.map_cons, List.sum_cons] at ih
      by_cases hbb : b = b'
      · simp only [hbb, ↓reduceIte, List.map_cons, List.sum_cons, List.length_cons]
        omega
      · simp only [hbb, ↓reduceIte, List.map_cons, List.sum_cons, List.length_cons]
        omega

lemma runs_head_eq (b : Bool) (bs : List Bool) :
    ∃ ℓ rest, runs (b :: bs) = (b, ℓ) :: rest ∧ 0 < ℓ := by
  simp only [runs]
  cases h : runs bs with
  | nil => exact ⟨1, [], rfl, by omega⟩
  | cons hd rest =>
    rcases hd with ⟨b', ℓ⟩
    by_cases hbb : b = b'
    · subst hbb; exact ⟨ℓ + 1, rest, by simp, by omega⟩
    · exact ⟨1, (b', ℓ) :: rest, by simp [hbb], by omega⟩

lemma runs_cons_eq (b : Bool) (bs : List Bool) (b' : Bool) (ℓ : ℕ) (rest : List (Bool × ℕ))
    (h : runs bs = (b', ℓ) :: rest) :
    runs (b :: bs) = if b = b' then (b', ℓ + 1) :: rest else (b, 1) :: (b', ℓ) :: rest := by
  rw [runs, h]

lemma runs_sum_A2 (l : List Bool) :
    ((runs l).map (fun p => p.2 - 1)).sum = A2 l := by
  induction l with
  | nil => simp [runs, A2]
  | cons b bs ih =>
    cases bs with
    | nil => simp [runs, A2]
    | cons c cs =>
      obtain ⟨ℓ, rest, hrun, hℓ⟩ := runs_head_eq c cs
      rw [runs_cons_eq b (c :: cs) c ℓ rest hrun]
      rw [hrun] at ih
      simp only [List.map_cons, List.sum_cons] at ih
      by_cases hbc : b = c
      · simp only [hbc, ↓reduceIte, List.map_cons, List.sum_cons, A2]
        omega
      · simp only [hbc, ↓reduceIte, List.map_cons, List.sum_cons, A2]
        omega

lemma runs_sum_A3 (l : List Bool) :
    ((runs l).map (fun p => p.2 - 2)).sum = A3 l := by
  induction l with
  | nil => simp [runs, A3]
  | cons b bs ih =>
    cases bs with
    | nil => simp [runs, A3]
    | cons c cs =>
      cases cs with
      | nil =>
        by_cases hbc : b = c <;> simp [runs, A3, hbc]
      | cons d ds =>
        obtain ⟨ℓ, rest, hrun_d, hℓ⟩ := runs_head_eq d ds
        have hrun_cd := runs_cons_eq c (d :: ds) d ℓ rest hrun_d
        rw [hrun_cd] at ih
        by_cases hcd : c = d
        · subst hcd
          simp only [↓reduceIte] at hrun_cd ih
          rw [runs_cons_eq b (c :: c :: ds) c (ℓ + 1) rest hrun_cd]
          simp only [List.map_cons, List.sum_cons] at ih
          by_cases hbc : b = c
          · simp only [hbc, and_self, ↓reduceIte, List.map_cons, List.sum_cons, A3]
            omega
          · simp only [hbc, false_and, ↓reduceIte, List.map_cons, List.sum_cons, A3]
            omega
        · simp only [hcd, ↓reduceIte] at hrun_cd ih
          rw [runs_cons_eq b (c :: d :: ds) c 1 ((d, ℓ) :: rest) hrun_cd]
          simp only [List.map_cons, List.sum_cons] at ih
          by_cases hbc : b = c
          · simp only [hbc, hcd, and_false, ↓reduceIte, List.map_cons, List.sum_cons, A3]
            omega
          · simp only [hbc, hcd, and_false, ↓reduceIte, List.map_cons, List.sum_cons, A3]
            omega

lemma runs_flatMap_replicate (l : List Bool) :
    (runs l).flatMap (fun p => List.replicate p.2 p.1) = l := by
  induction l with
  | nil => simp [runs]
  | cons b bs ih =>
    simp only [runs]
    cases h : runs bs with
    | nil =>
      rw [h] at ih; simp at ih; subst ih; simp
    | cons hd rest =>
      rcases hd with ⟨b', ℓ⟩
      rw [h] at ih
      by_cases hbb : b = b'
      · subst hbb
        simp only [↓reduceIte, List.flatMap_cons, List.replicate_succ] at ih ⊢
        simpa using ih
      · simp only [hbb, ↓reduceIte, List.flatMap_cons, List.replicate_one, List.singleton_append]
        simpa [List.flatMap_cons] using ih

/-- Split a list `s` into consecutive chunks of lengths given by `ls`. -/
def splitByLens {α : Type*} : List ℕ → List α → List (List α)
  | [], _ => []
  | ℓ :: ls, s => s.take ℓ :: splitByLens ls (s.drop ℓ)

/-- Branch route counts per maximal constant run of `y`, encoded in a fixed finite type
`Fin n → Fin m → Fin (n + 1)` (zero-padded beyond the number of runs). -/
def runRouteCounts {n m : ℕ} (y : DelOut n) (s : Fin y.1.1 → Fin m) :
    Fin n → Fin m → Fin (n + 1) :=
  let chunks := splitByLens ((runs (List.ofFn y.2)).map Prod.snd) (List.ofFn s)
  fun j i =>
    match chunks[j.1]? with
    | some c => ⟨min (c.count i) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    | none => ⟨0, Nat.zero_lt_succ n⟩

lemma runs_length_le (l : List Bool) : (runs l).length ≤ l.length := by
  have hsum := runs_sum_length l
  have hpos := runs_pos_len l
  have hge : ∀ rs : List (Bool × ℕ), (∀ p ∈ rs, 0 < p.2) → rs.length ≤ (rs.map Prod.snd).sum := by
    intro rs hrs
    induction rs with
    | nil => simp
    | cons hd tl ih =>
      have h1 : 0 < hd.2 := hrs hd (by simp)
      have h2 := ih (fun p hp => hrs p (by simp [hp]))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  linarith [hge (runs l) hpos]

lemma splitByLens_length {α : Type*} (ls : List ℕ) (s : List α) :
    (splitByLens ls s).length = ls.length := by
  induction ls generalizing s with
  | nil => simp [splitByLens]
  | cons ℓ ls ih => simp [splitByLens, ih]

lemma splitByLens_chunk_length_le {α : Type*} (ls : List ℕ) (s : List α) (c : List α)
    (hc : c ∈ splitByLens ls s) : c.length ≤ s.length := by
  induction ls generalizing s with
  | nil => simp [splitByLens] at hc
  | cons ℓ ls ih =>
    simp only [splitByLens, List.mem_cons] at hc
    rcases hc with rfl | hc'
    · rw [List.length_take]; exact Nat.min_le_right _ _
    · exact (ih (s.drop ℓ) hc').trans (by rw [List.length_drop]; omega)

lemma branchTrace_replicate {m : ℕ} (b : Bool) (ℓ : ℕ) (c : List (Fin m)) (hc : c.length = ℓ)
    (i : Fin m) :
    (((List.replicate ℓ b).zip c).filter (fun p => decide (p.2 = i))).map Prod.fst =
      List.replicate (c.count i) b := by
  induction c generalizing ℓ with
  | nil =>
    subst hc; simp
  | cons a rest ih =>
    cases ℓ with
    | zero => simp at hc
    | succ ℓ' =>
      have hlen : rest.length = ℓ' := by simpa using hc
      simp only [List.replicate_succ, List.zip_cons_cons, List.filter_cons, List.count_cons]
      by_cases hai : a = i
      · subst hai
        simp [ih ℓ' hlen, List.replicate_succ]
      · have hbeq : (a == i) = false := beq_false_of_ne hai
        simp [hai, hbeq, ih ℓ' hlen]

lemma branchTrace_flatMap {m : ℕ} (rs : List (Bool × ℕ)) (s : List (Fin m))
    (hs : s.length = (rs.map Prod.snd).sum) (i : Fin m) :
    (((rs.flatMap (fun p => List.replicate p.2 p.1)).zip s).filter
        (fun p => decide (p.2 = i))).map Prod.fst =
      (rs.zip (splitByLens (rs.map Prod.snd) s)).flatMap
        (fun ⟨(b, _), c⟩ => List.replicate (c.count i) b) := by
  induction rs generalizing s with
  | nil => simp [splitByLens]
  | cons hd rest ih =>
    rcases hd with ⟨b, ℓ⟩
    simp only [List.map_cons, List.sum_cons] at hs
    simp only [List.flatMap_cons, splitByLens, List.zip_cons_cons, List.map_cons]
    have htake : (s.take ℓ).length = ℓ := List.length_take_of_le (by omega)
    have hdrop : (s.drop ℓ).length = (rest.map Prod.snd).sum := by
      rw [List.length_drop]; omega
    have hsplit : s = s.take ℓ ++ s.drop ℓ := (List.take_append_drop ℓ s).symm
    conv_lhs => rw [hsplit]
    rw [List.zip_append (by rw [List.length_replicate, htake])]
    rw [List.filter_append, List.map_append]
    rw [branchTrace_replicate b ℓ (s.take ℓ) htake i, ih (s.drop ℓ) hdrop]

/-- Array of chunk route counts for a list of run lengths `ls`, bounded by `N` with `R` slots. -/
def chunkCountArr (N R m : ℕ) (ls : List ℕ) (s : List (Fin m)) :
    Fin R → Fin m → Fin (N + 1) :=
  let chunks := splitByLens ls s
  fun j i =>
    match chunks[j.1]? with
    | some c => ⟨min (c.count i) N, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    | none => ⟨0, Nat.zero_lt_succ N⟩

/-- Entropy of `chunkCountArr` under `iidDist r k` equals `∑ ℓ ∈ ls, multEntropy r ℓ`. -/
lemma shannonEntropy_chunkCountArr {m : ℕ} (r : ProbDist (Fin m)) (N : ℕ) :
    ∀ (ls : List ℕ) (R k : ℕ), ls.length ≤ R → ls.sum = k → k ≤ N →
      shannonEntropy ((iidDist r k).map (fun s => chunkCountArr N R m ls (List.ofFn s))) =
      (ls.map (fun ℓ => multEntropy r ℓ)).sum := by
  intro ls
  induction ls with
  | nil =>
    intro R k _ hk _
    have hk0 : k = 0 := by simpa using hk.symm
    subst hk0
    classical
    unfold shannonEntropy
    let z0 : Fin R → Fin m → Fin (N + 1) := fun _ _ => ⟨0, Nat.zero_lt_succ N⟩
    have hpmf : ∀ a : Fin R → Fin m → Fin (N + 1),
        ((iidDist r 0).map (fun s => chunkCountArr N R m [] (List.ofFn s))).pmf a =
        if z0 = a then 1 else 0 := fun a => by
      simp only [ProbDist.map, chunkCountArr, splitByLens, List.getElem?_nil]
      rw [Fintype.sum_subsingleton _ Fin.elim0]
      have h1 : (iidDist r 0).pmf Fin.elim0 = 1 := by simp [iidDist]
      rw [h1]
      split_ifs with ha
      · exact if_pos ha
      · exact if_neg ha
    simp only [List.sum_nil, List.map_nil]
    rw [Finset.sum_congr rfl fun a _ => congr_arg negPLogP (hpmf a)]
    rw [Finset.sum_eq_single z0]
    · simp [negPLogP, log2]
    · intro b _ hb; rw [if_neg (Ne.symm hb)]; simp [negPLogP]
    · intro h; exact absurd (Finset.mem_univ _) h
  | cons ℓ ls ih =>
    intro R k hlen hsum hkN
    cases R with
    | zero => simp at hlen
    | succ R' =>
      have hlen' : ls.length ≤ R' := by simpa using hlen
      have hk : k = ℓ + ls.sum := by simpa using hsum.symm
      subst hk
      let eSplit : ((Fin ℓ → Fin m) × (Fin ls.sum → Fin m)) ≃ (Fin (ℓ + ls.sum) → Fin m) :=
        { toFun := fun ⟨s₁, s₂⟩ t => Fin.addCases s₁ s₂ t
          invFun := fun s => (fun i => s (Fin.castAdd ls.sum i), fun j => s (Fin.natAdd ℓ j))
          left_inv := fun ⟨s₁, s₂⟩ => by
            ext i
            · simp
            · simp
          right_inv := fun s => by
            funext t
            refine Fin.addCases ?_ ?_ t
            · intro i; simp
            · intro j; simp }
      have hprod_iid : (ProbDist.prod (iidDist r ℓ) (iidDist r ls.sum)).map eSplit =
          iidDist r (ℓ + ls.sum) := by
        classical
        apply probDist_ext; intro s
        simp only [ProbDist.map]
        rw [Finset.sum_eq_single (eSplit.symm s)]
        · rw [eSplit.apply_symm_apply]
          simp only [↓reduceIte, ProbDist.prod, iidDist, eSplit, Equiv.coe_fn_symm_mk]
          rw [Fin.prod_univ_add]
        · intro p _ hne
          have : eSplit p ≠ s := fun h => hne (eSplit.injective (h.trans (eSplit.apply_symm_apply s).symm))
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      let emb : (MultType m ℓ × (Fin R' → Fin m → Fin (N + 1))) →
          (Fin (R' + 1) → Fin m → Fin (N + 1)) := fun ⟨c, rest⟩ =>
        Fin.cons (fun i => ⟨(c.1 i).1, by have := (c.1 i).2; omega⟩) rest
      have hemb_inj : Function.Injective emb := by
        intro ⟨c₁, r₁⟩ ⟨c₂, r₂⟩ h
        have h0 := congr_fun h 0
        have htl : r₁ = r₂ := by
          funext j
          simpa [emb] using congr_fun h j.succ
        have hc : c₁ = c₂ := by
          apply Subtype.ext; funext i; apply Fin.ext
          have hi := congr_arg Fin.val (congr_fun h0 i)
          simpa [emb] using hi
        exact Prod.ext hc htl
      have hfactor : ∀ p : (Fin ℓ → Fin m) × (Fin ls.sum → Fin m),
          chunkCountArr N (R' + 1) m (ℓ :: ls) (List.ofFn (eSplit p)) =
          emb (countVec p.1, chunkCountArr N R' m ls (List.ofFn p.2)) := by
        rintro ⟨s₁, s₂⟩
        have hofFn : List.ofFn (eSplit (s₁, s₂)) = List.ofFn s₁ ++ List.ofFn s₂ := by
          apply List.ext_getElem
          · simp
          · intro idx h1 h2
            simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
            by_cases hn : idx < ℓ
            · rw [dif_pos hn]
              have hcast : (⟨idx, by simpa using h1⟩ : Fin (ℓ + ls.sum)) =
                  Fin.castAdd ls.sum ⟨idx, hn⟩ := rfl
              change Fin.addCases s₁ s₂ ⟨idx, by simpa using h1⟩ = s₁ ⟨idx, hn⟩
              rw [hcast, Fin.addCases_left]
            · rw [dif_neg hn]
              have hcast : (⟨idx, by simpa using h1⟩ : Fin (ℓ + ls.sum)) =
                  Fin.natAdd ℓ ⟨idx - ℓ, by simp at h1; omega⟩ := by
                apply Fin.ext; dsimp; omega
              change Fin.addCases s₁ s₂ ⟨idx, by simpa using h1⟩ = s₂ ⟨idx - ℓ, _⟩
              rw [hcast, Fin.addCases_right]
        have htake : (List.ofFn (eSplit (s₁, s₂))).take ℓ = List.ofFn s₁ := by
          rw [hofFn, List.take_left' (by simp)]
        have hdrop : (List.ofFn (eSplit (s₁, s₂))).drop ℓ = List.ofFn s₂ := by
          rw [hofFn, List.drop_left' (by simp)]
        funext j i
        refine Fin.cases ?_ ?_ j
        · apply Fin.ext
          have hcnt : (List.ofFn s₁).count i =
              (Finset.univ.filter (fun t : Fin ℓ => s₁ t = i)).card := by
            rw [List.count_eq_length_filter]
            have h1 : (List.ofFn s₁).filter (· == i) =
                ((List.finRange ℓ).filter (fun t => s₁ t == i)).map s₁ := by
              rw [List.ofFn_eq_map, List.filter_map]; rfl
            rw [h1, List.length_map]
            have hnodup : ((List.finRange ℓ).filter (fun t => s₁ t == i)).Nodup :=
              (List.nodup_finRange ℓ).filter _
            rw [← List.toFinset_card_of_nodup hnodup]
            congr 1; ext t; simp [List.mem_toFinset, List.mem_filter, List.mem_finRange]
          change min ((List.take ℓ (List.ofFn (eSplit (s₁, s₂)))).count i) N =
            ((countVec s₁).1 i).1
          rw [htake, hcnt]
          exact Nat.min_eq_left ((Finset.card_filter_le _ _).trans (by simp; omega))
        · intro j'
          change (match (splitByLens ls (List.drop ℓ (List.ofFn (eSplit (s₁, s₂)))))[j'.1]? with
            | some c => ⟨min (c.count i) N, _⟩ | none => ⟨0, _⟩) =
            chunkCountArr N R' m ls (List.ofFn s₂) j' i
          rw [hdrop]; rfl
      let P1 := multDist r ℓ
      let P2 := (iidDist r ls.sum).map (fun s => chunkCountArr N R' m ls (List.ofFn s))
      have hmap_eq :
          (iidDist r (ℓ + ls.sum)).map (fun s => chunkCountArr N (R' + 1) m (ℓ :: ls) (List.ofFn s)) =
          (ProbDist.prod P1 P2).map emb := by
        classical
        rw [← hprod_iid]
        apply probDist_ext; intro arr
        simp only [ProbDist.map, ProbDist.prod, P1, P2, multDist]
        have hL :
            ∑ s : Fin (ℓ + ls.sum) → Fin m,
              (if chunkCountArr N (R' + 1) m (ℓ :: ls) (List.ofFn s) = arr then
                ∑ p : (Fin ℓ → Fin m) × (Fin ls.sum → Fin m),
                  if eSplit p = s then (iidDist r ℓ).pmf p.1 * (iidDist r ls.sum).pmf p.2 else 0
               else 0) =
            ∑ p : (Fin ℓ → Fin m) × (Fin ls.sum → Fin m),
              if emb (countVec p.1, chunkCountArr N R' m ls (List.ofFn p.2)) = arr then
                (iidDist r ℓ).pmf p.1 * (iidDist r ls.sum).pmf p.2 else 0 := by
          calc _ = ∑ s, ∑ p, if chunkCountArr N (R' + 1) m (ℓ :: ls) (List.ofFn s) = arr ∧ eSplit p = s
                    then (iidDist r ℓ).pmf p.1 * (iidDist r ls.sum).pmf p.2 else 0 := by
                  refine Finset.sum_congr rfl fun s _ => by by_cases h : chunkCountArr N (R' + 1) m (ℓ :: ls) (List.ofFn s) = arr <;> simp [h]
            _ = ∑ p, ∑ s, if chunkCountArr N (R' + 1) m (ℓ :: ls) (List.ofFn s) = arr ∧ eSplit p = s
                    then (iidDist r ℓ).pmf p.1 * (iidDist r ls.sum).pmf p.2 else 0 := Finset.sum_comm
            _ = _ := by
                  refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.sum_eq_single (eSplit p)]
                  · simp [hfactor p]
                  · intro s _ hs; simp [Ne.symm hs]
                  · intro h; exact absurd (Finset.mem_univ _) h
        have hR :
            ∑ q : MultType m ℓ × (Fin R' → Fin m → Fin (N + 1)),
              (if emb q = arr then
                (∑ s₁ : Fin ℓ → Fin m, if countVec s₁ = q.1 then (iidDist r ℓ).pmf s₁ else 0) *
                (∑ s₂ : Fin ls.sum → Fin m, if chunkCountArr N R' m ls (List.ofFn s₂) = q.2 then (iidDist r ls.sum).pmf s₂ else 0)
               else 0) =
            ∑ p : (Fin ℓ → Fin m) × (Fin ls.sum → Fin m),
              if emb (countVec p.1, chunkCountArr N R' m ls (List.ofFn p.2)) = arr then
                (iidDist r ℓ).pmf p.1 * (iidDist r ls.sum).pmf p.2 else 0 := by
          calc _ = ∑ q, ∑ p : (Fin ℓ → Fin m) × (Fin ls.sum → Fin m),
                    if emb q = arr ∧ countVec p.1 = q.1 ∧ chunkCountArr N R' m ls (List.ofFn p.2) = q.2
                    then (iidDist r ℓ).pmf p.1 * (iidDist r ls.sum).pmf p.2 else 0 := by
                  refine Finset.sum_congr rfl fun q _ => ?_
                  rw [Fintype.sum_prod_type]
                  by_cases hq : emb q = arr
                  · simp only [hq, true_and, ↓reduceIte]
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun s₁ _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun s₂ _ => ?_
                    by_cases h1 : countVec s₁ = q.1 <;> by_cases h2 : chunkCountArr N R' m ls (List.ofFn s₂) = q.2 <;>
                      simp [h1, h2]
                  · simp [hq]
            _ = ∑ p : (Fin ℓ → Fin m) × (Fin ls.sum → Fin m), ∑ q,
                    if emb q = arr ∧ countVec p.1 = q.1 ∧ chunkCountArr N R' m ls (List.ofFn p.2) = q.2
                    then (iidDist r ℓ).pmf p.1 * (iidDist r ls.sum).pmf p.2 else 0 := Finset.sum_comm
            _ = _ := by
                  refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.sum_eq_single (countVec p.1, chunkCountArr N R' m ls (List.ofFn p.2))]
                  · simp
                  · intro q _ hq
                    have : ¬(countVec p.1 = q.1 ∧ chunkCountArr N R' m ls (List.ofFn p.2) = q.2) :=
                      fun h => hq (Prod.ext h.1.symm h.2.symm)
                    simp [this]
                  · intro h; exact absurd (Finset.mem_univ _) h
        convert hL.trans hR.symm
      rw [hmap_eq, shannonEntropy_map_injective _ _ hemb_inj, shannonEntropy_prod]
      have h2 := ih R' ls.sum hlen' rfl (by omega)
      simp only [List.map_cons, List.sum_cons, P1, P2, multEntropy] at h2 ⊢
      linarith

/-- Entropy of `runRouteCounts y` under `iidDist r y.1.1`. -/
theorem shannonEntropy_runRouteCounts {n m : ℕ} (r : ProbDist (Fin m)) (y : DelOut n) :
    shannonEntropy ((iidDist r y.1.1).map (runRouteCounts y)) =
      ((runs (List.ofFn y.2)).map (fun p => multEntropy r p.2)).sum := by
  have hlen : ((runs (List.ofFn y.2)).map Prod.snd).length ≤ n := by
    rw [List.length_map]
    exact (runs_length_le _).trans (by simp; omega)
  have hsum : ((runs (List.ofFn y.2)).map Prod.snd).sum = y.1.1 := by
    rw [runs_sum_length, List.length_ofFn]
  have hk : y.1.1 ≤ n := by omega
  have h := shannonEntropy_chunkCountArr r n ((runs (List.ofFn y.2)).map Prod.snd) n y.1.1 hlen hsum hk
  rw [List.map_map] at h
  exact h

/-! ### Deterministic trace reconstructions and routing-mask factorization -/

/-- Surviving route sequence type `DelRoute n m = Σ k : Fin (n + 1), Fin k.1 → Fin m`. -/
abbrev DelRoute (n m : ℕ) : Type := Σ k : Fin (n + 1), Fin k.1 → Fin m

/-- List of routes at surviving positions of mask `D`. -/
def applyMaskRoute {n m : ℕ} (u : Fin n → Fin m) (D : Fin n → Bool) : List (Fin m) :=
  ((List.finRange n).filter (fun i => D i)).map u

lemma length_applyMaskRoute {n m : ℕ} (u : Fin n → Fin m) (D : Fin n → Bool) :
    (applyMaskRoute u D).length = (Finset.univ.filter (fun i : Fin n => D i = true)).card := by
  unfold applyMaskRoute
  rw [List.length_map]
  have hnodup : ((List.finRange n).filter (fun i => D i)).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1; ext i; simp [List.mem_toFinset, List.mem_filter, List.mem_finRange]

lemma length_applyMaskRoute_le {n m : ℕ} (u : Fin n → Fin m) (D : Fin n → Bool) :
    (applyMaskRoute u D).length ≤ n := by
  rw [length_applyMaskRoute]
  exact (Finset.card_le_univ _).trans (by simp)

/-- Surviving route sequence in `DelRoute n m`. -/
def surviveRoute {n m : ℕ} (u : Fin n → Fin m) (D : Fin n → Bool) : DelRoute n m :=
  let l := applyMaskRoute u D
  ⟨⟨l.length, Nat.lt_succ_of_le (length_applyMaskRoute_le u D)⟩, fun i => l.get i⟩

lemma ofFn_surviveRoute {n m : ℕ} (u : Fin n → Fin m) (D : Fin n → Bool) :
    List.ofFn (surviveRoute u D).2 = applyMaskRoute u D := by
  unfold surviveRoute; dsimp only; exact List.ofFn_get _

/-- Branch-`i` output trace from routing vector `u` and survival mask `D`. -/
def branchTrace {n m : ℕ} (x : Word n) (u : Fin n → Fin m) (D : Fin n → Bool) :
    Fin m → DelOut n :=
  fun i => applyMaskOut x (fun t => D t && decide (u t = i))

/-- Deterministic reconstruction of `Y` from `(Z, S)`. -/
def reconstructY {n m : ℕ} (z : Fin m → DelOut n) (s : DelRoute n m) : DelOut n :=
  ⟨s.1, fun j =>
    let i := s.2 j
    let cnt := (Finset.univ.filter (fun j' : Fin s.1.1 => j' < j ∧ s.2 j' = i)).card
    if h : cnt < (z i).1.1 then (z i).2 ⟨cnt, h⟩ else false⟩

/-- Deterministic reconstruction of `Z` from `(Y, T)` via run-length replication. -/
def reconstructZ {n m : ℕ} (y : DelOut n) (T : Fin n → Fin m → Fin (n + 1)) :
    Fin m → DelOut n :=
  fun i =>
    let rs := runs (List.ofFn y.2)
    let l : List Bool := (List.finRange rs.length).flatMap fun j =>
      let b := rs[j].1
      let cnt := if h : j.1 < n then (T ⟨j.1, h⟩ i).1 else 0
      List.replicate cnt b
    if h : l.length ≤ n then
      ⟨⟨l.length, Nat.lt_succ_of_le h⟩, fun k => l.get k⟩
    else
      ⟨⟨0, Nat.zero_lt_succ n⟩, Fin.elim0⟩

/-- Helper: `reconstructY (branchTrace x u D) (surviveRoute u D) = applyMaskOut x D`. -/
lemma reconstructY_eq {n m : ℕ} (x : Word n) (u : Fin n → Fin m) (D : Fin n → Bool) :
    reconstructY (branchTrace x u D) (surviveRoute u D) = applyMaskOut x D := by
  suffices hlist : List.ofFn (reconstructY (branchTrace x u D) (surviveRoute u D)).2 =
      List.ofFn (applyMaskOut x D).2 by
    cases h1 : reconstructY (branchTrace x u D) (surviveRoute u D) with
    | mk k1 f1 =>
      cases h2 : applyMaskOut x D with
      | mk k2 f2 =>
        rw [h1, h2] at hlist
        have hk : k1 = k2 := by
          apply Fin.ext
          have := congr_arg List.length hlist
          simpa using this
        subst hk
        congr 1; funext j
        have := congr_arg (fun l : List Bool => l[j.1]?) hlist
        simpa [List.getElem?_ofFn] using this
  rw [ofFn_applyMaskOut]
  apply List.ext_getElem
  · simp [reconstructY, surviveRoute, applyMaskRoute, applyMask]
  · intro idx h1 h2
    simp only [List.getElem_ofFn]
    set filt := (List.finRange n).filter (fun t => D t)
    have hidx_filt : idx < filt.length := by simpa [applyMask] using h2
    set t₀ := filt[idx]'hidx_filt
    set i₀ := u t₀
    have hs_eq : (surviveRoute u D).2 ⟨idx, by simpa [reconstructY] using h1⟩ = i₀ := by
      simp [surviveRoute, applyMaskRoute, t₀, i₀, filt]
    set filt_i := (List.finRange n).filter (fun t => D t && decide (u t = i₀))
    have hfilt_i_eq : filt_i = filt.filter (fun t => decide (u t = i₀)) := by
      dsimp only [filt_i, filt]
      rw [List.filter_filter]
      refine List.filter_congr fun t _ => ?_
      simp [Bool.and_comm]
    set cnt := (Finset.univ.filter (fun j' : Fin (surviveRoute u D).1.1 =>
      j' < ⟨idx, by simpa [reconstructY] using h1⟩ ∧ (surviveRoute u D).2 j' = i₀)).card
    have hfilt_split : filt = filt.take idx ++ t₀ :: filt.drop (idx + 1) := by
      have h1' := List.take_append_drop idx filt
      have h2' : filt.drop idx = t₀ :: filt.drop (idx + 1) := List.drop_eq_getElem_cons hidx_filt
      rw [h2'] at h1'; exact h1'.symm
    have hcnt_eq : cnt = ((filt.take idx).filter (fun t => decide (u t = i₀))).length := by
      have htake_eq : filt.take idx = (List.finRange idx).map (fun j => filt[j.1]'(by omega)) := by
        apply List.ext_getElem
        · simp [Nat.min_eq_left hidx_filt.le]
        · intro k hk1 hk2; simp [List.getElem_take]
      rw [htake_eq, List.filter_map, List.length_map]
      have hnodup : ((List.finRange idx).filter ((fun t => decide (u t = i₀)) ∘ fun j => filt[j.1]'(by omega))).Nodup :=
        (List.nodup_finRange idx).filter _
      rw [← List.toFinset_card_of_nodup hnodup]
      dsimp only [cnt]
      refine Finset.card_bij (fun (j' : Fin (surviveRoute u D).1.1) hj' =>
        ⟨j'.1, (Finset.mem_filter.mp hj').2.1⟩) ?_ ?_ ?_
      · intro j' hj'
        have hj'' := (Finset.mem_filter.mp hj').2
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          Function.comp_apply, decide_eq_true_eq]
        simpa [surviveRoute, applyMaskRoute, filt] using hj''.2
      · intro j₁ _ j₂ _ h; exact Fin.ext (congr_arg (fun x : Fin idx => x.1) h)
      · intro k hk
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          Function.comp_apply, decide_eq_true_eq] at hk
        have hk_lt : k.1 < (surviveRoute u D).1.1 := by
          simp only [surviveRoute, applyMaskRoute, List.length_map]
          change k.1 < filt.length; omega
        refine ⟨⟨k.1, hk_lt⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨k.2, ?_⟩
        simpa [surviveRoute, applyMaskRoute, filt] using hk
    have hfilt_i_split : filt_i =
        (filt.take idx).filter (fun t => decide (u t = i₀)) ++
        t₀ :: (filt.drop (idx + 1)).filter (fun t => decide (u t = i₀)) := by
      rw [hfilt_i_eq]
      conv_lhs => rw [hfilt_split]
      rw [List.filter_append, List.filter_cons]
      simp [i₀]
    have hcnt_lt : cnt < (branchTrace x u D i₀).1.1 := by
      simp only [branchTrace, applyMaskOut, applyMask, List.length_map]
      change cnt < filt_i.length
      rw [hfilt_i_split, List.length_append, List.length_cons, hcnt_eq]; omega
    have hget_i : filt_i[cnt]'(by rw [hfilt_i_split, List.length_append, List.length_cons, hcnt_eq]; omega) = t₀ := by
      have h1' : filt_i[cnt]'(by rw [hfilt_i_split, List.length_append, List.length_cons, hcnt_eq]; omega) =
          ((filt.take idx).filter (fun t => decide (u t = i₀)) ++
            t₀ :: (filt.drop (idx + 1)).filter (fun t => decide (u t = i₀)))[cnt]'(by rw [List.length_append, List.length_cons, hcnt_eq]; omega) := by
        congr 1
      rw [h1', List.getElem_append_right (by rw [hcnt_eq])]
      simp [hcnt_eq]
    dsimp only [reconstructY]
    rw [hs_eq]
    change (if h : cnt < (branchTrace x u D i₀).1.1 then (branchTrace x u D i₀).2 ⟨cnt, h⟩ else false) =
      (applyMask x D)[idx]'h2
    rw [dif_pos hcnt_lt]
    simp only [branchTrace, applyMaskOut, applyMask, List.get_eq_getElem, List.getElem_map]
    change x (filt_i[cnt]'_) = x t₀
    rw [hget_i]

/-- Helper: `reconstructZ (applyMaskOut x D) (runRouteCounts (applyMaskOut x D) (surviveRoute u D).2) = branchTrace x u D`. -/
lemma reconstructZ_eq {n m : ℕ} (x : Word n) (u : Fin n → Fin m) (D : Fin n → Bool) :
    reconstructZ (applyMaskOut x D) (runRouteCounts (applyMaskOut x D) (by
      have h : (surviveRoute u D).1.1 = (applyMaskOut x D).1.1 := by
        simp [surviveRoute, applyMaskOut, length_applyMaskRoute, length_applyMask]
      exact fun j => (surviveRoute u D).2 ⟨j.1, h.symm ▸ j.2⟩)) = branchTrace x u D := by
  funext i
  set y := applyMaskOut x D
  set s' : Fin y.1.1 → Fin m := fun j =>
    (surviveRoute u D).2 ⟨j.1, by
      have h : (surviveRoute u D).1.1 = y.1.1 := by
        simp [y, surviveRoute, applyMaskOut, length_applyMaskRoute, length_applyMask]
      exact h.symm ▸ j.2⟩
  have hofFn_s' : List.ofFn s' = applyMaskRoute u D := by
    apply List.ext_getElem
    · simp [y, applyMaskOut, length_applyMask, length_applyMaskRoute]
    · intro k hk1 hk2; simp [s', surviveRoute, applyMaskRoute]
  set rs := runs (List.ofFn y.2)
  set chunks := splitByLens (rs.map Prod.snd) (List.ofFn s')
  have hchunks_len : chunks.length = rs.length := by simp [chunks, splitByLens_length]
  have hrs_le_n : rs.length ≤ n := (runs_length_le _).trans (by simp [y]; omega)
  let recL : List Bool := (List.finRange rs.length).flatMap fun j =>
    let b := rs[j].1
    let cnt := if h : j.1 < n then (runRouteCounts y s' ⟨j.1, h⟩ i).1 else 0
    List.replicate cnt b
  have hl_eq : recL = applyMask x (fun t => D t && decide (u t = i)) := by
    have hzip : recL = (rs.zip chunks).flatMap (fun ⟨(b, _), c⟩ => List.replicate (c.count i) b) := by
      have hzip_eq : rs.zip chunks =
          (List.finRange rs.length).map (fun j => (rs[j], chunks[j.1]'(by omega))) := by
        apply List.ext_getElem
        · simp [hchunks_len]
        · intro k hk1 hk2; simp
      rw [hzip_eq, List.flatMap_map]
      dsimp only [recL]
      congr 1; funext j
      have hj_lt_n : j.1 < n := lt_of_lt_of_le j.2 hrs_le_n
      rw [dif_pos hj_lt_n]
      have hget : chunks[j.1]? = some (chunks[j.1]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      have hrc : (runRouteCounts y s' ⟨j.1, hj_lt_n⟩ i).1 = min ((chunks[j.1]'(by omega)).count i) n := by
        unfold runRouteCounts; dsimp only
        change (match chunks[j.1]? with | some c => (⟨min (c.count i) n, _⟩ : Fin (n + 1)) | none => ⟨0, _⟩).1 = _
        rw [hget]
      rw [hrc]
      have hcnt_le : (chunks[j.1]'(by omega)).count i ≤ n := by
        have h1 := List.count_le_length (a := i) (l := chunks[j.1]'(by omega))
        have h2 := splitByLens_chunk_length_le (rs.map Prod.snd) (List.ofFn s')
          (chunks[j.1]'(by omega)) (List.getElem_mem (by rw [hchunks_len]; exact j.2))
        have h3 : (List.ofFn s').length ≤ n := by rw [List.length_ofFn]; omega
        omega
      rw [Nat.min_eq_left hcnt_le]
    rw [hzip]
    have hsum_rs : (List.ofFn s').length = (rs.map Prod.snd).sum := by
      rw [List.length_ofFn, runs_sum_length, List.length_ofFn]
    rw [← branchTrace_flatMap rs (List.ofFn s') hsum_rs i]
    rw [runs_flatMap_replicate, ofFn_applyMaskOut, hofFn_s']
    unfold applyMask applyMaskRoute
    have hzip_map : ∀ (l : List (Fin n)) (f : Fin n → Bool) (g : Fin n → Fin m),
        (l.map f).zip (l.map g) = l.map (fun a => (f a, g a)) := by
      intro l f g
      induction l with | nil => simp | cons a tl ih => simp [ih]
    have hz := hzip_map ((List.finRange n).filter (fun t => D t)) x u
    rw [hz, List.filter_map, List.map_map, List.filter_filter]
    congr 1
    refine List.filter_congr fun t _ => ?_
    simp [Bool.and_comm]
  have hlen_le : recL.length ≤ n := by rw [hl_eq]; exact length_applyMask_le _ _
  have hrec_eq : reconstructZ y (runRouteCounts y s') i =
      ⟨⟨recL.length, Nat.lt_succ_of_le hlen_le⟩, fun k => recL.get k⟩ := by
    unfold reconstructZ; dsimp only
    exact dif_pos hlen_le
  rw [hrec_eq]
  suffices hlist : List.ofFn (⟨⟨recL.length, Nat.lt_succ_of_le hlen_le⟩, fun k => recL.get k⟩ : DelOut n).2 =
      List.ofFn (branchTrace x u D i).2 by
    have hk : (⟨recL.length, Nat.lt_succ_of_le hlen_le⟩ : Fin (n + 1)) = (branchTrace x u D i).1 := by
      apply Fin.ext; have := congr_arg List.length hlist; simpa using this
    cases h2 : branchTrace x u D i with
    | mk k2 f2 =>
      rw [h2] at hk hlist
      subst hk; congr 1; funext j
      have := congr_arg (fun l : List Bool => l[j.1]?) hlist
      simpa [List.getElem?_ofFn] using this
  rw [List.ofFn_get, branchTrace, ofFn_applyMaskOut, hl_eq]

/-- Total output length of `branchTrace x u D` equals `(applyMaskOut x D).1.1`. -/
lemma totalLen_branchTrace {n m : ℕ} (x : Word n) (u : Fin n → Fin m) (D : Fin n → Bool) :
    ∑ i : Fin m, (branchTrace x u D i).1.1 = (applyMaskOut x D).1.1 := by
  simp only [branchTrace, applyMaskOut, length_applyMask]
  rw [← Finset.card_biUnion]
  · congr 1; ext t; simp
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      decide_eq_true_eq] at ht1 ht2
    exact hij (ht1.2.symm.trans ht2.2)

/-- Joint weight of route vector `u` and survival mask `D` under `(lam, p_)`. -/
noncomputable def wUD {n m : ℕ} (lam : ProbDist (Fin m)) (p_ : Fin m → ℝ)
    (u : Fin n → Fin m) (D : Fin n → Bool) : ℝ :=
  ∏ t : Fin n, lam.pmf (u t) * (if D t then p_ (u t) else 1 - p_ (u t))

lemma wUD_nonneg {n m : ℕ} (lam : ProbDist (Fin m)) (p_ : Fin m → ℝ)
    (hp_ : ∀ i, p_ i ∈ Set.Icc (0 : ℝ) 1) (u : Fin n → Fin m) (D : Fin n → Bool) :
    0 ≤ wUD lam p_ u D := by
  refine Finset.prod_nonneg fun t _ => mul_nonneg (lam.nonneg (u t)) ?_
  cases D t <;> simp [(hp_ (u t)).1, sub_nonneg.mpr (hp_ (u t)).2]

lemma sum_wUD_over_D {n m : ℕ} (lam : ProbDist (Fin m)) (p_ : Fin m → ℝ)
    (u : Fin n → Fin m) :
    ∑ D : Fin n → Bool, wUD lam p_ u D = (iidDist lam n).pmf u := by
  unfold wUD iidDist
  rw [← Fintype.prod_sum (fun t (b : Bool) => lam.pmf (u t) * (if b then p_ (u t) else 1 - p_ (u t)))]
  refine Finset.prod_congr rfl fun t _ => ?_
  simp; ring

lemma sum_wUD_over_u {n m : ℕ} (lam : ProbDist (Fin m)) (p_ : Fin m → ℝ)
    (D : Fin n → Bool) :
    ∑ u : Fin n → Fin m, wUD lam p_ u D = maskWeight (∑ i : Fin m, lam.pmf i * p_ i) D := by
  unfold wUD maskWeight
  rw [← Fintype.prod_sum (fun t (i : Fin m) => lam.pmf i * (if D t then p_ i else 1 - p_ i))]
  refine Finset.prod_congr rfl fun t _ => ?_
  cases D t
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_sub, mul_one, Finset.sum_sub_distrib, lam.sum_one]
  · simp

/-- Algebraic factorization: summing `wUD lam p_ u D` over `u` with a given surviving route
sequence `s` gives `maskWeight p D * (iidDist r |s|).pmf s`. -/
lemma sum_wUD_given_D_route {m : ℕ} (lam : ProbDist (Fin m)) (p_ : Fin m → ℝ)
    (r : ProbDist (Fin m)) (p : ℝ)
    (hp_def : p = ∑ i : Fin m, lam.pmf i * p_ i)
    (hr_def : ∀ i : Fin m, lam.pmf i * p_ i = p * r.pmf i) :
    ∀ (n : ℕ) (D : Fin n → Bool) (s : DelRoute n m),
      (∑ u : Fin n → Fin m, if surviveRoute u D = s then wUD lam p_ u D else 0) =
      if s.1.1 = (Finset.univ.filter (fun i : Fin n => D i = true)).card then
        maskWeight p D * (iidDist r s.1.1).pmf s.2
      else 0 := by
  intro n
  induction n with
  | zero =>
    intro D s
    have hcard : (Finset.univ.filter (fun i : Fin 0 => D i = true)).card = 0 := by simp
    have hs1 : s.1.1 = 0 := by omega
    rw [if_pos (hs1.trans hcard.symm)]
    rw [Fintype.sum_subsingleton _ Fin.elim0]
    have hsr : surviveRoute Fin.elim0 D = s := by
      cases s with
      | mk k f =>
        have hk : k = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
        subst hk
        simp only [surviveRoute, applyMaskRoute, List.finRange_zero, List.filter_nil, List.map_nil,
          List.length_nil]
        congr 1; funext j; exact Fin.elim0 j
    rw [if_pos hsr]
    have hs2 : (iidDist r s.1.1).pmf s.2 = 1 := by
      cases s with
      | mk k f =>
        have hk : k.1 = 0 := by omega
        simp [iidDist, hk]
    simp [wUD, maskWeight, hs2]
  | succ n ih =>
    intro D s
    let D' : Fin n → Bool := fun t => D t.succ
    let eU : (Fin m × (Fin n → Fin m)) ≃ (Fin (n + 1) → Fin m) :=
      { toFun := fun ⟨u₀, u'⟩ => Fin.cons u₀ u'
        invFun := fun u => (u 0, fun t => u t.succ)
        left_inv := fun ⟨_, _⟩ => by ext <;> simp
        right_inv := fun u => by funext t; refine Fin.cases (by simp) (fun _ => by simp) t }
    rw [← Equiv.sum_comp eU, Fintype.sum_prod_type]
    have hw_split : ∀ u₀ u', wUD lam p_ (eU (u₀, u')) D =
        (lam.pmf u₀ * (if D 0 then p_ u₀ else 1 - p_ u₀)) * wUD lam p_ u' D' := fun u₀ u' => by
      simp [wUD, eU, D', Fin.prod_univ_succ]
    have hmask_split : maskWeight p D = (if D 0 then p else 1 - p) * maskWeight p D' := by
      simp [maskWeight, D', Fin.prod_univ_succ]
    have hcard_split : (Finset.univ.filter (fun i : Fin (n + 1) => D i = true)).card =
        (if D 0 = true then 1 else 0) + (Finset.univ.filter (fun i : Fin n => D' i = true)).card := by
      rw [Fin.univ_succ, Finset.cons_eq_insert, Finset.filter_insert]
      have hnot : (0 : Fin (n + 1)) ∉ (Finset.univ.map ⟨Fin.succ, Fin.succ_injective n⟩).filter
          (fun i => D i = true) := by simp
      have hmap : ((Finset.univ.map ⟨Fin.succ, Fin.succ_injective n⟩).filter
          (fun i => D i = true)).card =
          (Finset.univ.filter (fun i : Fin n => D' i = true)).card := by
        rw [Finset.filter_map, Finset.card_map]; rfl
      by_cases h0 : D 0 = true
      · simp [h0, Finset.card_insert_of_notMem hnot, hmap]; omega
      · simp [h0, hmap]
    have hlist_split : ∀ u₀ u',
        applyMaskRoute (eU (u₀, u')) D =
        (if D 0 then [u₀] else []) ++ applyMaskRoute u' D' := fun u₀ u' => by
      unfold applyMaskRoute
      rw [List.finRange_succ, List.filter_cons]
      have hmap_f : ((List.finRange n).map Fin.succ).filter (fun i => D i) =
          ((List.finRange n).filter (fun i => D' i)).map Fin.succ := by
        rw [List.filter_map]; rfl
      cases h0 : D 0
      · simp [hmap_f, List.map_map, eU]
      · simp [hmap_f, List.map_map, eU]
    cases hD0 : D 0
    · simp only [hD0, Bool.false_eq_true, ↓reduceIte, zero_add] at hcard_split hmask_split
      by_cases hs_le : s.1.1 ≤ n
      · let s' : DelRoute n m := ⟨⟨s.1.1, Nat.lt_succ_of_le hs_le⟩, s.2⟩
        have hsr_iff : ∀ u₀ u', surviveRoute (eU (u₀, u')) D = s ↔ surviveRoute u' D' = s' := by
          intro u₀ u'
          have hhl : applyMaskRoute (eU (u₀, u')) D = applyMaskRoute u' D' := by
            simpa [hD0] using hlist_split u₀ u'
          constructor
          · intro h
            have h1 := congr_arg (fun r : DelRoute (n + 1) m => List.ofFn r.2) h
            rw [ofFn_surviveRoute, hhl] at h1
            cases s with
            | mk k f =>
              simp only [s']
              have hk : (surviveRoute u' D').1 = ⟨k.1, Nat.lt_succ_of_le hs_le⟩ := by
                apply Fin.ext; have := congr_arg List.length h1
                simpa [surviveRoute] using this
              cases hsr' : surviveRoute u' D' with
              | mk k' f' =>
                rw [hsr'] at hk
                subst hk
                congr 1; funext j
                have h2 := congr_arg (fun l : List (Fin m) => l[j.1]?) h1
                rw [← ofFn_surviveRoute u' D', hsr'] at h2
                simpa [List.getElem?_ofFn] using h2
          · intro h
            have h1 := congr_arg (fun r : DelRoute n m => List.ofFn r.2) h
            rw [ofFn_surviveRoute, ← hhl] at h1
            cases s with
            | mk k f =>
              simp only [s'] at h1
              have hk : (surviveRoute (eU (u₀, u')) D).1 = k := by
                apply Fin.ext; have := congr_arg List.length h1
                simpa [surviveRoute] using this
              cases hsr' : surviveRoute (eU (u₀, u')) D with
              | mk k' f' =>
                rw [hsr'] at hk
                subst hk
                congr 1; funext j
                have h2 := congr_arg (fun l : List (Fin m) => l[j.1]?) h1
                rw [← ofFn_surviveRoute (eU (u₀, u')) D, hsr'] at h2
                simpa [List.getElem?_ofFn] using h2
        have hstep : ∀ u₀, (∑ u', if surviveRoute (eU (u₀, u')) D = s then wUD lam p_ (eU (u₀, u')) D else 0) =
            (lam.pmf u₀ * (1 - p_ u₀)) * (∑ u', if surviveRoute u' D' = s' then wUD lam p_ u' D' else 0) := by
          intro u₀
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u' _ => ?_
          by_cases h : surviveRoute (eU (u₀, u')) D = s
          · rw [if_pos h, if_pos ((hsr_iff u₀ u').mp h), hw_split u₀ u', hD0]; simp
          · rw [if_neg h, if_neg (fun h' => h ((hsr_iff u₀ u').mpr h')), mul_zero]
        simp_rw [hstep, ← Finset.sum_mul, ih D' s']
        have hsum_u0 : ∑ u₀ : Fin m, lam.pmf u₀ * (1 - p_ u₀) = 1 - p := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, lam.sum_one, ← hp_def]
        rw [hsum_u0, hcard_split, hmask_split]
        by_cases hcard : s.1.1 = (Finset.univ.filter (fun i : Fin n => D' i = true)).card
        · simp only [s', hcard, ↓reduceIte]; ring
        · simp only [s', hcard, ↓reduceIte, mul_zero]
      · have hne : s.1.1 ≠ (Finset.univ.filter (fun i : Fin (n + 1) => D i = true)).card := by
          rw [hcard_split]
          have : (Finset.univ.filter (fun i : Fin n => D' i = true)).card ≤ n :=
            (Finset.card_le_univ _).trans (by simp)
          omega
        rw [if_neg hne]
        apply Finset.sum_eq_zero; intro u₀ _
        apply Finset.sum_eq_zero; intro u' _
        have hsr_ne : surviveRoute (eU (u₀, u')) D ≠ s := by
          intro h
          have h1 := congr_arg (fun r : DelRoute (n + 1) m => r.1.1) h
          have h2 : (surviveRoute (eU (u₀, u')) D).1.1 =
              (Finset.univ.filter (fun i : Fin (n + 1) => D i = true)).card :=
            length_applyMaskRoute _ _
          omega
        simp [hsr_ne]
    · simp only [hD0, ↓reduceIte] at hcard_split hmask_split
      cases s with
      | mk ks fs =>
        cases ks with
        | mk ksv hksv =>
          cases ksv with
          | zero =>
            have hne : (0 : ℕ) ≠ (Finset.univ.filter (fun i : Fin (n + 1) => D i = true)).card := by omega
            change _ = if (0 : ℕ) = (Finset.univ.filter (fun i : Fin (n + 1) => D i = true)).card then _ else 0
            rw [if_neg hne]
            apply Finset.sum_eq_zero; intro u₀ _
            apply Finset.sum_eq_zero; intro u' _
            have hsr_ne : surviveRoute (eU (u₀, u')) D ≠ ⟨⟨0, hksv⟩, fs⟩ := by
              intro h
              have h1 := congr_arg (fun r : DelRoute (n + 1) m => r.1.1) h
              dsimp only at h1
              have h2 : (surviveRoute (eU (u₀, u')) D).1.1 =
                  (Finset.univ.filter (fun i : Fin (n + 1) => D i = true)).card :=
                length_applyMaskRoute _ _
              omega
            rw [if_neg hsr_ne]
          | succ k' =>
            have hk'_le : k' ≤ n := by omega
            let s₀ : Fin m := fs 0
            let s' : DelRoute n m := ⟨⟨k', Nat.lt_succ_of_le hk'_le⟩, fun j => fs j.succ⟩
            let s_cur : DelRoute (n + 1) m := ⟨⟨k' + 1, hksv⟩, fs⟩
            have hsr_iff : ∀ u₀ u',
                surviveRoute (eU (u₀, u')) D = s_cur ↔ u₀ = s₀ ∧ surviveRoute u' D' = s' := by
              intro u₀ u'
              have hhl : applyMaskRoute (eU (u₀, u')) D = u₀ :: applyMaskRoute u' D' := by
                simpa [hD0] using hlist_split u₀ u'
              constructor
              · intro h
                have h1 := congr_arg (fun r : DelRoute (n + 1) m => List.ofFn r.2) h
                rw [ofFn_surviveRoute, hhl] at h1
                have hu0 : u₀ = s₀ := by
                  have h0 := congr_arg (fun l : List (Fin m) => l[0]?) h1
                  simpa [s_cur, s₀] using h0
                refine ⟨hu0, ?_⟩
                have htl : applyMaskRoute u' D' = List.ofFn s'.2 := by
                  apply List.ext_getElem
                  · have := congr_arg List.length h1
                    simp [s_cur, s'] at this ⊢; omega
                  · intro j hj1 hj2
                    have hj := congr_arg (fun l : List (Fin m) => l[j + 1]?) h1
                    simp only [List.getElem?_cons_succ, List.getElem?_ofFn] at hj
                    rw [List.getElem?_eq_getElem hj1] at hj
                    have hlt : j + 1 < k' + 1 := by simp [s'] at hj2; omega
                    rw [dif_pos hlt] at hj
                    simpa [s'] using Option.some.inj hj
                cases hsr' : surviveRoute u' D' with
                | mk k1 f1 =>
                  have h1' : List.ofFn f1 = List.ofFn s'.2 := by
                    rw [← htl, ← ofFn_surviveRoute u' D', hsr']
                  have hk1 : k1 = s'.1 := by
                    apply Fin.ext; have := congr_arg List.length h1'; simpa [s'] using this
                  subst hk1
                  congr 1; funext j
                  have := congr_arg (fun l : List (Fin m) => l[j.1]?) h1'
                  simpa [List.getElem?_ofFn] using this
              · rintro ⟨rfl, h'⟩
                have h1 := congr_arg (fun r : DelRoute n m => List.ofFn r.2) h'
                rw [ofFn_surviveRoute] at h1
                have hof : List.ofFn (surviveRoute (eU (s₀, u')) D).2 = List.ofFn s_cur.2 := by
                  rw [ofFn_surviveRoute, hhl, h1]
                  apply List.ext_getElem
                  · simp [s_cur, s']
                  · intro j hj1 hj2
                    cases j with
                    | zero => simp [s_cur, s₀]
                    | succ j' =>
                      simp only [List.getElem_cons_succ, List.getElem_ofFn, s_cur, s']
                      rfl
                cases hsr' : surviveRoute (eU (s₀, u')) D with
                | mk k1 f1 =>
                  rw [hsr'] at hof
                  have hk1 : k1 = s_cur.1 := by
                    apply Fin.ext; have := congr_arg List.length hof; simpa [s_cur] using this
                  subst hk1
                  congr 1; funext j
                  have := congr_arg (fun l : List (Fin m) => l[j.1]?) hof
                  rw [List.getElem?_ofFn, List.getElem?_ofFn, dif_pos j.2, dif_pos j.2] at this
                  exact Option.some.inj this
            have hstep : ∀ u₀,
                (∑ u', if surviveRoute (eU (u₀, u')) D = s_cur then wUD lam p_ (eU (u₀, u')) D else 0) =
                if u₀ = s₀ then
                  (lam.pmf s₀ * p_ s₀) * (∑ u', if surviveRoute u' D' = s' then wUD lam p_ u' D' else 0)
                else 0 := by
              intro u₀
              by_cases hu : u₀ = s₀
              · subst hu
                simp only [↓reduceIte, Finset.mul_sum]
                refine Finset.sum_congr rfl fun u' _ => ?_
                by_cases h : surviveRoute (eU (s₀, u')) D = s_cur
                · rw [if_pos h, if_pos ((hsr_iff s₀ u').mp h).2, hw_split s₀ u', hD0]; simp
                · rw [if_neg h, if_neg (fun h' => h ((hsr_iff s₀ u').mpr ⟨rfl, h'⟩)), mul_zero]
              · simp only [hu, ↓reduceIte]
                apply Finset.sum_eq_zero; intro u' _
                have hne : surviveRoute (eU (u₀, u')) D ≠ s_cur :=
                  fun h => hu ((hsr_iff u₀ u').mp h).1
                rw [if_neg hne]
            change ∑ u₀, ∑ u', (if surviveRoute (eU (u₀, u')) D = s_cur then wUD lam p_ (eU (u₀, u')) D else 0) = _
            simp_rw [hstep]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [ih D' s', hr_def s₀]
            have hcard_iff : k' + 1 = (Finset.univ.filter (fun i : Fin (n + 1) => D i = true)).card ↔
                k' = (Finset.univ.filter (fun i : Fin n => D' i = true)).card := by
              rw [hcard_split]; omega
            by_cases hc : k' + 1 = (Finset.univ.filter (fun i : Fin (n + 1) => D i = true)).card
            · have hc' : k' = (Finset.univ.filter (fun i : Fin n => D' i = true)).card :=
                hcard_iff.mp hc
              rw [if_pos hc, if_pos hc', hmask_split]
              have hiid : (iidDist r (k' + 1)).pmf fs = r.pmf s₀ * (iidDist r k').pmf s'.2 := by
                simp [iidDist, s₀, s', Fin.prod_univ_succ]
              rw [hiid]; ring
            · have hc' : k' ≠ (Finset.univ.filter (fun i : Fin n => D' i = true)).card :=
                fun h => hc (hcard_iff.mpr h)
              rw [if_neg hc, if_neg hc', mul_zero]

end InfoTheory.PaperProofs.DeletionChannelCapacityBounds
