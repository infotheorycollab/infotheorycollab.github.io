import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.Rectangle

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

theorem AlternatingProtocol.prefix_castLE {X Y : Type*} {T k m : ℕ}
    (p : AlternatingProtocol X Y T) (x : X) (y : Y)
    (hkm : k ≤ m) (hm : m ≤ T) (i : Fin k) :
    p.prefix x y m hm (Fin.castLE hkm i) = p.prefix x y k (hkm.trans hm) i := by
  induction m with
  | zero => exact Fin.elim0 (Fin.castLE hkm i)
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with he | hl
    · subst k
      rfl
    · rw [AlternatingProtocol.prefix]
      exact (Fin.lastCases_castSucc (Fin.castLE (Nat.le_of_lt_succ hl) i)).trans
        (ih (Nat.le_of_lt_succ hl) (Nat.le_of_succ_le hm))

theorem AlternatingProtocol.transcript_step {X Y : Type*} {T : ℕ}
    (p : AlternatingProtocol X Y T) (x : X) (y : Y) (t : Fin T) :
    p.transcript x y t =
      if t.val % 2 = 0 then p.alice t x (fun j => p.transcript x y (Fin.castLE t.isLt.le j))
      else p.bob t y (fun j => p.transcript x y (Fin.castLE t.isLt.le j)) := by
  have h := p.prefix_castLE x y t.isLt le_rfl (Fin.last t.val)
  change p.transcript x y t = _ at h
  rw [h, AlternatingProtocol.prefix]
  simp only [Fin.lastCases_last]
  have he : (fun j => p.transcript x y (Fin.castLE t.isLt.le j)) =
      p.prefix x y t.val t.isLt.le :=
    funext fun j => p.prefix_castLE x y t.isLt.le le_rfl j
  rw [he]

def AlternatingProtocol.noiseless {X Y : Type*} {T : ℕ}
    (p : AlternatingProtocol X Y T) : NoiselessStrategy X Y T T (fun _ => false) where
  schedule t := decide (t.val.val % 2 ≠ 0)
  alice t x history := p.alice t.val x (fun i => history ⟨⟨Fin.castLE t.val.isLt.le i, rfl⟩, i.isLt⟩)
  bob t y history := p.bob t.val y (fun i => history ⟨⟨Fin.castLE t.val.isLt.le i, rfl⟩, i.isLt⟩)
  decodeAlice _ trace i := trace ⟨i, rfl⟩
  decodeBob _ trace i := trace ⟨i, rfl⟩

theorem AlternatingProtocol.noiseless_transcript {X Y : Type*} {T : ℕ}
    (p : AlternatingProtocol X Y T) (x : X) (y : Y) :
    p.noiseless.transcript x y = fun t => p.transcript x y t.val := by
  apply p.noiseless.trace_unique x y (p.noiseless.transcript_follows x y)
  intro t
  by_cases h : t.val.val % 2 = 0
  · simpa [AlternatingProtocol.noiseless, h] using p.transcript_step x y t.val
  · have h' : t.val.val % 2 = 1 := by omega
    simpa [AlternatingProtocol.noiseless, h'] using p.transcript_step x y t.val

theorem AlternatingProtocol.prefix_rectangle {X Y : Type*} {T k : ℕ}
    (p : AlternatingProtocol X Y T) (hk : k ≤ T) (bits : Fin k → Bool) :
    ∃ A : Set X, ∃ B : Set Y,
      {xy : X × Y | p.prefix xy.1 xy.2 k hk = bits} = A ×ˢ B := by
  obtain ⟨A, B, he⟩ := p.noiseless.prefix_rectangle
    (fun i : DeliveredBefore (fun _ : Fin T => false) k => bits ⟨i.val.val.val, i.property⟩)
  refine ⟨A, B, ?_⟩
  rw [← he]
  ext xy
  change p.prefix xy.1 xy.2 k hk = bits ↔
    ∀ i : DeliveredBefore (fun _ : Fin T => false) k,
      p.noiseless.transcript xy.1 xy.2 i.val = bits ⟨i.val.val.val, i.property⟩
  rw [p.noiseless_transcript xy.1 xy.2]
  constructor
  · intro h i
    have hi := p.prefix_castLE xy.1 xy.2 hk le_rfl ⟨i.val.val.val, i.property⟩
    exact hi.trans (congrFun h _)
  · intro h
    funext j
    exact (p.prefix_castLE xy.1 xy.2 hk le_rfl j).symm.trans
      (h ⟨⟨Fin.castLE hk j, rfl⟩, j.isLt⟩)

/-- Prescribing both the ideal and the simulation prefix still gives an
input rectangle. This applies to the complete tree as the ideal protocol. -/
theorem simultaneous_prefix_rectangle {X Y : Type*} {T N k j : ℕ}
    {mask : Fin N → Bool} (p : AlternatingProtocol X Y T)
    (s : NoiselessStrategy X Y T N mask) (hk : k ≤ T) (path : Fin k → Bool)
    (bits : DeliveredBefore mask j → Bool) :
    ∃ A : Set X, ∃ B : Set Y,
      {xy : X × Y | p.prefix xy.1 xy.2 k hk = path ∧
        ∀ i : DeliveredBefore mask j, s.transcript xy.1 xy.2 i.val = bits i} = A ×ˢ B := by
  obtain ⟨A₀, B₀, h₀⟩ := p.prefix_rectangle hk path
  obtain ⟨A₁, B₁, h₁⟩ := s.prefix_rectangle bits
  refine ⟨A₀ ∩ A₁, B₀ ∩ B₁, ?_⟩
  ext xy
  change xy ∈ {xy : X × Y | p.prefix xy.1 xy.2 k hk = path} ∧
      xy ∈ {xy : X × Y | ∀ i : DeliveredBefore mask j, s.transcript xy.1 xy.2 i.val = bits i} ↔ _
  rw [h₀, h₁]
  simp only [Set.mem_prod, Set.mem_inter_iff]
  tauto

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
