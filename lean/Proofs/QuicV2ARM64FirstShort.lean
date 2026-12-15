import Requirements.QuicV2ARM64FirstShort
import Proofs.QuicV2ARM64Prologue
import Proofs.QuicV2ARM64FirstTruncated

namespace Quic.V2.ARM64
open Arm64

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

private def putSave (s : State) (m : Memory) (entry : BitVec 5 × Word) : Memory :=
  m.write64 (frameBase s + entry.2) (s.readReg64 (.gpr entry.1))

private theorem listStable (s : State) (m : Memory) (saved : List (BitVec 5 × Word)) (a : Word)
    (outside : ∀ p ∈ saved, ∀ i < 8, a ≠ frameBase s + p.2 + BitVec.ofNat 64 i) :
    (saved.foldl (putSave s) m).cells a = m.cells a := by
  induction saved generalizing m with
  | nil => rfl
  | cons p tail ih =>
    rw [List.foldl_cons, ih _ (fun q qh => outside q (List.mem_cons_of_mem _ qh))]
    exact Quic.Vget.ARM64.stableCell m (frameBase s + p.2) a (s.readReg64 (.gpr p.1))
      (outside p (List.mem_cons_self ..))

theorem frameOutside (s : State) (a : Word)
    (outside : ∀ i < 96, a ≠ Quic.Vget.relativeAddress (frameBase s) i) :
    (frameMemory s).cells a = s.mem.cells a := by
  apply listStable
  intro ⟨r, p⟩ occurs j hj
  have off : p.toNat ≤ 88 := by
    simp only [saveOrder, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at occurs
    rcases occurs with h | h | h | h | h | h | h | h | h | h | h | h <;>
      rcases h with ⟨_, rfl⟩ <;> decide
  have far := outside (p.toNat + j) (by omega)
  simpa only [Quic.Vget.relativeAddress, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.add_assoc] using far

theorem equalRead64 {m n : Memory} (p : Word)
    (stable : ∀ i < 8, m.cells (p + BitVec.ofNat 64 i) = n.cells (p + BitVec.ofNat 64 i)) :
    m.read64 p = n.read64 p := by
  simp only [Memory.read64, Memory.read8, stable 0 (by decide), stable 1 (by decide),
    stable 2 (by decide), stable 3 (by decide), stable 4 (by decide), stable 5 (by decide),
    stable 6 (by decide), stable 7 (by decide)]

theorem relativeWordApart (base : Word) (p q : Nat)
    (hp : p ≤ 136) (hq : q ≤ 136) (dist : p + 8 ≤ q ∨ q + 8 ≤ p) :
    Quic.Vget.Apart (base + BitVec.ofNat 64 p) 8 (base + BitVec.ofNat 64 q) 8 := by
  intro i hi j hj eq
  have offsets : BitVec.ofNat 64 (p + i) = BitVec.ofNat 64 (q + j) := by
    have twice := congrArg (· - base) eq
    unfold Quic.Vget.relativeAddress at twice
    have norm (p i : Nat) :
        base + BitVec.ofNat 64 p + BitVec.ofNat 64 i - base = BitVec.ofNat 64 (p + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm base, BitVec.add_sub_cancel]
    exact (norm p i).symm.trans (twice.trans (norm q j))
  have n := congrArg BitVec.toNat offsets
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p + i < 2^64),
    Nat.mod_eq_of_lt (by omega : q + j < 2^64)] at n
  omega

theorem read64_write64 (m : Memory) (p v : BitVec 64) : (m.write64 p v).read64 p = v := by
  simp only [Memory.read64, Memory.write64, Memory.read8, Memory.write8]
  simp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [BitVec.getElem_append, BitVec.getElem_extractLsb']
  all_goals repeat (rw [BitVec.getElem_append]; simp)
  all_goals simp [BitVec.getElem_extractLsb']

private def SavePair (p q : BitVec 5 × Word) : Prop :=
  p.2.toNat ≤ 88 ∧ q.2.toNat ≤ 88 ∧ p.2.toNat + 8 ≤ q.2.toNat

private instance (p q : BitVec 5 × Word) : Decidable (SavePair p q) := by
  unfold SavePair
  infer_instance

private theorem savePairs : saveOrder.Pairwise SavePair := by decide

private theorem listRead (s : State) (m : Memory) (saved : List (BitVec 5 × Word))
    (order : saved.Pairwise SavePair) (r : BitVec 5) (off : Word) (present : (r, off) ∈ saved) :
    (saved.foldl (putSave s) m).read64 (frameBase s + off) = s.readReg64 (.gpr r) := by
  induction saved generalizing m with
  | nil => simp at present
  | cons p tail ih =>
    obtain ⟨beforeRest, rest⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp present with head | later
    · subst p
      rw [List.foldl_cons]
      have same : (tail.foldl (putSave s) (putSave s m (r, off))).read64 (frameBase s + off) =
          (putSave s m (r, off)).read64 (frameBase s + off) := by
        apply equalRead64
        intro i hi
        apply listStable
        intro q hq j hj
        obtain ⟨pBound, qBound, distance⟩ := beforeRest q hq
        change off.toNat ≤ 88 at pBound
        change off.toNat + 8 ≤ q.2.toNat at distance
        have separate := relativeWordApart (frameBase s) off.toNat q.2.toNat
          (by omega) (by omega) (.inl distance) i hi j hj
        simpa only [Quic.Vget.relativeAddress, BitVec.ofNat_toNat] using separate
      exact same.trans (read64_write64 m (frameBase s + off) (s.readReg64 (.gpr r)))
    · exact ih (putSave s m p) rest later

theorem frameRestore (s : State) (r : BitVec 5) (off : Word) (present : (r, off) ∈ savedRegisters) :
    (frameMemory s).read64 (frameBase s + off) = s.readReg64 (.gpr r) := by
  apply listRead s s.mem saveOrder savePairs r off
  simp only [savedRegisters, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [h] <;> decide

theorem frameSpan (s : State) (ptr : Word) (n : Nat)
    (apart : Quic.Vget.Apart ptr n (frameBase s) 144) :
    ∀ i < n, (frameMemory s).cells (Quic.Vget.relativeAddress ptr i) =
      s.mem.cells (Quic.Vget.relativeAddress ptr i) := by
  intro i hi
  apply frameOutside
  intro j hj
  exact apart i hi j (by omega)

theorem frameImage (s : State) (base : Word) (image : List (BitVec 32))
    (loaded : ∀ i : Fin image.length,
      let p := base + BitVec.ofNat 64 (4 * i.val)
      p.toNat % 4 = 0 ∧ s.mem.canExec p 4 = true ∧ s.mem.read32 p = image[i.val])
    (apart : Quic.Vget.Apart base (4 * image.length) (frameBase s) 96) :
    ∀ i : Fin image.length,
      let p := base + BitVec.ofNat 64 (4 * i.val)
      p.toNat % 4 = 0 ∧ (frameMemory s).canExec p 4 = true ∧
        (frameMemory s).read32 p = image[i.val] := by
  intro i
  let p := base + BitVec.ofNat 64 (4 * i.val)
  have ⟨aligned, executable, stored⟩ := loaded i
  change s.mem.canExec p 4 = true at executable
  change s.mem.read32 p = image[i.val] at stored
  change p.toNat % 4 = 0 ∧ (frameMemory s).canExec p 4 = true ∧
    (frameMemory s).read32 p = image[i.val]
  have stable (j : Nat) (hj : j < 4) :
      (frameMemory s).cells (p + BitVec.ofNat 64 j) = s.mem.cells (p + BitVec.ofNat 64 j) := by
    apply frameOutside
    intro k hk
    have index := i.isLt
    simpa only [p, Quic.Vget.relativeAddress, BitVec.ofNat_add, BitVec.add_assoc]
      using apart (4 * i.val + j) (by omega) k hk
  obtain ⟨perm, _⟩ := Quic.Vget.ARM64.stableAll p 4 stable
  refine ⟨aligned, ?_, ?_⟩
  · simpa only [Memory.canExec, perm] using executable
  · simpa only [Memory.read32, Memory.read8, stable 0 (by decide), stable 1 (by decide),
      stable 2 (by decide), stable 3 (by decide)] using stored

private theorem frameCountRead (s : State) (a n : Nat) (range : n ≤ 8)
    (hi : 96 ≤ a) (lo : a ≤ 136) :
    ∀ i < n, (frameMemory s).cells (frameBase s + BitVec.ofNat 64 a + BitVec.ofNat 64 i) =
      s.mem.cells (frameBase s + BitVec.ofNat 64 a + BitVec.ofNat 64 i) := by
  intro i hi'
  apply frameOutside
  intro j hj equal
  have h := congrArg (· - frameBase s) equal
  change frameBase s + BitVec.ofNat 64 a + BitVec.ofNat 64 i - frameBase s =
    frameBase s + BitVec.ofNat 64 j - frameBase s at h
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm (frameBase s),
    BitVec.add_sub_cancel, BitVec.add_comm (frameBase s), BitVec.add_sub_cancel] at h
  have nat := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a + i < 2^64),
    Nat.mod_eq_of_lt (by omega : j < 2^64)] at nat
  omega

private theorem apartScratch (s : State) (a : Word) (n : Nat)
    (separate : Quic.Vget.Apart a n (frameBase s) 144) :
    Quic.Vget.Apart (frameBase s + 112) 16 a n := by
  intro i hi j hj eq
  apply separate j hj (112 + i) (by omega)
  simpa only [Quic.Vget.relativeAddress, BitVec.ofNat_add, BitVec.add_assoc] using eq.symm

theorem alignedNat (s : State) (h : s.sp.toNat % 16 = 0) : s.spAligned = true := by
  unfold State.spAligned
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  have mask (n : Nat) : n &&& 15 = n % 16 := Nat.and_two_pow_sub_one_eq_mod n 4
  simpa only [BitVec.toNat_and, BitVec.toNat_ofNat, mask] using h

theorem start_frame (base : Word) (s : State) (e : FirstShortEntry base s) :
    ∃ p, platform p = platform s ∧ FetchedReturn (program base) s (prologueTrace base s) p ∧
      p.sp = frameBase s ∧ p.mem = frameMemory s ∧
      p.readReg64 (.gpr 0) = entryWire s ∧ p.readReg64 (.gpr 1) = entryCount s ∧
      p.readReg64 (.gpr 2) = entryOut s ∧ p.mem.read64 (p.readReg64 (.gpr 1)) = wireExtent s ∧
      FirstLeafEntry base p := by
  obtain ⟨p, kept, prologue, pc, running, sp, _, memory, regs⟩ := prologue_fetched base s e.toPrologueEntry
  have wire : p.readReg64 (.gpr 0) = entryWire s := regs 0 (by decide)
  have count : p.readReg64 (.gpr 1) = entryCount s := regs 1 (by decide)
  have originalCount : p.mem.read64 (p.readReg64 (.gpr 1)) = wireExtent s := by
    rw [count, memory]
    exact equalRead64 _ (frameSpan s _ _ e.frameCount)
  have readableCount : p.mem.canRead (p.readReg64 (.gpr 1)) 8 = true := by
    rw [count, memory]
    obtain ⟨perm, lazy⟩ := Quic.Vget.ARM64.stableAll (entryCount s) 8 (frameSpan s _ _ e.frameCount)
    unfold Memory.canRead
    rw [perm, lazy]
    exact e.countReadable
  have leaf : FirstLeafEntry base p := by
    refine ⟨⟨pc, running, ?_, readableCount⟩, ?_, e.leafCode, ?_, e.linkAligned, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      simpa only [memory] using frameImage s base words e.image e.separate i
    · intro i
      apply (show p.mem = frameMemory s from memory) ▸ frameImage s (base - 57008)
        Quic.Vget.ARM64.words e.leafImage ?_ i
      intro j hj k hk
      exact e.frameCode j (by simpa [Quic.Vget.ARM64.imageBytes, Quic.Vget.ARM64.words,
        Program.wordToBytesLE] using hj) k (by omega)
    · simpa only [sp] using e.frameAligned
    · simpa only [wire, originalCount] using e.wire
    · simpa only [count] using e.count
    · simpa only [sp] using e.scratch
    · simpa only [sp] using apartScratch s _ _ e.frameCode
    · simpa only [sp, wire, originalCount] using apartScratch s _ _ e.frameWire
    · simpa only [sp, count] using apartScratch s _ _ e.frameCount
    · intro i hi
      rw [originalCount] at hi
      rw [wire, memory]
      have cell := frameSpan s _ _ e.frameWire i (by omega)
      obtain ⟨perm, lazy⟩ := Quic.Vget.ARM64.stableAll (Quic.Vget.relativeAddress (entryWire s) i) 1
        (m := frameMemory s) (n := s.mem) (by
          intro j hj
          have h : j = 0 := by omega
          subst j
          simpa using cell)
      unfold Memory.canRead
      rw [perm, lazy]
      exact e.wireReadable i hi
    · rw [memory, sp]
      have stable := frameCountRead s 112 8 (by decide) (by decide) (by decide)
      obtain ⟨perm, _⟩ := Quic.Vget.ARM64.stableAll (frameBase s + 112#64) 8 stable
      change (frameMemory s).canWrite (frameBase s + 112#64) 8 = true
      simpa only [Memory.canWrite, perm] using e.writeWidth
    · rw [memory, sp]
      have stable := frameCountRead s 120 8 (by decide) (by decide) (by decide)
      obtain ⟨perm, _⟩ := Quic.Vget.ARM64.stableAll (frameBase s + 120#64) 8 stable
      have atSlot : Quic.Vget.relativeAddress (frameBase s + 112) 8 = frameBase s + 120#64 := by
        simp [Quic.Vget.relativeAddress, BitVec.add_assoc]
      rw [atSlot]
      simpa only [Memory.canWrite, perm] using e.writeValue
  exact ⟨p, kept, prologue, sp, memory, wire, count, regs 2 (by decide), originalCount, leaf⟩

theorem first_short_fetched : FirstShortExpected := by
  intro base s e short
  obtain ⟨p, _, prologue, sp, memory, wire, count, _, originalCount, leaf⟩ := start_frame base s e
  have shortHere : ¬ (p.mem.read64 (p.readReg64 (.gpr 1)) ≠ 0 ∧
      Quic.Vget.width (p.mem.read64 (p.readReg64 (.gpr 1))) p.mem.read8
        (p.readReg64 (.gpr 0)) ≤ (p.mem.read64 (p.readReg64 (.gpr 1))).toNat) := by
    rw [originalCount, wire, memory]
    intro ⟨nonzero, available⟩
    have above : 0 < (wireExtent s).toNat := by
      by_cases zero : (wireExtent s).toNat = 0
      · exact False.elim (nonzero (BitVec.eq_of_toNat_eq (by simpa using zero)))
      · omega
    have same := frameSpan s _ _ e.frameWire 0 above
    have atFirst : (frameMemory s).read8 (entryWire s) = s.mem.read8 (entryWire s) := by
      change (frameMemory s).cells (entryWire s + 0#64) = s.mem.cells (entryWire s + 0#64) at same
      simp only [BitVec.add_zero] at same
      simp only [Memory.read8, same]
    apply short
    exact ⟨nonzero, by simpa only [Quic.Vget.width, atFirst] using available⟩
  have saves (r : BitVec 5) (off : Word) (here : (r, off) ∈ savedRegisters) :
      p.mem.canRead (p.sp + off) 8 = true := by
    rw [memory, sp]
    exact e.savesReadable r off here
  obtain ⟨q, t, u, nested, reject, ret, alive, finalMem, stack, status, restore⟩ :=
    first_truncated base p leaf saves (alignedNat p (by simpa only [sp] using e.frameAligned)) shortHere
  refine ⟨p, q, t, u, prologue, nested, by simpa only [sp] using reject, ?_,
    alive, finalMem.trans memory, ?_, status, ?_, ?_⟩
  · rw [ret, memory, sp]
    exact frameRestore s 30 8 (by decide)
  · rw [stack, sp]
    exact BitVec.sub_add_cancel _ _
  · intro r off present
    rw [restore r off present, memory, sp]
    exact frameRestore s r off present
  · intro i hi
    rw [finalMem, memory]
    exact frameSpan s _ _ e.frameOut i hi

#print axioms first_short_fetched

end Quic.V2.ARM64
