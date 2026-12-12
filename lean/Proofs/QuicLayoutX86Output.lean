import Proofs.QuicLayoutX86Run

namespace Quic.Layout.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private def writeWords (m : Mem) (p : Address) : List Address → Mem
  | [] => m
  | v :: rest => writeWords (m.writeSize .q p v) (p + 8) rest

private theorem writeNByte (m : Mem) (p v : Address) (length i : Nat)
    (inside : i < length) (bound : length ≤ 8) :
    (m.writeN p v length).read (p + BitVec.ofNat 64 i) = (v >>> (8*i)).setWidth 8 := by
  induction length generalizing m p v i with
  | zero => omega
  | succ n ih =>
    change ((m.write p (v.setWidth 8)).writeN (p + 1) (v >>> 8) n).read _ = _
    cases i with
    | zero =>
      rw [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero _,
        writeNOutside _ _ _ _ _ (fun j hj eq => by bv_omega), Mem.read_write_same]
      rfl
    | succ k =>
      rw [show p + BitVec.ofNat 64 (k + 1) = p + 1 + BitVec.ofNat 64 k by bv_omega,
        ih _ _ _ _ (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2
      omega

private theorem readWordByte (m : Mem) (p v : Address) (i : Nat) (inside : i < 8) :
    (m.writeSize .q p v).read (p + BitVec.ofNat 64 i) = v.extractLsb' (8*i) 8 := by
  change (m.writeN p v 8).read (p + BitVec.ofNat 64 i) = _
  rw [writeNByte m p v 8 i inside (by decide)]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat]

private theorem shiftOffset (p : Address) (i : Nat) :
    (p + 8) + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i + 8) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 i)]
  rfl

private theorem wordsFrame (m : Mem) (p a : Address) (xs : List Address)
    (outside : ∀ i, i < xs.length * 8 → a ≠ p + BitVec.ofNat 64 i) :
    (writeWords m p xs).read a = m.read a := by
  induction xs generalizing m p with
  | nil => rfl
  | cons x rest ih =>
    rw [writeWords, ih]
    · exact writeNOutside m a p x 8 (fun i hi => outside i (by simp; omega))
    · intro i hi
      rw [shiftOffset]
      exact outside (i + 8) (by simp; omega)

private theorem unequalOffsets (p : Address) (i j : Nat) (hi : i < 2^64) (hj : j < 2^64)
    (different : i ≠ j) : p + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j := by
  intro same
  have cancel := congrArg (fun x : Address => x - p) same
  simp only [BitVec.add_comm p, BitVec.add_sub_cancel] at cancel
  apply different
  have nats := congrArg BitVec.toNat cancel
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using nats

private theorem wordsByte (m : Mem) (p : Address) (xs : List Address) (i : Nat)
    (inside : i < xs.length * 8) (valid : xs.length * 8 ≤ 2^64) :
    (writeWords m p xs).read (p + BitVec.ofNat 64 i) =
      xs[i / 8]!.extractLsb' (8 * (i % 8)) 8 := by
  induction xs generalizing m p i with
  | nil => simp at inside
  | cons w rest ih =>
    by_cases head : i < 8
    · rw [writeWords, wordsFrame]
      · simpa only [Nat.div_eq_of_lt head, Nat.mod_eq_of_lt head, List.getElem!_cons_zero] using
          readWordByte m p w i head
      · intro j hj
        rw [shiftOffset]
        exact unequalOffsets p i (j+8) (by omega) (by simp at valid; omega) (by omega)
    · have small : i - 8 < rest.length * 8 := by simp at inside; omega
      have within : rest.length * 8 ≤ 2^64 := by simp at valid; omega
      have addr : p + BitVec.ofNat 64 i = (p + 8) + BitVec.ofNat 64 (i - 8) := by
        rw [shiftOffset, show i - 8 + 8 = i by omega]
      have div : i / 8 = (i - 8) / 8 + 1 := by omega
      have rem : i % 8 = (i - 8) % 8 := by omega
      rw [writeWords, addr, ih _ _ _ small within, div, rem]
      rfl

private def resultWords (r : Result) : List Address :=
  [BitVec.ofNat 64 r.stateSize, BitVec.ofNat 64 r.connectionOffset,
    BitVec.ofNat 64 r.streamOffset, BitVec.ofNat 64 r.heapOffset]

private theorem layoutWrites (s : Cpu) (r : Result) :
    finalMemory s (.layout r) = writeWords s.mem s.regs.rdx (resultWords r) := by
  simp [finalMemory, publishMemory, writeWords, resultWords, BitVec.add_assoc, BitVec.reduceAdd]

private theorem toLE_extract (v : Address) (j : Nat) (h : j < 8) :
    (EthLib.Base.ByteOrder.toLE 8 v.toNat).getD j 0 =
      UInt8.ofBitVec (v.extractLsb' (8*j) 8) := by
  apply UInt8.toNat_inj.mp
  simp [EthLib.Base.ByteOrder.toLE, Vector.getD, h, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

private theorem evaluateLayoutData (input output : Nat) (bytes : Bytes) (r : Result)
    (ref : evaluate input output bytes = .layout r) :
    ∃ c, valid c ∧ r = calculate c := by
  let c := config bytes
  by_cases shortOutput : output < resultSize
  · simp only [evaluate, shortOutput, if_true, reduceCtorEq] at ref
  · by_cases shortInput : input < configPrefix
    · simp only [evaluate, shortOutput, if_false, shortInput, if_true, reduceCtorEq] at ref
    · by_cases pass : valid c
      · have h : Outcome.layout (calculate c) = .layout r := by
          simpa only [evaluate, shortOutput, shortInput, if_false, if_true, show valid (config bytes) from pass]
            using ref
        exact ⟨c, pass, (Outcome.layout.inj h).symm⟩
      · simp only [evaluate, shortOutput, shortInput, if_false,
          show ¬valid (config bytes) from pass, reduceCtorEq] at ref

private theorem referenceLayoutDefined (os : OS) (load : Load os.profile) (s : Cpu) (r : Result)
    (ref : (registered os).reference load s = .layout r) :
    r.stateSize < 2^64 ∧ r.connectionOffset < 2^64 ∧ r.streamOffset < 2^64 ∧ r.heapOffset < 2^64 := by
  let k := key os load s
  obtain ⟨c, pass, rfl⟩ := evaluateLayoutData k.configExtent k.outputExtent (byteAt s s.regs.rdi) r ref
  obtain ⟨conn,stream,_,heap,total⟩ := layoutBounds c pass
  exact ⟨total, by omega, by omega, by omega⟩

private theorem resultByteCorrect (r : Result) (i : Nat)
    (within : i < 32)
    (bounds : r.stateSize < 2^64 ∧ r.connectionOffset < 2^64 ∧ r.streamOffset < 2^64 ∧ r.heapOffset < 2^64) :
    UInt8.ofBitVec ((resultWords r)[i / 8]!.extractLsb' (8 * (i % 8)) 8) = resultByte r i := by
  have j := Nat.mod_lt i (by decide : 0 < 8)
  have slots : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
  obtain ⟨a,b,c,d⟩ := bounds
  rcases slots with s | s | s | s <;> simp only [resultWords, resultByte, s]
  · rw [← toLE_extract _ _ j]
    simp [Nat.mod_eq_of_lt a]
  · rw [← toLE_extract _ _ j]
    simp [Nat.mod_eq_of_lt b]
  · rw [← toLE_extract _ _ j]
    simp [Nat.mod_eq_of_lt c]
  · rw [← toLE_extract _ _ j]
    simp [Nat.mod_eq_of_lt d]

/-- A first-return execution agrees byte-for-byte with the reference, including the frame. -/
theorem outputEffects {os : OS} {load : Load os.profile} {s t : Cpu} {trace}
    (effects : ExecutionEffects os load s trace t) :
    (registered os).output load s t ((registered os).reference load s) := by
  let outcome := (registered os).reference load s
  have wrote := effects.memory
  cases law : outcome with
  | small | invalid =>
    rw [show (registered os).reference load s = outcome from rfl, law] at wrote ⊢
    change (∀ a, (∀ i, i < 0 → a ≠ (key os load s).outputBase + BitVec.ofNat 64 i) →
      some (UInt8.ofBitVec (t.mem.read a)) = some (UInt8.ofBitVec (s.mem.read a))) ∧ True ∧ True
    exact ⟨fun a _ => by rw [wrote]; rfl, trivial, trivial⟩
  | layout r =>
    have ref : (registered os).reference load s = .layout r := law
    rw [ref] at wrote ⊢
    rw [layoutWrites] at wrote
    change (∀ a, (∀ i, i < 32 → a ≠ s.regs.rdx + BitVec.ofNat 64 i) →
        some (UInt8.ofBitVec (t.mem.read a)) = some (UInt8.ofBitVec (s.mem.read a))) ∧ True ∧
      ∀ i, i < 32 → some (UInt8.ofBitVec (t.mem.read (s.regs.rdx + BitVec.ofNat 64 i))) =
        some (resultByte r i)
    refine ⟨?_, trivial, ?_⟩
    · intro a outside
      rw [wrote, wordsFrame s.mem s.regs.rdx a (resultWords r) outside]
    · intro i inside
      rw [wrote, wordsByte s.mem s.regs.rdx (resultWords r) i inside (by change 32 ≤ 2^64; decide),
        resultByteCorrect r i inside (referenceLayoutDefined os load s r ref)]

end Quic.Layout.X86_64
