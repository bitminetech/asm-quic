import Expected.QuicStreamRefARM64
import Proofs.QuicStreamRefARM64

namespace Quic.StreamRef.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract Quic.AddRef

private theorem offsetFold (p : Word) (i j : Nat) :
    p + BitVec.ofNat 64 (i + j) = p + BitVec.ofNat 64 i + BitVec.ofNat 64 j := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem offsetNat (p : Word) (i : Nat) (h : p.toNat + i < 2 ^ 64) :
    (p + BitVec.ofNat 64 i).toNat = p.toNat + i := by
  have small : i < 2 ^ 64 := by omega
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt h]

private theorem slotAt (s : State) (h : (used s).toNat < capacity) :
    targetSlot s = packet s + BitVec.ofNat 64 (slotOffset (used s).toNat) := by
  have count : (used s).toNat < 6 := h
  unfold targetSlot slotOffset refsOffset refSize
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.mul_comm]

private theorem slotRange (s : State) (h : (used s).toNat < capacity) :
    64 ≤ slotOffset (used s).toNat ∧ slotOffset (used s).toNat + 16 ≤ packetSize := by
  have count : (used s).toNat < 6 := h
  simp [slotOffset, refsOffset, refSize, packetSize, capacity]
  omega

private theorem wordByte (m : Memory) (p w : Word) (i : Nat) (hi : i < 8) :
    (m.write64 p w).read8 (p + BitVec.ofNat 64 i) = littleEndianByte w i := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Memory.write64, Memory.write8, Memory.read8, BitVec.extractLsb', littleEndianByte] <;> rfl

private theorem wordPatch (m : Memory) (p w : Word) (k i : Nat)
    (extent : p.toNat + k + 8 ≤ 2^64) (within : p.toNat + i < 2^64) :
    (m.write64 (p + BitVec.ofNat 64 k) w).read8 (p + BitVec.ofNat 64 i) =
      if k ≤ i ∧ i < k + 8 then littleEndianByte w (i-k) else m.read8 (p + BitVec.ofNat 64 i) := by
  by_cases inside : k ≤ i ∧ i < k + 8
  · rw [if_pos inside, ← wordByte _ _ _ _ (by omega), ← offsetFold]
    rw [show k + (i-k) = i by omega]
  · rw [if_neg inside]
    apply read8_frame
    intro j hj neq
    rw [← offsetFold] at neq
    have n := congrArg BitVec.toNat neq
    rw [offsetNat p i within, offsetNat p (k+j) (by omega)] at n
    omega

set_option linter.unusedSimpArgs false in
private theorem storedHeader (s : State) : (frameRef s).header = lo s := by
  unfold frameRef reference FrameRef.header pack kind generation slot lo
  dsimp only
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i
    = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i =
    22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33
    ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨
    i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i
    = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (repeat first | rw [BitVec.getLsbD_append] |
      simp (config := {decide := true}) only [Memory.read64, Memory.read32, Memory.read16,
      BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_or, BitVec.getLsbD_ofNat, BitVec.getLsbD_zero,
      BitVec.getLsbD_of_ge, Nat.testBit_zero,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false,
      Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false,
      Bool.not_true, Bool.not_false, decide_true, decide_false,
      BitVec.add_zero, BitVec.zero_add, BitVec.add_assoc]) <;> rfl


private theorem localReference (base : Word) (s : State) (a : Entry base s) :
    referenceBytes s (executePrefix base s 14) := by
  intro i hi
  have extent : (packet s).toNat + packetSize ≤ 2 ^ 64 := a.packetExtent
  have packetEnd : packetSize = 160 := rfl
  obtain ⟨low, bound⟩ := slotRange s a.capacity
  have slot := slotAt s a.capacity
  have slotHi : targetSlot s + 8 = packet s + BitVec.ofNat 64 (slotOffset (used s).toNat + 8) := by
    rw [slot, offsetFold]
    rfl
  have increment : used s + 1 = BitVec.ofNat 64 ((used s).toNat + 1) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat]
    rfl
  rw [(computed base s a.access).1]
  unfold afterCount afterHigh afterLow
  rw [slotHi, slot, increment]
  let k := slotOffset (used s).toNat
  have iFit : (packet s).toNat + i < 2 ^ 64 := by omega
  change (((s.mem.write64 (packet s + BitVec.ofNat 64 k) (lo s)).write64
    (packet s + BitVec.ofNat 64 (k+8)) (ARM64.hi s)).write64
    (packet s + BitVec.ofNat 64 48) (BitVec.ofNat 64 ((used s).toNat+1))).read8
      (packet s + BitVec.ofNat 64 i) = _
  rw [wordPatch _ _ _ 48 i (by omega) iFit]
  by_cases ct : 48 ≤ i ∧ i < 56
  · simp [append, countOffset, ct]
  rw [if_neg ct, wordPatch _ _ _ (k+8) i (by omega) iFit]
  by_cases right : k + 8 ≤ i ∧ i < k + 16
  · have span : k + 8 ≤ i ∧ i < k + 8 + 8 := by omega
    rw [if_pos span]
    simp only [append, countOffset, refSize, if_neg ct]
    have current : k ≤ i ∧ i < k + 16 := by omega
    change _ = if k ≤ i ∧ i < k + 16 then _ else _
    rw [if_pos current]
    change _ = (frameRef s).byte (i-k)
    simp [FrameRef.byte, frameRef, reference, pack, ARM64.hi,
      show ¬ i-k < 8 by omega, show i-k-8 = i-(k+8) by omega]
  · have span : ¬ (k + 8 ≤ i ∧ i < k + 8 + 8) := by omega
    rw [if_neg span, wordPatch _ _ _ k i (by omega) iFit]
    by_cases left : k ≤ i ∧ i < k+8
    · have current : k ≤ i ∧ i < k+16 := by omega
      simp only [append, countOffset, refSize, if_neg ct, if_pos left]
      change _ = if k ≤ i ∧ i < k + 16 then _ else _
      rw [if_pos current]
      change _ = (frameRef s).byte (i-k)
      simp [FrameRef.byte, storedHeader, show i-k < 8 by omega]
    · have current : ¬ (k ≤ i ∧ i < k+16) := by omega
      simp only [append, countOffset, refSize, if_neg ct, if_neg left]
      change _ = if k ≤ i ∧ i < k + 16 then _ else _
      rw [if_neg current]


private theorem frameFromEntry (base : Word) (s : State) (e : Entry base s) : CodeFrame base s := by
  have extent : (packet s).toNat + packetSize ≤ 2 ^ 64 := e.packetExtent
  have codeEnd : base.toNat + 56 ≤ 2 ^ 64 := e.codeExtent
  obtain ⟨_, bound⟩ := slotRange s e.capacity
  have next := slotAt s e.capacity
  have apart (i k : Nat) (hi : i < 56) (hk : k < packetSize) :
      base + BitVec.ofNat 64 i ≠ packet s + BitVec.ofNat 64 k := by
    intro eq
    have pk : (packet s + BitVec.ofNat 64 k).toNat = (packet s).toNat + k :=
      offsetNat _ _ (by omega)
    have pc : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := offsetNat _ _ (by omega)
    apply e.packetCode (packet s + BitVec.ofNat 64 k)
    · change (packet s).toNat ≤ _ ∧ _ < (packet s).toNat + packetSize
      rw [pk]
      omega
    · change base.toNat ≤ _ ∧ _ < base.toNat + 56
      rw [← eq, pc]
      omega
  refine ⟨?_, ?_, ?_⟩ <;> intro i j hi hj
  · rw [next, ← offsetFold]
    exact apart i _ hi (by omega)
  · rw [next]
    change _ ≠ packet s + BitVec.ofNat 64 (slotOffset (used s).toNat) + BitVec.ofNat 64 8 + _
    rw [← offsetFold (packet s) _ 8, ← offsetFold]
    exact apart i _ hi (by omega)
  · change _ ≠ packet s + BitVec.ofNat 64 48 + _
    rw [← offsetFold (packet s) 48 j]
    exact apart i _ hi (by simp [packetSize, refsOffset, capacity, refSize]; omega)

private theorem stepUnique {base : Word} {s t u : State}
    (ht : Step (program base) s t) (hu : Step (program base) s u) : t = u := by
  cases ht <;> cases hu <;>
    simp_all [program, Program.ofWords, Program.externAt?, Program.hookAtOff?]

private theorem retiredUnique {base : Word} {n : Nat} {s t u : State}
    (ht : Retired (program base) n s t) (hu : Retired (program base) n s u) : t = u := by
  induction ht generalizing u with
  | zero => cases hu; rfl
  | next head _ ih =>
    cases hu with
    | next other tail =>
      cases stepUnique head other
      exact ih tail

private theorem entryRun (base : Word) (s : State) (e : Entry base s) :
    Run base s (executePrefix base s 14) :=
  fetched_retirement base s e.access e.image (frameFromEntry base s e) e.pc e.alive

theorem Run.unique {base : Word} {s t u : State}
    (h : Run base s t) (h' : Run base s u) : t = u := retiredUnique h h'

theorem Run.memory {base : Word} {s t : State} (h : Run base s t) (a : Entry base s) :
    t.mem = afterCount s := by
  rw [h.unique (entryRun base s a)]
  exact (computed base s a.access).1

private theorem fitsOffset {p : Word} {capacity n width : Nat}
    (extent : (Region.mk p capacity).Valid) (positive : 0 < width) (endFits : n + width ≤ capacity) :
    fits ⟨p, capacity⟩ (p + BitVec.ofNat 64 n) width := by
  have valid : p.toNat + capacity ≤ 2 ^ 64 := extent
  unfold fits
  dsimp only
  rw [offsetNat p n (by omega)]
  omega

set_option linter.unusedSimpArgs false in
private theorem localFootprint (base : Word) (s : State) (e : Entry base s) :
    ∀ event ∈ publicTrace base s, FitsTrace base s event := by
  have st := slotAt s e.capacity
  have sh : targetSlot s + 8 = packet s + BitVec.ofNat 64 (slotOffset (used s).toNat + 8) := by
    rw [st, offsetFold]
    rfl
  obtain ⟨_, endFit⟩ := slotRange s e.capacity
  have codeFit (i : Nat) (hi : i + 4 ≤ 56) : fits ⟨base, 56⟩ (base + BitVec.ofNat 64 i) 4 :=
    fitsOffset e.codeExtent (by decide) hi
  have countFit : fits ⟨packet s, packetSize⟩ (packet s + 48) 8 :=
    fitsOffset (n := 48) e.packetExtent (by decide) (by decide)
  have kindFit : fits ⟨kindPtr s, 8⟩ (kindPtr s) 1 := by
    simpa using fitsOffset (n := 0) e.kindExtent (width := 1) (by decide) (by decide)
  have generationFit : fits ⟨generationPtr s, 4⟩ (generationPtr s) 2 := by
    simpa using fitsOffset (n := 0) e.generationExtent (width := 2) (by decide) (by decide)
  have slotFit : fits ⟨slotPtr s, 8⟩ (slotPtr s) 4 := by
    simpa using fitsOffset (n := 0) e.slotExtent (width := 4) (by decide) (by decide)
  have dstFit : fits ⟨packet s, packetSize⟩ (targetSlot s) 8 := by
    rw [st]
    exact fitsOffset e.packetExtent (by decide) (by omega)
  have dstHiFit : fits ⟨packet s, packetSize⟩ (targetSlot s + 8) 8 := by
    rw [sh]
    exact fitsOffset e.packetExtent (by decide) (by omega)
  have codeZero : fits ⟨base, 56⟩ base 4 := by simpa using codeFit 0 (by decide)
  change fits ⟨packet s, packetSize⟩ (packet s + 48#64) 8 at countFit
  change fits ⟨packet s, packetSize⟩ (targetSlot s + 8#64) 8 at dstHiFit
  intro event member
  simp only [publicTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [FitsTrace, countFit, kindFit, generationFit, slotFit, dstFit, dstHiFit,
    codeZero, codeFit 4 (by decide), codeFit 8 (by decide), codeFit 12 (by decide),
    codeFit 16 (by decide), codeFit 20 (by decide), codeFit 24 (by decide),
    codeFit 28 (by decide), codeFit 32 (by decide), codeFit 36 (by decide),
    codeFit 40 (by decide), codeFit 44 (by decide), codeFit 48 (by decide),
    codeFit 52 (by decide)]


private theorem statusProof : status := by
  intro base s t e h
  rw [retiredUnique h (entryRun base s e)]
  exact (computed base s e.access).2.2.1

private theorem outputProof : output := by
  intro base s t e h
  rw [retiredUnique h (entryRun base s e)]
  exact localReference base s e

private theorem frameProof : frame := by
  intro base s t e h p outside
  rw [retiredUnique h (entryRun base s e), (computed base s e.access).1]
  unfold afterCount afterHigh afterLow
  rw [read8_frame _ _ _ _ outside.2.2,
    read8_frame _ _ _ _ outside.2.1, read8_frame _ _ _ _ outside.1]

private theorem returnedProof : returned := by
  intro base s t e h
  rw [retiredUnique h (entryRun base s e)]
  have effects := computed base s e.access
  exact ⟨effects.2.1, effects.2.2.2.1, effects.2.2.2.2⟩

private theorem executionProof : execution := fun base s e => ⟨_, entryRun base s e⟩

private theorem footprintProof : footprint := by
  intro base s t e h
  have traceEq := fixed_trace base s e.access e.pc
  refine ⟨traceEq, frameProof base s t e h, ?_⟩
  rw [traceEq]
  exact localFootprint base s e

private theorem traceProof : traceGuarantee := by
  intro base s t es et hp
  rw [fixed_trace base s es.access es.pc, fixed_trace base t et.access et.pc]
  rcases hp with ⟨p, k, g, i, n, _⟩
  simp [publicTrace, targetSlot, p, k, g, i, n]

private theorem loadProof (p : Profile) : LoadPreserved p := by
  intro load
  rw [load.callIdentity, load.entryIdentity, ← load.linkedTarget]
  bv_omega

private theorem rollbackProof : rollback := by
  intro base s t e h failure
  exact (failure (statusProof base s t e h)).elim

private theorem equalFor (os : OS) : Equal (contract os) := by
  exact ⟨statusProof, statusProof, outputProof, outputProof, rollbackProof,
    ⟨statusProof, outputProof⟩, footprintProof, ⟨footprintProof, footprintProof⟩,
    ⟨executionProof, footprintProof⟩, footprintProof, footprintProof, footprintProof,
    footprintProof, footprintProof, ⟨loadProof _, returnedProof⟩, ⟨footprintProof, footprintProof⟩,
    footprintProof, executionProof, ⟨executionProof, footprintProof⟩, ⟨outputProof, frameProof⟩,
    traceProof, traceProof, (fun cost base s t es et eq =>
      congrArg (fun events => (events.map cost).sum) (traceProof base s t es et eq)),
    ⟨outputProof, frameProof⟩, (fun cost base s t es et eq =>
      congrArg (fun events => (events.map cost).sum) (traceProof base s t es et eq)),
    footprintProof, ⟨rollbackProof, footprintProof⟩, footprintProof, footprintProof⟩

theorem linux_equal : LinuxExpected := equalFor .linux
theorem windows_equal : WindowsExpected := equalFor .windows
theorem macos_equal : MacosExpected := equalFor .macos

end Quic.StreamRef.ARM64
