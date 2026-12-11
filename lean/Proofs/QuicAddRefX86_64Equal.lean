import Expected.QuicAddRefX86_64
import Proofs.QuicAddRefX86_64
import Proofs.QuicAddRefBytes

namespace Quic.AddRef.X86_64

open X86 Quic.Baseline Quic.Put24.Contract

private theorem offsetFold (p : Val) (i j : Nat) :
    p + BitVec.ofNat 64 (i + j) = p + BitVec.ofNat 64 i + BitVec.ofNat 64 j := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem offsetNat (p : Val) (i : Nat) (h : p.toNat + i < 2 ^ 64) :
    (p + BitVec.ofNat 64 i).toNat = p.toNat + i := by
  have small : i < 2 ^ 64 := by omega
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt h]

private theorem slotAt (s : Cpu) (h : (used s).toNat < capacity) :
    targetSlot s = packet s + BitVec.ofNat 64 (slotOffset (used s).toNat) := by
  have count : (used s).toNat < 6 := h
  unfold targetSlot slotOffset refsOffset refSize
  change packet s + (used s <<< 4) + 64#64 = _
  rw [show packet s + (used s <<< 4) + 64#64 =
    packet s + (64 + (used s <<< 4)) by ac_rfl]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.mul_comm]

private theorem slotRange (s : Cpu) (h : (used s).toNat < capacity) :
    64 ≤ slotOffset (used s).toNat ∧ slotOffset (used s).toNat + 16 ≤ packetSize := by
  have count : (used s).toNat < 6 := h
  simp [slotOffset, refsOffset, refSize, packetSize, capacity]
  omega

private theorem otherWrites (m : Mem) (p address value : Val) (n : Nat)
    (outside : ∀ i, i < n → address ≠ p + BitVec.ofNat 64 i) :
    (m.writeN p value n).read address = m.read address := by
  induction n generalizing m p value with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    rw [ih _ _ _ ?_, Mem.read_write_ne _ _ _ _ (by simpa using outside 0 (by omega))]
    intro i hi
    have equality : p + 1 + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i+1) := by
      rw [BitVec.ofNat_add]
      change p + 1 + BitVec.ofNat 64 i = p + (BitVec.ofNat 64 i + 1)
      ac_rfl
    rw [equality]
    exact outside (i+1) (by omega)

private theorem roundtrip_writeN_in (m : Mem) : ∀ (n : Nat) (a v : BitVec 64) (k : Nat), k < n → n ≤ 8 →
    (m.writeN a v n).read (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8
  | 0, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, a, v, k, hk, hn => by
    show ((m.write a (v.setWidth 8)).writeN (a + 1) (v >>> 8) n).read (a + BitVec.ofNat 64 k) = _
    cases k with
    | zero =>
      rw [otherWrites _ (a + 1) _ (v >>> 8) n (fun j hj e => by bv_omega),
        show a + BitVec.ofNat 64 0 = a by simp, Mem.read_write_same]
      simp
    | succ k =>
      rw [show a + BitVec.ofNat 64 (k + 1) = a + 1 + BitVec.ofNat 64 k by bv_omega,
        roundtrip_writeN_in _ n (a + 1) (v >>> 8) k (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2; omega


private theorem disjointSpan (s : Cpu) (base : Val) (width : Nat)
    (room : (used s).toNat < capacity) (packetFits : (Region.mk (packet s) packetSize).Valid)
    (spanFits : (Region.mk base width).Valid)
    (apartSpan : (Region.mk (packet s) packetSize).Disjoint ⟨base, width⟩) :
    SpanFrame base width s := by
  have extent : (packet s).toNat + packetSize ≤ 2 ^ 64 := packetFits
  have codeEnd : base.toNat + width ≤ 2 ^ 64 := spanFits
  obtain ⟨_, bound⟩ := slotRange s room
  have next := slotAt s room
  have apart (i k : Nat) (hi : i < width) (hk : k < packetSize) :
      base + BitVec.ofNat 64 i ≠ packet s + BitVec.ofNat 64 k := by
    intro eq
    have pk : (packet s + BitVec.ofNat 64 k).toNat = (packet s).toNat + k :=
      offsetNat _ _ (by omega)
    have pc : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := offsetNat _ _ (by omega)
    apply apartSpan (packet s + BitVec.ofNat 64 k)
    · change (packet s).toNat ≤ _ ∧ _ < (packet s).toNat + packetSize
      rw [pk]
      omega
    · change base.toNat ≤ _ ∧ _ < base.toNat + width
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

private theorem fitsOffset {p : Val} {capacity n width : Nat}
    (extent : (Region.mk p capacity).Valid) (positive : 0 < width) (endFits : n + width ≤ capacity) :
    fits ⟨p, capacity⟩ (p + BitVec.ofNat 64 n) width := by
  have valid : p.toNat + capacity ≤ 2 ^ 64 := extent
  unfold fits
  dsimp only
  rw [offsetNat p n (by omega)]
  omega


private theorem entryRun (base : Val) (s : Cpu) (e : Entry base s) :
    Run base s (executePrefix s 12) :=
  fetched_retirement base s e.alive e.pc e.image
    (disjointSpan s base 41 e.capacity e.packetExtent e.codeExtent e.packetCode) 12 (by decide)

private theorem runUnique (base : Val) (s t : Cpu) (e : Entry base s) (run : Run base s t) :
    t = executePrefix s 12 :=
  Option.some.inj (run.symm.trans (entryRun base s e))

private def effects (base : Val) (s : Cpu) (e : Entry base s) :=
  finish s e.alive (disjointSpan s s.regs.rsp 8 e.capacity e.packetExtent e.stackExtent e.packetStack)
    e.canonicalLink

private theorem byteWrite (m : Mem) (p w : Val) (i : Nat) (within : i < 8) :
    (m.writeSize .q p w).read (p + BitVec.ofNat 64 i) = littleEndianByte w i :=
  roundtrip_writeN_in m 8 p w i within (by decide)

private theorem localReference (base : Val) (s : Cpu) (e : Entry base s) :
    referenceBytes s (executePrefix s 12) := by
  intro i within
  have slot := slotAt s e.capacity
  have slotHi : targetSlot s + 8 = packet s + BitVec.ofNat 64 (slotOffset (used s).toNat + 8) := by
    rw [slot, offsetFold]
    rfl
  have increment : used s + 1 = BitVec.ofNat 64 ((used s).toNat + 1) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat]
    rfl
  rw [(effects base s e).1]
  unfold afterCount afterHigh afterLow
  rw [slotHi, slot, increment]
  exact append_window Mem.read (fun m p w => m.writeSize .q p w) byteWrite (fun m p w a h => writeSizeFrame m p a w h)
    s.mem (packet s) (lo s) (hi s) (used s).toNat i e.capacity e.packetExtent within

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3000000 in
private theorem localFootprint (base : Val) (s : Cpu) (e : Entry base s) :
    ∀ event ∈ expectedTrace s, FitsTrace base s event := by
  have st := slotAt s e.capacity
  have sh : targetSlot s + 8 = packet s + BitVec.ofNat 64 (slotOffset (used s).toNat + 8) := by
    rw [st, offsetFold]
    rfl
  obtain ⟨_, endFit⟩ := slotRange s e.capacity
  have countFit : fits ⟨packet s, packetSize⟩ (packet s + 48#64) 8 :=
    fitsOffset (n := 48) e.packetExtent (by decide) (by decide)
  have loFit : fits ⟨input s, refSize⟩ (input s) 8 := by
    simpa using fitsOffset (n := 0) e.inputExtent (width := 8) (by decide) (by decide)
  have hiFit : fits ⟨input s, refSize⟩ (input s + 8#64) 8 :=
    fitsOffset (n := 8) e.inputExtent (by decide) (by decide)
  have linkFit : fits ⟨s.regs.rsp, 8⟩ s.regs.rsp 8 := by
    simpa using fitsOffset (n := 0) e.stackExtent (width := 8) (by decide) (by decide)
  have dstFit : fits ⟨packet s, packetSize⟩ (targetSlot s) 8 := by
    rw [st]
    exact fitsOffset e.packetExtent (by decide) (by omega)
  have dstHiFit : fits ⟨packet s, packetSize⟩ (targetSlot s + 8#64) 8 := by
    change fits ⟨packet s, packetSize⟩ (targetSlot s + 8) 8
    rw [sh]
    exact fitsOffset e.packetExtent (by decide) (by omega)
  intro event member
  simp only [expectedTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [FitsTrace, e.pc, Prod.fst, Prod.snd]
    constructor
    · first
      | exact ⟨0, by decide, (BitVec.add_zero _).symm, by decide⟩
      | exact ⟨4, by decide, rfl, by decide⟩
      | exact ⟨7, by decide, rfl, by decide⟩
      | exact ⟨11, by decide, rfl, by decide⟩
      | exact ⟨16, by decide, rfl, by decide⟩
      | exact ⟨19, by decide, rfl, by decide⟩
      | exact ⟨23, by decide, rfl, by decide⟩
      | exact ⟨26, by decide, rfl, by decide⟩
      | exact ⟨30, by decide, rfl, by decide⟩
      | exact ⟨34, by decide, rfl, by decide⟩
      | exact ⟨38, by decide, rfl, by decide⟩
      | exact ⟨40, by decide, rfl, by decide⟩
    · simp [countFit, loFit, hiFit, linkFit, dstFit, dstHiFit]

private theorem statusProof : status := by
  intro base s t e h
  rw [runUnique base s t e h]
  exact (effects base s e).2.1

private theorem outputProof : output := by
  intro base s t e h
  rw [runUnique base s t e h]
  exact localReference base s e

private theorem frameProof : frame := by
  intro base s t e h p outside
  rw [runUnique base s t e h, (effects base s e).1]
  unfold afterCount afterHigh afterLow
  rw [writeSizeFrame _ _ _ _ outside.2.2, writeSizeFrame _ _ _ _ outside.2.1,
    writeSizeFrame _ _ _ _ outside.1]

private theorem returnedProof : returned := by
  intro base s t e h
  rw [runUnique base s t e h]
  obtain ⟨_, _, stack, ip, live, regs, misc⟩ := effects base s e
  exact ⟨ip, stack, live, regs, misc⟩

private theorem executionProof : execution := fun base s e => ⟨_, entryRun base s e⟩

private theorem footprintProof : footprint := by
  intro base s t e h
  have traceEq := fixed_trace s e.alive
  refine ⟨traceEq, frameProof base s t e h, ?_⟩
  rw [traceEq]
  exact localFootprint base s e

private theorem traceProof : traceGuarantee := by
  intro base s t es et hp
  rw [fixed_trace s es.alive, fixed_trace t et.alive]
  rcases hp with ⟨pc, p, i, n, stack⟩
  simp [expectedTrace, targetSlot, pc, p, i, n, stack]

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

end Quic.AddRef.X86_64
