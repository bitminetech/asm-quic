import Proofs.QuicAppPendingRISCV64Run
import Proofs.QuicAppPending

noncomputable section
namespace Quic.AppPending.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Reference.AppPending

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable {allow : ReadPolicy}

theorem read64_bytes (mapping : LinuxMapping) (addr : Address) :
    mappedBytes mapping addr 8 = Quic.Expected.AppPending.read64 mapping.byteAt addr := by
  unfold Quic.Expected.AppPending.read64
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide]
  simp only [List.foldl_cons, List.foldl_nil, Nat.reduceMul, mappedBytes]
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have positions : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
    i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
    i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨
    i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨
    i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨
    i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨
    i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_ofNat, BitVec.getLsbD_zero,
      BitVec.getLsbD_of_ge, BitVec.zeroExtend, Nat.testBit_zero,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false, Bool.true_and, Bool.false_and,
      Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false, decide_true, decide_false] <;>
    simp (config := {decide := true}) [BitVec.add_assoc] <;> rfl

theorem read64_low_byte (mapping : LinuxMapping) (addr : Address) :
    (mappedBytes mapping addr 8).truncate 8 = mappedBytes mapping addr 1 := by
  change ((mappedBytes mapping (addr + 1) 7) ++ mapping.byteAt addr).truncate 8 = mapping.byteAt addr
  rw [BitVec.truncate, BitVec.setWidth_append]
  simp

private theorem sendReset_flag (flags : Address) : sendReset flags = flags.getLsbD 11 := by
  rw [sendReset, bne, Quic.AppPending.mask_bits (flags >>> 11) 1 0 [(0,false)] (by decide +kernel)]
  simp [BitVec.getLsbD_ushiftRight]

private theorem field_decision (mode : Address) (c : Connection) (s : Stream) :
    (s.id != -1 && (s.flags &&& 0x600 != 0 ||
      if mode = 0 then heuristicGate s.flags (s.lost.truncate 8) s.sent s.written
      else receiveGate s.flags || (!sendReset s.flags &&
        strictDataGate s.flags (s.lost.truncate 8) s.sent s.written s.limit c.sent c.limit))) =
      if mode = 0 then piggyback s else ready c s := by
  rw [sendReset_flag]
  simp only [piggyback, ready, retransmit, streamControl, finWanted, newBytes, flag, noSlot,
    heuristicGate, receiveGate, strictDataGate, finGate,
    ← BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 64), BitVec.truncate]
  generalize s.flags = flags
  generalize s.sent = sent
  generalize s.written = written
  generalize s.limit = limit
  generalize c.sent = connSent
  generalize c.limit = connLimit
  have finBits : (flags &&& 0x30 == 0x10) = (flags.getLsbD 4 && !flags.getLsbD 5) := by
    rw [Quic.AppPending.mask_bits flags 0x30 0x10 [(4,true),(5,false)] (by decide +kernel)]
    simp <;> rfl
  have pigBits : (flags &&& 0x1080 != 0) = (flags.getLsbD 12 || flags.getLsbD 7) := by
    rw [bne, Quic.AppPending.mask_bits flags 0x1080 0 [(12,false),(7,false)] (by decide +kernel)]
    simp <;> rfl
  have controlBits : (flags &&& 0x600 != 0) = (flags.getLsbD 9 || flags.getLsbD 10) := by
    rw [bne, Quic.AppPending.mask_bits flags 0x600 0 [(9,false),(10,false)] (by decide +kernel)]
    simp <;> rfl
  have maxBits : (flags &&& 0x1000 != 0) = flags.getLsbD 12 := by
    rw [bne, Quic.AppPending.mask_bits flags 0x1000 0 [(12,false)] (by decide +kernel)]
    simp <;> rfl
  have receiveBits : (flags &&& 0x100 == 0) = !flags.getLsbD 8 := by
    rw [Quic.AppPending.mask_bits flags 0x100 0 [(8,false)] (by decide +kernel)]
    simp <;> rfl
  have lostFinBits : (flags &&& 0x80 != 0) = flags.getLsbD 7 := by
    rw [bne, Quic.AppPending.mask_bits flags 0x80 0 [(7,false)] (by decide +kernel)]
    simp <;> rfl
  rw [finBits, pigBits, controlBits, maxBits, receiveBits, lostFinBits]
  by_cases selector : mode = 0
  · rw [if_pos selector, if_pos selector]
    simp only [Bool.or_assoc]
  · rw [if_neg selector, if_neg selector]
    by_cases same : sent = written
    · simp [same, Bool.or_assoc]
    · have unequal : (sent == written) = false := by simpa using same
      simp only [same, if_false, unequal, Bool.false_and, Bool.or_false]
      simp only [Bool.or_assoc]

theorem liveSlot_agrees (mapping : LinuxMapping) (conn slot mode : Address) :
    (mappedBytes mapping (slot + 32) 8 != -1 && liveSlotDecision mapping conn slot mode) =
      if mode = 0 then piggyback (Quic.Expected.AppPending.stream mapping.byteAt slot)
      else ready (Quic.Expected.AppPending.connection mapping.byteAt conn)
        (Quic.Expected.AppPending.stream mapping.byteAt slot) := by
  rw [← field_decision]
  simp only [Quic.Expected.AppPending.stream, Quic.Expected.AppPending.connection, ← read64_bytes,
    liveSlotDecision, strictGate, read64_low_byte]

theorem expected_slots {mapping : LinuxMapping} {footprint : Nat → Prop} {entry : RAMMachine}
    {conn table index : Address} {slots : List Address}
    (chain : ReadableSlots allow mapping footprint entry conn table index slots) :
    Quic.Expected.AppPending.Slots mapping.byteAt table index slots := by
  induction chain with
  | «end» => exact .end
  | @next index tail valid _ _ _ _ ih =>
    apply Quic.Expected.AppPending.Slots.next valid
    rw [← read64_bytes]
    exact ih

theorem nativePending_agrees (mapping : LinuxMapping) (state offset mode : Address) (slots : List Address) :
    (if nativePending mapping state offset mode slots then 1 else 0 : Address) =
      Quic.Expected.AppPending.expected mapping.byteAt state offset mode slots := by
  let conn := connectionAddress mapping state offset
  let table := tableAddress mapping state
  let entryConn := Quic.Expected.AppPending.connection mapping.byteAt conn
  let selector := mappedBytes mapping mode 8
  have addressEq : Quic.Expected.AppPending.connectionAddress mapping.byteAt state offset = conn := by
    simp only [conn, connectionAddress, Quic.Expected.AppPending.connectionAddress, read64_bytes]
  have tableEq : Quic.Expected.AppPending.tableAddress mapping.byteAt state = table := by
    simp only [table, tableAddress, Quic.Expected.AppPending.tableAddress, read64_bytes]
  have establishedEq : establishment mapping conn = established entryConn := by
    have keys := Quic.AppPending.mask_bits entryConn.keys 6 2 [(1,true),(2,false)] (by decide +kernel)
    have keyBits : (entryConn.keys &&& 6 == 2) = (flag entryConn.keys 1 && !flag entryConn.keys 2) := by
      rw [keys]
      simp [flag]
    simp only [establishment, read64_bytes, ← show entryConn.state =
      Quic.Expected.AppPending.read64 mapping.byteAt (conn + 8) from rfl,
      ← show entryConn.keys = Quic.Expected.AppPending.read64 mapping.byteAt (conn + 1336) from rfl,
      keyBits, established, Bool.and_assoc]
  have controlEq : controlPending mapping conn = control entryConn := by
    rw [← Quic.AppPending.control_agrees]
    simp only [controlPending, Quic.AppPending.Model.controlMask, entryConn, Quic.Expected.AppPending.connection,
      ← read64_bytes, noSlot]
  have scanned : scanPending mapping conn table selector slots =
      (slots.map (Quic.Expected.AppPending.stream mapping.byteAt ∘ Quic.Expected.AppPending.slotAddress table)).any
        (if selector = 0 then piggyback else ready entryConn) := by
    induction slots with
    | nil => rfl
    | cons index tail ih =>
      simp only [scanPending, List.any_cons, List.map_cons, Function.comp_apply] at ih ⊢
      rw [ih]
      have readyEq := liveSlot_agrees mapping conn (slotAddress table index) selector
      simp only [slotPending, readyEq]
      by_cases pig : selector = 0 <;> simp only [pig, if_true, if_false] <;> rfl
  unfold Quic.Expected.AppPending.expected
  rw [addressEq, tableEq, ← read64_bytes]
  change (if (selector == 0 || establishment mapping conn) &&
      (controlPending mapping conn || scanPending mapping conn table selector slots) then 1 else 0) =
    (if pending entryConn _ selector then 1 else 0)
  rw [establishedEq, controlEq, scanned]
  simp only [pending]
  by_cases pig : selector = 0
  · simp only [beq_iff_eq.mpr pig, Bool.true_or, Bool.true_and, if_pos pig, if_true]
  · have notZero : (selector == 0) = false := beq_eq_false_iff_ne.mpr pig
    simp only [notZero, Bool.false_or, if_neg pig, Bool.false_eq_true, if_false]

/-- The projection maps guest virtual byte addresses to ordinary physical RAM. -/
def projected (phys : Address → Address) (s : RAMMachine) : Quic.Expected.AppPending.ByteMemory :=
  fun addr => (s.mem[(phys addr).toNat]?).getD 0

structure OutputPlacement (phys : Address → Address) (output physical : Address) : Prop where
  contiguous : ∀ i, i < 8 → phys (output + BitVec.ofNat 64 i) = physical + BitVec.ofNat 64 i
  disjoint : ∀ addr, ¬(addr - output).toNat < 8 →
    ∀ i, i < 8 → phys addr ≠ physical + BitVec.ofNat 64 i

theorem projected_patch (phys : Address → Address) (s : RAMMachine) (output physical word : Address)
    (place : OutputPlacement phys output physical) :
    projected phys (patchWord s physical word) =
      Quic.Expected.AppPending.write64 (projected phys s) output word := by
  funext addr
  unfold projected Quic.Expected.AppPending.write64
  by_cases inside : (addr - output).toNat < 8
  · rw [if_pos inside]
    let i := (addr - output).toNat
    have addrEq : addr = output + BitVec.ofNat 64 i := by
      dsimp only [i]
      rw [BitVec.ofNat_toNat]
      bv_omega
    have placement := place.contiguous i inside
    have physically : phys addr = physical + BitVec.ofNat 64 i := by
      rw [← addrEq] at placement
      exact placement
    rw [physically, patchWord_byte _ _ _ i inside]
    change (word >>> (8 * i)).setWidth 8 = (word >>> (i * 8)).truncate 8
    rw [Nat.mul_comm 8 i]
  · rw [if_neg inside, patchWord_outside _ _ _ _]
    intro i hi equal
    exact place.disjoint addr inside i hi (BitVec.eq_of_toNat_eq equal)

/-- Functional equality between the complete fetched Linux RV64 invocation
and the sealed portable byte-memory outcome. -/
theorem fetched_expected {mapping : LinuxMapping} {footprint : Nat → Prop}
    {base state offset mode output physical target : Address} (s : RAMMachine) (slots : List Address)
    (phys : Address → Address) (initial : mapping.byteAt = projected phys s)
    (placement : OutputPlacement phys output physical)
    (platform : PrefixPlatform allow mapping footprint base s)
    (reads : InvocationReads allow mapping footprint s state offset mode)
    (write : InvocationOutput footprint s output physical)
    (chain : ReadableSlots allow mapping footprint s (connectionAddress mapping state offset)
      (tableAddress mapping state) (firstSlot mapping (connectionAddress mapping state offset)) slots)
    (pc : s.regs.get? .PC = some (address base 0))
    (atState : s.regs.get? .x10 = some state) (atOffset : s.regs.get? .x11 = some offset)
    (atMode : s.regs.get? .x12 = some mode) (atOutput : s.regs.get? .x13 = some output)
    (atLink : s.regs.get? .x1 = some target) (linkAligned : Sail.BitVec.access target 0 = 0#1) :
    ∃ n t, ExactSteps allow base n s t ∧ n ≤ 32 * slots.length + 29 ∧ BodyFrame footprint s t ∧
      t.regs.get? .PC = some target ∧ t.regs.get? .x10 = some 0 ∧
      Quic.Expected.AppPending.Outcome (projected phys s) (projected phys t) state offset mode output 0 slots := by
  obtain ⟨n, t, ran, bound, frame, dst, status, mem⟩ :=
    fetched_invocation s slots platform reads write chain pc atState atOffset atMode atOutput atLink linkAligned
  refine ⟨n, t, ran, bound, frame, dst, status, rfl, ?_⟩
  have bytes : projected phys t =
      projected phys (patchWord s physical (if nativePending mapping state offset mode slots then 1 else 0)) := by
    unfold projected
    rw [mem]
  rw [bytes, projected_patch _ _ _ _ _ placement, nativePending_agrees, initial]

end Quic.AppPending.RISCV64

#print axioms Quic.AppPending.RISCV64.liveSlot_agrees
#print axioms Quic.AppPending.RISCV64.fetched_expected
