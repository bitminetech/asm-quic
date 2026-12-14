import Expected.QuicTPIntARM64Writer
import Proofs.QuicTPIntARM64
import Proofs.QuicCloseTimerARM64Prefix
import Proofs.QuicVputARM64
import Reference.QuicTPInt

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)
open Quic.CloseTimer.ARM64 (frameImage statePerm subApart apartSymm separateOffset
  write64_canRead write64_readOutside word_roundtrip)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private def writerDisp (stage : Fin 3) : Word :=
  writerBase 0 - addr 0 (writerSetup stage + 7)

private def setupInst (stage : Fin 3) : Nat → Instr
  | 0 => .str .X64 .x1 (.Offset .sp 32)
  | 1 => .moveWide .W64 .MOVZ .x2 8 0
  | 2 => .str .X64 .x2 (.Offset .sp 40)
  | 3 => .str .X64 .x0 (.Offset .sp 64)
  | 4 => .addSubImm .W64 .ADD .x0 .sp 32 false
  | 5 => .addSubImm .W64 .ADD .x1 .sp 40 false
  | 6 => .addSubImm .W64 .ADD .x2 .sp 48 false
  | _ => .bl (writerDisp stage)

private theorem setupDecoded :
    ∀ (stage : Fin 3) (i : Fin 8),
      decode words[writerSetup stage + i.val]! = some (setupInst stage i.val) := by
  decide +kernel

private def writerPartial (s : State) (i : Nat) : List (Word × Word) :=
  (writerStores s).take (if i = 0 then 0 else if i ≤ 2 then 1 else if i = 3 then 2 else 3)

private def writerState (base : Word) (stage : Fin 3) (s : State) (i : Nat) : State :=
  if i = 0 then s else
  let t := s.setMem (writeWords s.mem (writerPartial s i))
  let t := if i ≥ 2 then t.writeReg64 .x2 (if i ≥ 7 then s.sp + 48 else 8) else t
  let t := if i ≥ 5 then t.writeReg64 .x0 (s.sp + 32) else t
  let t := if i ≥ 6 then t.writeReg64 .x1 (s.sp + 40) else t
  if i = 8 then (t.writeReg64 .lr (writerResume base stage)).setPC (writerBase base)
  else t.setPC (addr base (writerSetup stage + i))

private theorem addr_next (base : Word) (i : Nat) : addr base i + 4#64 = addr base (i+1) := by
  simp only [addr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem writerDest (base : Word) (stage : Fin 3) :
    addr base (writerSetup stage + 7) + writerDisp stage = writerBase base := by
  let off := BitVec.ofNat 64 (4 * (writerSetup stage + 7))
  change (base + off) + ((0#64 - 0x5320) - (0#64 + off)) = base - 0x5320
  rw [BitVec.zero_add, BitVec.zero_sub]
  bv_omega

private theorem aligned (s : State) (h : s.sp.toNat % 16 = 0) : s.spAligned = true := by
  have mask : s.sp &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change s.sp.toNat &&& (2^4 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact h
  simp [State.spAligned, mask]

private theorem stackStore (p : Program) (s : State) (r : Reg) (offset : Word)
    (aligned : s.spAligned = true) (allowed : s.mem.canWrite (s.sp + offset) 8 = true) :
    p.evalInst (.str .X64 r (.Offset .sp offset)) s =
      (s.setMem (s.mem.write64 (s.sp + offset) (s.readReg64 r))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canWrite (s.sp + offset) 8) then _ else _) = _
  rw [allowed]
  rfl

private theorem stackArg (p : Program) (s : State) (dst : Reg) (imm : BitVec 12) :
    p.evalInst (.addSubImm .W64 .ADD dst .sp imm false) s =
      (s.writeReg64 dst (s.sp + imm.zeroExtend 64)).advancePC := by
  change (s.writeReg64 dst (AddWithCarry64 s.sp (imm.zeroExtend 64) false).1).advancePC = _
  have addition : (AddWithCarry64 s.sp (imm.zeroExtend 64) false).1 =
      s.sp + imm.zeroExtend 64 := by
    change (0#65 + ((imm.zeroExtend 64).setWidth 65 + s.sp.setWidth 65)).setWidth 64 = _
    bv_omega
  rw [addition]

private theorem evalSetup (base : Word) (stage : Fin 3) (s : State) (e : WriterEntry base stage s)
    (i : Nat) (h : i < 8) :
    (program base).evalInst (setupInst stage i) (writerState base stage s i) =
      writerState base stage s (i+1) := by
  have alignedEntry := aligned s e.stackAligned
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (program base).evalInst (setupInst stage 0) s = _
    simp only [setupInst]
    rw [stackStore _ _ _ _ alignedEntry e.inputWritable]
    simp [writerState, writerPartial, writerStores, writeWords, State.setMem, State.setPC,
      State.advancePC, e.pc, addr_next, ptr]
  · change ((writerState base stage s 1).writeReg64 .x2 8).advancePC = _
    simp [writerState, writerPartial, writerStores, writeWords, State.setMem, State.writeReg64,
      State.advancePC, State.setPC, addr_next]
  · simp only [setupInst]
    have access : (writerState base stage s 2).mem.canWrite
        ((writerState base stage s 2).sp + 40) 8 = true := by
      change (writeWords s.mem (writerPartial s 2)).canWrite (s.sp + 40) 8 = true
      rw [writeWords, statePerm]
      exact e.capacityWritable
    rw [stackStore _ (writerState base stage s 2) _ _ alignedEntry access]
    simp [writerState, writerPartial, writerStores, writeWords, State.setMem, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, State.advancePC, State.setPC, addr_next]
  · simp only [setupInst]
    have access : (writerState base stage s 3).mem.canWrite
        ((writerState base stage s 3).sp + 64) 8 = true := by
      change (writeWords s.mem (writerPartial s 3)).canWrite (s.sp + 64) 8 = true
      rw [writeWords, statePerm]
      exact e.cursorWritable
    rw [stackStore _ (writerState base stage s 3) _ _ alignedEntry access]
    simp [writerState, writerPartial, writerStores, writeWords, State.setMem, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, State.advancePC, State.setPC, ptr, addr_next]
  · simp only [setupInst]
    rw [stackArg]
    simp [writerState, writerPartial, writerStores, writeWords, State.setMem, State.writeReg64,
      State.advancePC, State.setPC, addr_next]
  · simp only [setupInst]
    rw [stackArg]
    simp [writerState, writerPartial, writerStores, writeWords, State.setMem, State.writeReg64,
      State.advancePC, State.setPC, addr_next]
  · simp only [setupInst]
    rw [stackArg]
    simp [writerState, writerPartial, writerStores, writeWords, State.setMem, State.writeReg64,
      State.advancePC, State.setPC, RegFile.write, addr_next]
    funext i
    by_cases eq : i = 2#5 <;> simp [eq]
  · change (((writerState base stage s 7).writeReg64 .lr ((writerState base stage s 7).pc + 4#64)).setPC
      ((writerState base stage s 7).pc + writerDisp stage)) = _
    simp [writerState, State.writeReg64, State.setPC, writerPartial, writerResume, writerDest, addr_next]

private theorem writerSep {a : Word} {n i : Nat} {s : State}
    (disjoint : apart a n s.sp 80) (store : Word × Word) (member : store ∈ writerPartial s i) :
    apart a n store.1 8 := by
  have occurs : store ∈ writerStores s := List.mem_of_mem_take member
  have eight (k : Nat) (hk : k ≤ 72) : apart a n (s.sp + BitVec.ofNat 64 k) 8 := by
    simpa only [BitVec.add_zero] using
      subApart disjoint (i := 0) (j := k) (m := n) (n := 8) (by omega) (by omega)
  simp only [writerStores, List.mem_cons, List.not_mem_nil, or_false] at occurs
  rcases occurs with rfl | rfl | rfl
  · exact eight 32 (by decide)
  · exact eight 40 (by decide)
  · exact eight 64 (by decide)

private theorem writerFields (base : Word) (stage : Fin 3) (s : State)
    (e : WriterEntry base stage s) (i : Nat) (h : i < 8) :
    (writerState base stage s i).pc = addr base (writerSetup stage + i) ∧
    (writerState base stage s i).status = .Running ∧
    (writerState base stage s i).mem = writeWords s.mem (writerPartial s i) := by
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨e.pc, e.live, rfl⟩
  all_goals exact ⟨rfl, e.live, rfl⟩

private theorem writerFetch (base : Word) (stage : Fin 3) (s : State) (e : WriterEntry base stage s)
    (i : Nat) (h : i < 8) :
    (program base).fetchMem (writerState base stage s i).mem (writerState base stage s i).pc =
      some (setupInst stage i) := by
  obtain ⟨pc, _, mem⟩ := writerFields base stage s e i h
  rw [mem, pc]
  have loaded : HasImage base (writeWords s.mem (writerPartial s i)) :=
    frameImage s.mem (writerPartial s i) e.image (writerSep e.codeStack)
  have index : writerSetup stage + i < words.length := by
    have := stage.isLt
    change writerSetup stage + i < 100
    unfold writerSetup
    omega
  rw [fetch_equal.2.1 base _ ⟨_, index⟩ loaded]
  simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem index] using
    setupDecoded stage ⟨i, h⟩

private def writerTraceFrom (base : Word) (stage : Fin 3) (s : State) (i n : Nat) : List Observation :=
  (List.range' i n).map (fun j => observe (writerState base stage s j) (setupInst stage j))

private theorem fetchedWriter (base : Word) (stage : Fin 3) (s : State)
    (e : WriterEntry base stage s) (i count : Nat) (h : i + count ≤ 8) :
    Fetched base (writerState base stage s i) (writerTraceFrom base stage s i count)
      (writerState base stage s (i + count)) := by
  induction count generalizing i with
  | zero => exact .done _
  | succ count ih =>
    unfold writerTraceFrom
    rw [List.range'_succ, List.map_cons]
    have tail := ih (i+1) (by omega)
    have index : i + 1 + count = i + (count + 1) := by omega
    rw [index] at tail
    rw [← evalSetup base stage s e i (by omega)] at tail
    exact .next (writerFields base stage s e i (by omega)).2.1 (writerFetch base stage s e i (by omega)) tail

private theorem writerExplicit (base : Word) (stage : Fin 3) (s : State) (e : WriterEntry base stage s) :
    writerTraceFrom base stage s 0 8 = writerTrace base stage s := by
  simp [writerTraceFrom, List.range'_succ, writerTrace, observe, setupInst, writerState, e.pc,
    State.readReg64, State.setPC, State.setMem, State.writeReg64]

private theorem stagedValue (s : State) : (writeWords s.mem (writerStores s)).read64 (s.sp + 32#64) = ptr s 1 := by
  change (((s.mem.write64 (s.sp + 32#64) (ptr s 1)).write64 (s.sp + 40#64) 8).write64
    (s.sp + 64#64) (ptr s 0)).read64 (s.sp + 32#64) = _
  rw [write64_readOutside _ _ _ _ (separateOffset (i := 32) (j := 64) s.sp (by decide) (by decide))]
  rw [write64_readOutside _ _ _ _ (separateOffset (i := 32) (j := 40) s.sp (by decide) (by decide))]
  exact word_roundtrip _ _ _

private theorem stagedCapacity (s : State) : (writeWords s.mem (writerStores s)).read64 (s.sp + 40#64) = 8 := by
  change (((s.mem.write64 (s.sp + 32#64) (ptr s 1)).write64 (s.sp + 40#64) 8).write64
    (s.sp + 64#64) (ptr s 0)).read64 (s.sp + 40#64) = _
  rw [write64_readOutside _ _ _ _ (separateOffset (i := 40) (j := 64) s.sp (by decide) (by decide))]
  exact word_roundtrip _ _ _

theorem writer_equal : WriterExpected := by
  intro base stage s e
  let t := writerState base stage s 8
  have run := fetchedWriter base stage s e 0 8 (by decide)
  rw [writerExplicit base stage s e] at run
  refine ⟨t, run, ?_, rfl, rfl, rfl, rfl, rfl, rfl, stagedValue s, stagedCapacity s, ?_⟩
  · have outputCode : apart (s.sp + 48) 16 (writerBase base) 128 :=
      apartSymm (by
        simpa only [BitVec.add_zero] using
          subApart e.writerStack (i := 0) (j := 48) (m := 128) (n := 16) (by decide) (by decide))
    have slotAligned (offset : Nat) (h : offset % 8 = 0) :
        (s.sp + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := e.stackAligned
      omega
    have slotExtent (offset extent : Nat) (h : offset + extent ≤ 80) :
        (s.sp + BitVec.ofNat 64 offset).toNat + extent ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := e.stackExtent
      omega
    have stagedRead (p : Word) (h : s.mem.canRead p 8 = true) :
        (writeWords s.mem (writerStores s)).canRead p 8 = true := by
      change (((s.mem.write64 (s.sp + 32) (ptr s 1)).write64 (s.sp + 40) 8).write64
        (s.sp + 64) (ptr s 0)).canRead p 8 = true
      repeat' apply write64_canRead
      exact h
    refine ⟨e.live, rfl, ?_, slotAligned 32 (by decide), slotAligned 40 (by decide),
      slotAligned 48 (by decide), slotExtent 32 8 (by decide), slotExtent 40 8 (by decide),
      slotExtent 48 16 (by decide), e.writerExtent, stagedRead _ e.inputReadable,
      stagedRead _ e.capacityReadable, ?_, ?_, ?_, ?_, ?_, ?_, e.stackAligned⟩
    · exact frameImage s.mem (writerPartial s 8) e.writerImage (writerSep e.writerStack)
    · change (writeWords s.mem (writerStores s)).canWrite (s.sp + 48) 16 = true
      rw [writeWords, statePerm]
      exact e.resultWritable
    · change ((writeWords s.mem (writerStores s)).read64 (s.sp + 32#64)).toNat < 2 ^ 62
      rw [stagedValue]
      exact e.valueBound
    · intro i j hi hj
      exact separateOffset (i := 32) (j := 48) (m := 8) (n := 16) s.sp (by decide) (by decide) i hi j hj
    · intro i j hi hj
      exact separateOffset (i := 40) (j := 48) (m := 8) (n := 16) s.sp (by decide) (by decide) i hi j hj
    · intro i j hi hj
      exact outputCode i hi j hj
    · change (writerResume base stage).toNat % 4 = 0
      have good : writerSetup stage + 8 < words.length := by
        have := stage.isLt
        change writerSetup stage + 8 < 100
        unfold writerSetup
        omega
      exact (e.image ⟨_, good⟩).1
  · intro i fixed low
    have non1 : i ≠ 0#5 := by intro eq; subst i; contradiction
    have non2 : i ≠ 1#5 := by intro eq; subst i; contradiction
    have non3 : i ≠ 2#5 := by intro eq; subst i; contradiction
    have non4 : i ≠ 30#5 := by intro eq; subst i; contradiction
    simp [t, writerState, ptr, State.readReg64, State.writeReg64, State.setMem, State.setPC,
      RegFile.write, RegFile.read, non1, non2, non3, non4]

theorem through_writer_equal : ThroughWriterExpected := by
  intro base stage s entry
  obtain ⟨initial, executed, calleeEntry, memory, stack, _, _, output, link, value, available, preserved⟩ :=
    writer_equal base stage s entry
  have termination := Quic.Vput.ARM64.equal.sufficientCapacity (writerBase base) initial calleeEntry
  obtain ⟨⟨ret, trace⟩, leaf⟩ := Option.isSome_iff_exists.mp termination
  have ref := Quic.Vput.ARM64.equal.referenceOutput (writerBase base) initial calleeEntry ret trace leaf
  obtain ⟨pc, retStack, live, _, registers⟩ :=
    Quic.Vput.ARM64.equal.callingConvention (writerBase base) initial calleeEntry ret trace leaf
  let v := UInt64.ofBitVec (Quic.Vput.ARM64.value initial)
  let n := UInt64.ofBitVec (Quic.Vput.ARM64.available initial)
  let resultWire := Quic.Vput.encode (UInt64.ofBitVec (ptr s 1)) entry.valueBound
  have room : n.toNat = 8 := by simpa [n] using congrArg BitVec.toNat available
  have cap : Quic.Vlen.width v calleeEntry.valueBound ≤ n.toNat := by
    rw [room]
    exact width_le ⟨v.toNat, calleeEntry.valueBound⟩
  have sameValue : (⟨v.toNat, calleeEntry.valueBound⟩ : EthLib.Networking.Quic.Varint) =
      ⟨(UInt64.ofBitVec (ptr s 1)).toNat, entry.valueBound⟩ :=
    Fin.ext (congrArg (fun w : Word => (UInt64.ofBitVec w).toNat) value)
  have encodeEq : Quic.Vput.encode v calleeEntry.valueBound = resultWire := by
    unfold Quic.Vput.encode resultWire
    rw [sameValue]
    rfl
  have successful : Quic.Vput.result v n calleeEntry.valueBound = .ok resultWire := by
    unfold Quic.Vput.result
    rw [if_neg (by omega : ¬ n.toNat < Quic.Vlen.width v calleeEntry.valueBound), encodeEq]
  change (match Quic.Vput.result v n calleeEntry.valueBound with
    | .error status => ptr ret 0 = status.toBitVec ∧ ret.mem = initial.mem
    | .ok wire => ptr ret 0 = 0 ∧ ret.mem.read64 (ptr initial 2) = BitVec.ofNat 64 wire.length ∧
        ∀ i (h : i < wire.length), ret.mem.read8 (Quic.Vput.wireAddress (ptr initial 2) i) = wire[i].toBitVec) at ref
  rw [successful, output] at ref
  refine ⟨initial, ret, trace, executed, leaf, ref.1, pc.trans link, retStack.trans stack,
    live, ref.2.1, ?_, ?_⟩
  · intro i hi
    have address : Quic.Vput.wireAddress (s.sp + 48) i = s.sp + 56 + BitVec.ofNat 64 i := by
      unfold Quic.Vput.wireAddress
      rw [BitVec.ofNat_add]
      bv_omega
    rw [← address]
    exact ref.2.2 i hi
  · intro i lower upper
    have h0 : i ≠ 0#5 := by intro eq; subst i; contradiction
    have h3 : i ≠ 3#5 := by intro eq; subst i; contradiction
    have h4 : i ≠ 4#5 := by intro eq; subst i; contradiction
    have h5 : i ≠ 5#5 := by intro eq; subst i; contradiction
    have noZeroReg : i ≠ 31#5 := by intro eq; subst i; contradiction
    have same : ptr ret i = ptr initial i := by
      simpa [ptr, State.readReg64, show (i == 31#5) = false by simp [noZeroReg]] using registers i h0 h3 h4 h5
    exact same.trans (preserved i lower upper)

end Quic.TPInt.ARM64
