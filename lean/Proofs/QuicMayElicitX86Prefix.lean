import Expected.QuicMayElicitX86Trace
import Expected.QuicMayElicitX86Frame
import Proofs.QuicRingFreeX86_64

namespace Quic.MayElicit.X86Frame

open X86
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private def offsets : List Nat := [0,4,8,13,18,23,28,33]

private def memAt (s : Cpu) (n : Nat) : Mem :=
  ((spilled s).take n).foldl (fun m (p, v) => m.writeSize .q p v) s.mem

private def stateAt (s : Cpu) (i : Nat) : Cpu :=
  if i = 0 then s else
  let c := (s.setFlags (Flags.sub .q s.regs.rsp 56 s.flags)).setReg .q .rsp (frame s)
  if i < 7 then { c with rip := s.rip + BitVec.ofNat 64 offsets[i]!, mem := memAt s (i - 1) }
  else
    let d := c.setReg .q .rsi (frame s + 40)
    if i = 7 then { d with rip := s.rip + 33, mem := memAt s 5 }
    else { d.setReg .q .rsp (s.regs.rsp - 64) with rip := s.rip - 0x5dc0, mem := memAt s 6 }

private def instruction (i : Nat) : Instr := (byteInstructions[i]!).2

private theorem andMask (a : Val) : a &&& 18446744073709551615#64 = a := BitVec.and_allOnes

private theorem subStep (s : Cpu) (live : s.ms = none) :
    step (instruction 0) s = stateAt s 1 := by
  simp [instruction, byteInstructions, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg,
    Cpu.setRip, Regs.get, Value.trunc, Flags.subResult, stateAt, frame, offsets, memAt, Size.mask, Size.bits, andMask]

private theorem movStep (s : Cpu) (r : GPR) (off : Val) (n : Nat) (live : s.ms = none) :
    step (spill r off n) s =
      { s with
        mem := s.mem.writeSize .q (s.regs.rsp + off) (s.regs.get r)
        rip := s.rip + BitVec.ofNat 64 n } := by
  simp [spill, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, Size.bytes, andMask]

private theorem leaStep (s : Cpu) (live : s.ms = none) :
    step (instruction 6) s =
      (s.setReg .q .rsi (s.regs.rsp + 40)).setRip (s.rip + 5) := by
  change step ⟨.lea .q .rsi { base := some .rsp, disp := 40 }, 5⟩ s = _
  simp [step, Cpu.stopped, live, Op.lockIllegal, Ea.offset, Regs.get]

private theorem callStep (s : Cpu) (displacement : Val) (live : s.ms = none)
    (target : canonical (s.rip + 5#64 + displacement) = true) :
    step ⟨.call (.rel displacement), 5⟩ s =
      (s.push .q (s.rip + 5#64)).setRip (s.rip + 5#64 + displacement) := by
  change (if s.stopped then s else
    if canonical (s.rip + 5#64 + displacement) then _ else _) = _
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, target, if_pos]

private theorem eval {base : Val} {s : Cpu} (e : Entry base s) (i : Nat) (hi : i < 8) :
    step (instruction i) (stateAt s i) = stateAt s (i + 1) := by
  have live := e.running
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact subStep s live
  · change step (spill .rdi 0 4) (stateAt s 1) = _
    rw [movStep (stateAt s 1) _ _ _ (show (stateAt s 1).ms = none from live)]
    simp [stateAt, frame, offsets, memAt, spilled, Cpu.setFlags, Cpu.setReg, Regs.set, Regs.get,
      Value.writeView, Value.trunc, BitVec.add_assoc]
  · change step (spill .rsi 8 5) (stateAt s 2) = _
    rw [movStep (stateAt s 2) _ _ _ (show (stateAt s 2).ms = none from live)]
    simp [stateAt, frame, offsets, memAt, spilled, Cpu.setFlags, Cpu.setReg, Regs.set, Regs.get,
      Value.writeView, Value.trunc, BitVec.add_assoc]
  · change step (spill .rdx 16 5) (stateAt s 3) = _
    rw [movStep (stateAt s 3) _ _ _ (show (stateAt s 3).ms = none from live)]
    simp [stateAt, frame, offsets, memAt, spilled, Cpu.setFlags, Cpu.setReg, Regs.set, Regs.get,
      Value.writeView, Value.trunc, BitVec.add_assoc]
  · change step (spill .rcx 24 5) (stateAt s 4) = _
    rw [movStep (stateAt s 4) _ _ _ (show (stateAt s 4).ms = none from live)]
    simp [stateAt, frame, offsets, memAt, spilled, Cpu.setFlags, Cpu.setReg, Regs.set, Regs.get,
      Value.writeView, Value.trunc, BitVec.add_assoc]
  · change step (spill .r8 32 5) (stateAt s 5) = _
    rw [movStep (stateAt s 5) _ _ _ (show (stateAt s 5).ms = none from live)]
    simp [stateAt, frame, offsets, memAt, spilled, Cpu.setFlags, Cpu.setReg, Regs.set, Regs.get,
      Value.writeView, Value.trunc, BitVec.add_assoc]
  · rw [leaStep (stateAt s 6) (show (stateAt s 6).ms = none from live)]
    simp [stateAt, frame, offsets, memAt, spilled, Cpu.setRip, Cpu.setFlags, Cpu.setReg, Regs.set, Regs.get,
      Value.writeView, Value.trunc, BitVec.add_assoc]
  · have target : (stateAt s 7).rip + 5#64 + (-0x5de6 : Val) = s.rip - 0x5dc0 := by
      simp only [stateAt, show ¬ (7 = 0) by decide, if_false, show ¬ 7 < 7 by decide,
        if_true, BitVec.add_assoc, show (33 : Val) + (5#64 + (-0x5de6 : Val)) = -0x5dc0 by decide,
        BitVec.sub_eq_add_neg]
    have canon : canonical ((stateAt s 7).rip + 5#64 + (-0x5de6 : Val)) = true := by
      rw [target, e.ip]
      exact e.destinationCanonical
    change step ⟨.call (.rel (-0x5de6)), 5⟩ (stateAt s 7) = _
    rw [callStep (stateAt s 7) _ (show (stateAt s 7).ms = none from live) canon, target]
    simp [stateAt, frame, offsets, memAt, spilled, Cpu.push, Cpu.setRip, Cpu.setFlags, Cpu.setReg,
      Regs.set, Regs.get, Cpu.writeMem, Value.writeView, Value.trunc, Size.bytes, BitVec.add_assoc]
    have stack : s.regs.rsp - 56#64 - 8#64 = s.regs.rsp - 64#64 := by
      bv_omega
    simp [stack]

private theorem memoryStable (s : Cpu) (base : Val) (e : Entry base s) (n i : Nat) (hi : i < prefixBytes.length) :
    (memAt s n).read (base + BitVec.ofNat 64 i) = s.mem.read (base + BitVec.ofNat 64 i) := by
  have outside (w : Val × Val) (member : w ∈ (spilled s).take n) (j : Nat) (hj : j < 8) :
      base + BitVec.ofNat 64 i ≠ w.1 + BitVec.ofNat 64 j := by
    have fromSpill := List.mem_of_mem_take member
    simp only [spilled, List.mem_cons, List.not_mem_nil, or_false] at fromSpill
    have separation (k : Nat) (hk : k + 8 ≤ 64) :
        base + BitVec.ofNat 64 i ≠ (s.regs.rsp - 64 + BitVec.ofNat 64 k) + BitVec.ofNat 64 j := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact Ne.symm (e.separated (k+j) i (by omega) hi)
    rcases fromSpill with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq : s.regs.rsp - 64 + BitVec.ofNat 64 8 = frame s := by unfold frame; bv_omega
      simpa only [eq] using separation 8 (by decide)
    · have eq : s.regs.rsp - 64 + BitVec.ofNat 64 16 = frame s + 8 := by unfold frame; bv_omega
      simpa only [eq] using separation 16 (by decide)
    · have eq : s.regs.rsp - 64 + BitVec.ofNat 64 24 = frame s + 16 := by unfold frame; bv_omega
      simpa only [eq] using separation 24 (by decide)
    · have eq : s.regs.rsp - 64 + BitVec.ofNat 64 32 = frame s + 24 := by unfold frame; bv_omega
      simpa only [eq] using separation 32 (by decide)
    · have eq : s.regs.rsp - 64 + BitVec.ofNat 64 40 = frame s + 32 := by unfold frame; bv_omega
      simpa only [eq] using separation 40 (by decide)
    · exact fun h => separation 0 (by decide) (by simpa using h)
  have frameWord (m : Mem) (slots : List (Val × Val))
      (separated : ∀ w ∈ slots, ∀ j, j < 8 → base + BitVec.ofNat 64 i ≠ w.1 + BitVec.ofNat 64 j) :
      (slots.foldl (fun m (p, v) => m.writeSize .q p v) m).read (base + BitVec.ofNat 64 i) =
      m.read (base + BitVec.ofNat 64 i) := by
    induction slots generalizing m with
    | nil => rfl
    | cons w slots ih =>
      rw [List.foldl_cons, ih _ (fun v hv => separated v (by simp [hv]))]
      exact Quic.RingFree.X86_64.writeOutput_frame m w.1 _ w.2 (separated w (by simp))
  exact frameWord s.mem ((spilled s).take n) outside

private theorem decodeAt (i : Nat) (hi : i < 8) :
    decode (prefixBytes.drop offsets[i]!) = some (instruction i) := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem fetchAt {base : Val} {s : Cpu} (e : Entry base s) (i : Nat) (hi : i < 8) :
    fetch base (stateAt s i) = some (instruction i) := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  have mem : (stateAt s i).mem = memAt s (min 5 (i - 1)) := by
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have ip : (stateAt s i).rip - base = BitVec.ofNat 64 offsets[i]! := by
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [stateAt, offsets, Cpu.setReg, Cpu.setFlags, e.ip, BitVec.add_sub_cancel] <;> bv_omega
  have image : (List.range prefixBytes.length).map (fun j =>
      UInt8.ofBitVec ((memAt s (min 5 (i - 1))).read (base + BitVec.ofNat 64 j))) = prefixBytes := by
    apply List.ext_getElem
    · simp
    · intro j left right
      have atj := e.image ⟨j, right⟩
      rw [List.getElem_map, List.getElem_range, memoryStable s base e _ j right]
      simpa using congrArg UInt8.ofBitVec atj
  have atNat : (BitVec.ofNat 64 offsets[i]!).toNat = offsets[i]! := by
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold fetch
  rw [mem, ip, atNat]
  rw [image]
  exact decodeAt i hi

private theorem fetchBlock {base : Val} {s : Cpu} (e : Entry base s) (i : Nat) (hi : i < 8)
    (fuel : Nat) : fetched base (stateAt s i) (fuel + 1) = fetched base (stateAt s (i + 1)) fuel := by
  rw [fetched, fetchAt e i hi]
  change fetched base (step (instruction i) (stateAt s i)) fuel = _
  rw [eval e i hi]

theorem fetched_prefix : PrefixExpected := by
  intro base s e
  refine ⟨stateAt s 8, ?_, e.running, ?_, ?_, rfl, ?_, ?_, rfl, rfl⟩
  · change fetched base (stateAt s 0) 8 = _
    rw [fetchBlock e 0 (by decide) 7, fetchBlock e 1 (by decide) 6, fetchBlock e 2 (by decide) 5,
      fetchBlock e 3 (by decide) 4, fetchBlock e 4 (by decide) 3, fetchBlock e 5 (by decide) 2,
      fetchBlock e 6 (by decide) 1, fetchBlock e 7 (by decide) 0]
    rfl
  all_goals simp [stateAt, frame, offsets, Cpu.setReg, Cpu.setFlags, Regs.set, Regs.get,
      Value.writeView, Value.trunc, e.ip]

open Resources

theorem prefix_trace {base : Val} {s : Cpu} (e : Entry base s)
    (ring : Val) :
    block (fetched base) (fetch base) s 8 =
      expectedBlock (gateKey s base ring) x86Prefix := by
  have path (i : Nat) (hi : i ≤ 8) (fuel : Nat) :
      fetched base s (fuel + i) = fetched base (stateAt s i) fuel := by
    induction i generalizing fuel with
    | zero => rfl
    | succ i ih =>
      rw [show fuel + i.succ = fuel + 1 + i by omega, ih (by omega)]
      exact fetchBlock e i hi fuel
  unfold block expectedBlock
  apply List.ext_getElem
  · rfl
  intro i hi hj
  rw [List.getElem_map, List.getElem_range, List.getElem_map]
  simp only [List.length_map, List.length_range] at hi
  have run : fetched base s i = some (stateAt s i) := by
    simpa only [Nat.zero_add] using path i (by omega) 0
  unfold sample
  rw [run]
  change (do let inst ← fetch base (stateAt s i)
             pure (observeGate (stateAt s i) inst)) = _
  rw [fetchAt e i hi]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [observeGate, instruction, byteInstructions, stateAt, spill, offsets, x86Prefix,
      Cpu.setReg, Cpu.setRip, Cpu.undefBit, Cpu.setFlags, Regs.set, Regs.get, Value.writeView,
      Value.trunc, Row.spans, Span.event, gateKey, addresses, link, frame, e.ip, Size.bytes, Size.bits,
      rd, wr, Ea.offset, Ea.addr, Cpu.getReg] <;> bv_omega

end Quic.MayElicit.X86Frame
