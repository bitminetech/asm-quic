import Expected.QuicMayElicitX86Trace
import Expected.QuicMayElicitX86Exit
import Proofs.QuicRingFreeX86_64

namespace Quic.MayElicit.X86Frame

open X86
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def instructions (i : Nat) : Instr := (exitByteInstructions[i]!).2
private def offsets : List Nat := [0, 5, 8, 10, 14]

private def andAfter (s : Cpu) : Cpu :=
  let (af, u) := s.undefBit
  let t := u.setFlags (Flags.logic .q (exitResult s) af u.flags)
  (t.setReg .q .rax (exitResult s)).setRip (s.rip + 5)

private def storeAfter (s : Cpu) : Cpu :=
  { andAfter s with mem := exitMemory s, rip := s.rip + 8 }

private def clearAfter (s : Cpu) : Cpu :=
  let (af, u) := (storeAfter s).undefBit
  ((u.setFlags (Flags.logic .d 0 af u.flags)).setReg .d .rax 0).setRip (s.rip + 10)

private def addAfter (s : Cpu) : Cpu :=
  let t := clearAfter s
  ((t.setFlags (Flags.add .q s.regs.rsp 56 t.flags)).setReg .q .rsp (s.regs.rsp + 56)).setRip (s.rip + 14)

private def afterReturn (s : Cpu) : Cpu :=
  ((addAfter s).setReg .q .rsp (s.regs.rsp + 64)).setRip (returnTarget s)

private def stages (s : Cpu) : Nat → Cpu
  | 0 => s
  | 1 => andAfter s
  | 2 => storeAfter s
  | 3 => clearAfter s
  | 4 => addAfter s
  | _ => afterReturn s

private theorem fullMask (a : Val) : a &&& 18446744073709551615#64 = a := BitVec.and_allOnes

private theorem andEffect (s : Cpu) (live : s.ms = none) :
    step (instructions 0) s = andAfter s := by
  simp [instructions, exitByteInstructions, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Cpu.setRip, Regs.get, Value.trunc, Size.mask, Size.bits, fullMask, andAfter, exitResult]

private theorem storeEffect (s : Cpu) (live : s.ms = none) :
    step (instructions 1) (andAfter s) = storeAfter s := by
  have running : (andAfter s).ms = none := live
  simp [instructions, exitByteInstructions, step, Cpu.stopped, live, running, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, Size.bits,
    Cpu.undefBit, fullMask, storeAfter, andAfter, exitMemory, Size.bytes, BitVec.add_assoc]

private theorem clearEffect (s : Cpu) (live : s.ms = none) :
    step (instructions 2) (storeAfter s) = clearAfter s := by
  have running : (storeAfter s).ms = none := live
  have still : (andAfter s).ms = none := live
  simp [instructions, exitByteInstructions, step, Cpu.stopped, live, running, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Regs.get, Value.trunc,
    clearAfter, storeAfter, still, Cpu.setRip, Cpu.undefBit, Cpu.setFlags, Cpu.setReg, Regs.set, BitVec.add_assoc]

private theorem addEffect (s : Cpu) (live : s.ms = none) :
    step (instructions 3) (clearAfter s) = addAfter s := by
  have running : (clearAfter s).ms = none := live
  simp [instructions, exitByteInstructions, step, Cpu.stopped, live, running, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Regs.get, Value.trunc, Size.mask,
    Size.bits, fullMask, Flags.addResult, addAfter, clearAfter, storeAfter, andAfter, Cpu.setRip,
    Cpu.undefBit, Cpu.setFlags, Cpu.setReg, Regs.set, BitVec.add_assoc]

private theorem readReturnStable {base : Val} {s : Cpu} (e : ExitEntry base s) :
    (exitMemory s).readSize .q (s.regs.rsp + 56) = returnTarget s := by
  have unchanged (j : Nat) (hj : j < 8) :
      (exitMemory s).read (s.regs.rsp + 56 + BitVec.ofNat 64 j) =
        s.mem.read (s.regs.rsp + 56 + BitVec.ofNat 64 j) := by
    exact Quic.RingFree.X86_64.writeOutput_frame _ _ _ _ (fun i hi => Ne.symm (e.returnSeparate i j hi hj))
  have readN (a : Val) (n : Nat)
      (same : ∀ j, j < n → (exitMemory s).read (a + BitVec.ofNat 64 j) =
        s.mem.read (a + BitVec.ofNat 64 j)) :
      (exitMemory s).readN a n = s.mem.readN a n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      have head : (exitMemory s).read a = s.mem.read a := by simpa using same 0 (by omega)
      have tail := ih (a + 1) (fun i hi => by
        change (exitMemory s).read (a + BitVec.ofNat 64 1 + BitVec.ofNat 64 i) =
          s.mem.read (a + BitVec.ofNat 64 1 + BitVec.ofNat 64 i)
        have address : a + BitVec.ofNat 64 1 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (1+i) := by
          change a + BitVec.ofNat 64 1 + BitVec.ofNat 64 i = _
          rw [BitVec.add_assoc, BitVec.ofNat_add]
        simpa only [address] using same (1+i) (by omega))
      simp only [Mem.readN, head, tail]
  exact readN (s.regs.rsp + 56) 8 unchanged

private theorem rawReturn (s : Cpu) (live : s.ms = none)
    (canonicalTarget : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s =
      (s.setReg .q .rsp (s.regs.rsp + 8#64)).setRip (s.mem.readSize .q s.regs.rsp) := by
  change (if s.stopped then s else if canonical (s.mem.readSize .q s.regs.rsp) then _ else _) = _
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, canonicalTarget, if_pos]
  rfl

private theorem returnEffect {base : Val} {s : Cpu} (e : ExitEntry base s) :
    step (instructions 4) (addAfter s) = afterReturn s := by
  have running : (addAfter s).ms = none := e.running
  have target : (addAfter s).mem.readSize .q (addAfter s).regs.rsp = returnTarget s :=
    readReturnStable e
  have canonicalTarget : canonical ((addAfter s).mem.readSize .q (addAfter s).regs.rsp) = true := by
    rw [target]
    exact e.returnCanonical
  have stack : (addAfter s).regs.rsp + 8#64 = s.regs.rsp + 64#64 := by
    change s.regs.rsp + 56#64 + 8#64 = _
    bv_omega
  change step ⟨.ret, 1⟩ (addAfter s) = _
  rw [rawReturn _ running canonicalTarget, target, stack]
  rfl

private theorem decodeAt (i : Nat) (hi : i < 5) :
    exitDecode (exitBytes.drop offsets[i]!) = some (instructions i) := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem fetchAt {base : Val} {s : Cpu} (e : ExitEntry base s) (i : Nat) (hi : i < 5) :
    exitFetch base (stages s i) = some (instructions i) := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  have mem : ∀ j, j < exitBytes.length →
      (stages s i).mem.read (base + BitVec.ofNat 64 j) = s.mem.read (base + BitVec.ofNat 64 j) := by
    intro j hj
    have stable : (exitMemory s).read (base + BitVec.ofNat 64 j) = s.mem.read (base + BitVec.ofNat 64 j) :=
      Quic.RingFree.X86_64.writeOutput_frame _ _ _ _ (fun k hk => Ne.symm (e.codeSeparate k j hk hj))
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · exact stable
    · exact stable
    · exact stable
  have pc : ((stages s i).rip - base).toNat = offsets[i]! := by
    rcases cases with rfl | rfl | rfl | rfl | rfl <;>
      simp [stages, andAfter, storeAfter, clearAfter, addAfter, Cpu.setRip, e.ip, offsets] <;> bv_omega
  have image : (List.range exitBytes.length).map (fun j =>
      UInt8.ofBitVec ((stages s i).mem.read (base + BitVec.ofNat 64 j))) = exitBytes := by
    apply List.ext_getElem
    · simp
    · intro j left right
      rw [List.getElem_map, List.getElem_range, mem j right]
      simpa using congrArg UInt8.ofBitVec (e.image ⟨j, right⟩)
  unfold exitFetch
  rw [pc, image]
  exact decodeAt i hi

private theorem advance {base : Val} {s : Cpu} (e : ExitEntry base s) (i fuel : Nat) (hi : i < 5) :
    exitFetched base (stages s i) (fuel + 1) = exitFetched base (stages s (i+1)) fuel := by
  rw [exitFetched, fetchAt e i hi]
  change exitFetched base (step (instructions i) (stages s i)) fuel = _
  congr 1
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact andEffect s e.running
  · exact storeEffect s e.running
  · exact clearEffect s e.running
  · exact addEffect s e.running
  · exact returnEffect e

theorem fetched_exit : ExitExpected := by
  intro base s e
  refine ⟨afterReturn s, ?_, e.running, ?_, rfl, rfl, ?_, rfl⟩
  · change exitFetched base (stages s 0) 5 = _
    rw [advance e 0 4 (by decide), advance e 1 3 (by decide), advance e 2 2 (by decide),
      advance e 3 1 (by decide), advance e 4 0 (by decide)]
    rfl
  all_goals simp [afterReturn, addAfter, clearAfter, storeAfter, andAfter, Cpu.setRip, Cpu.undefBit,
    Cpu.setFlags, Cpu.setReg, Regs.set, Value.writeView, Value.trunc]

open Resources

theorem exit_trace {base : Val} {s : Cpu} (e : ExitEntry (base + 38 + 109) s)
    (initial : Cpu) (ring : Val) (hsp : s.regs.rsp = frame initial)
    (hout : s.regs.r8 = initial.regs.r8) :
    block (exitFetched (base + 38 + 109)) (exitFetch (base + 38 + 109)) s 5 =
      expectedBlock (gateKey initial base ring) (x86Suffix.drop 24) := by
  have path (i : Nat) (hi : i ≤ 5) (fuel : Nat) :
      exitFetched (base + 38 + 109) s (fuel + i) = exitFetched (base + 38 + 109) (stages s i) fuel := by
    induction i generalizing fuel with
    | zero => rfl
    | succ i ih =>
      rw [show fuel + i.succ = fuel + 1 + i by omega, ih (by omega)]
      exact advance e i fuel hi
  unfold block expectedBlock
  apply List.ext_getElem
  · rfl
  intro i hi hj
  rw [List.getElem_map, List.getElem_range, List.getElem_map]
  simp only [List.length_map, List.length_range] at hi
  have run : exitFetched (base + 38 + 109) s i = some (stages s i) := by
    simpa only [Nat.zero_add] using path i (by omega) 0
  unfold sample
  rw [run]
  change (do let inst ← exitFetch (base + 38 + 109) (stages s i)
             pure (observeGate (stages s i) inst)) = _
  rw [fetchAt e i hi]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [observeGate, instructions, exitByteInstructions, stages, andAfter, storeAfter, clearAfter, addAfter, x86Suffix, hsp, hout,
      Cpu.setReg, Cpu.setRip, Cpu.undefBit, Cpu.setFlags, Regs.set, Regs.get, Value.writeView,
      Value.trunc, Row.spans, Span.event, gateKey, addresses, link, frame, e.ip, Size.bytes, Size.bits,
      rd, wr, Ea.offset, Ea.addr, Cpu.getReg] <;> bv_omega

end Quic.MayElicit.X86Frame
