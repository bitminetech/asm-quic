import Expected.QuicSetLossTimerRFCX86_64LossSchedule
import Expected.QuicSetLossTimerRFCX86_64Space
import Proofs.QuicSetLossTimerRFCX86_64Lookup
import Proofs.QuicSpaceContract
import Proofs.QuicRd8X86_64

/-! The six-instruction replay follows the checked space proof and leaves the linked
call establishment to the timer's two CALL instructions. -/
namespace Quic.SetLossTimer.RFC9002.X86_64.SpaceLeaf

open X86 Quic.Baseline Quic.Put24.Contract Quic.Space.Registered
open Quic.Space.X86_64 (input ambient nonvolatile)
local notation "Fetched" => Quic.Space.X86_64.Fetched
local notation "fetch" => Quic.Space.X86_64.fetch
local notation "observe" => Quic.Space.X86_64.observe
local notation "decode" => Quic.Space.X86_64.decode
local notation "memoryImage" => Quic.Space.X86_64.memoryImage
local notation "image" => Quic.Space.Registered.image
open Quic.Rd8.X86_64 (cleared clearRax ret writeOutput_frame output_preserves_return allOnes)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 7000000

private def loadInput : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi}), 3⟩
private def scale : Instr := ⟨.imulr .q .rax (.reg .rax) (some 496), 7⟩
private def addBase : Instr := ⟨.bin .add .q (.reg .rax) (.imm 344), 6⟩
private def storeOutput : Instr := ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩

private theorem fetchedAt {base : Val} {s t u : Cpu} {events : List TraceEvent} {i : Instr}
    {event : TraceEvent} (n : Nat) (bounded : n < 22) (loaded : memoryImage base s.mem = image .linuxX86)
    (running : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 n)
    (decoded : decode ((image .linuxX86).drop n) = some i) (seen : observe s i = event)
    (next : step i s = t) (tail : Fetched base t events u) : Fetched base s (event :: events) u := by
  rw [← seen]
  apply Quic.Space.X86_64.Fetched.next running
  · unfold Quic.Space.X86_64.fetch
    rw [loaded, pc, BitVec.add_comm base, BitVec.add_sub_cancel]
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2^64 by omega)] using decoded
  · rw [next]
    exact tail

private theorem stableImage {base output value : Val} {m : Mem}
    (loaded : memoryImage base m = image .linuxX86)
    (apart : ∀ i j, i < 22 → j < 8 → base + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) :
    memoryImage base (m.writeSize .q output value) = image .linuxX86 := by
  rw [← loaded]
  unfold Quic.Space.X86_64.memoryImage
  apply List.map_congr_left
  intro i hi
  exact congrArg UInt8.ofBitVec (writeOutput_frame m output _ value (fun j hj => apart i j (List.mem_range.mp hi) hj))

private def scaled (s : Cpu) : Cpu :=
  let (sf, s₁) := s.undefBit
  let (zf, s₂) := s₁.undefBit
  let (af, s₃) := s₂.undefBit
  let (pf, s₄) := s₃.undefBit
  let overflow := Value.imulOverflow .q s.regs.rax 496
  {s₄ with
    regs := {s.regs with rax := s.regs.rax * 496}
    flags := Flags.mulFlags overflow sf zf af pf s.flags
    rip := s.rip + 7}

private theorem load_effect (s : Cpu) (live : s.ms = none) :
    step loadInput s = {s with regs := {s.regs with rax := input s}, rip := s.rip + 3} := by
  simp [loadInput, input, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes]

private theorem scale_effect (s : Cpu) (live : s.ms = none) (valid : validIndex s.regs.rax) :
    step scale s = scaled s := by
  rcases valid_values _ valid with q | q | q <;>
    simp [scale, scaled, step, Cpu.stopped, live, Op.lockIllegal, X86.imulrEncodable,
      Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, Value.imulPair, q,
      show (Size.q != Size.b) = true by decide] <;> rfl

private theorem add_effect (s : Cpu) (live : s.ms = none) :
    step addBase s = {s with
      regs := {s.regs with rax := s.regs.rax + 344}
      flags := Flags.add .q s.regs.rax 344 s.flags
      rip := s.rip + 6} := by
  simp [addBase, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Flags.addResult]

private theorem store_effect (s : Cpu) (live : s.ms = none) :
    step storeOutput s = {s with mem := s.mem.writeSize .q s.regs.rsi s.regs.rax, rip := s.rip + 3} := by
  simp [storeOutput, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, allOnes]

theorem equal : SpaceExpected := by
  intro base s e
  let value := Quic.Space.Registered.result (input s)
  let s1 := {s with regs := {s.regs with rax := input s}, rip := s.rip + 3}
  let s2 := scaled s1
  let s3 := {s2 with
    regs := {s2.regs with rax := value}
    flags := Flags.add .q s2.regs.rax 344 s2.flags
    rip := s2.rip + 6}
  let s4 := {s3 with mem := s.mem.writeSize .q s.regs.rsi value, rip := s3.rip + 3}
  let s5 := cleared s4
  let t := {s5 with regs := {s5.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp}
  have h0 : step loadInput s = s1 := load_effect s e.running
  have h1 : step scale s1 = s2 := scale_effect s1 e.running e.index
  have h2 : step addBase s2 = s3 := by
    rw [add_effect s2 e.running]
    change ({s2 with
      regs := {s2.regs with rax := input s * 496 + 344}
      flags := Flags.add .q s2.regs.rax 344 s2.flags
      rip := s2.rip + 6} : Cpu) = s3
    rw [arithmetic _ e.index]
  have h3 : step storeOutput s3 = s4 := store_effect s3 e.running
  have h4 : step Quic.Rd8.X86_64.clearStatus s4 = s5 := clearRax s4 e.running
  have stack := output_preserves_return s.mem s.regs.rsi s.regs.rsp value e.outputStack
  have canon : canonical (s5.mem.readSize .q s5.regs.rsp) = true := by
    change canonical ((s.mem.writeSize .q s.regs.rsi value).readSize .q s.regs.rsp) = true
    rw [stack]
    exact e.canonicalReturn
  have h5 : step Quic.Rd8.X86_64.returnInstruction s5 = t := by
    rw [ret s5 e.running canon]
    change ({s5 with
      regs := {s5.regs with rsp := s.regs.rsp + 8}
      rip := (s.mem.writeSize .q s.regs.rsi value).readSize .q s.regs.rsp} : Cpu) = t
    rw [stack]
  have loaded := e.image
  have imageOut := stableImage loaded e.outputCode (value := value)
  refine ⟨_, t, ?_, rfl, rfl, rfl, rfl, e.running, rfl, ?_, ?_⟩
  · refine fetchedAt 0 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h0 ?_
    · simpa using e.pc
    · simp [e.pc, loadInput, Quic.Space.X86_64.observe, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 3 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h1 ?_
    · simp [e.pc, s1]
    · simp [e.pc, s1, scale, Quic.Space.X86_64.observe]
    refine fetchedAt 10 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h2 ?_
    · simp [e.pc, s2, s1, scaled, BitVec.add_assoc]
    · simp [e.pc, s2, s1, scaled, BitVec.add_assoc, addBase, Quic.Space.X86_64.observe]
    refine fetchedAt 16 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h3 ?_
    · simp [e.pc, s3, s2, s1, scaled, BitVec.add_assoc]
    · simp [e.pc, s3, s2, s1, scaled, BitVec.add_assoc, storeOutput, Quic.Space.X86_64.observe, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 19 (by decide) imageOut e.running ?_ (by decide +kernel) ?_ h4 ?_
    · simp [e.pc, s4, s3, s2, s1, scaled, BitVec.add_assoc]
    · simp [e.pc, s4, s3, s2, s1, scaled, BitVec.add_assoc, Quic.Rd8.X86_64.clearStatus, Quic.Space.X86_64.observe]
    refine fetchedAt 21 (by decide) imageOut e.running ?_ (by decide +kernel) ?_ h5 (.done _)
    · simp [e.pc, s5, s4, s3, s2, s1, scaled, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s5, s4, s3, s2, s1, scaled, cleared, Cpu.undefBit, BitVec.add_assoc,
        Quic.Rd8.X86_64.returnInstruction, Quic.Space.X86_64.observe]
  · simp [t, s5, s4, s3, s2, s1, scaled, cleared, Cpu.undefBit, nonvolatile]
  · simp [t, s5, s4, s3, s2, s1, scaled, cleared, Cpu.undefBit,
      ambient, Flags.logic, Flags.add, Flags.fromResult, Flags.mulFlags]

end Quic.SetLossTimer.RFC9002.X86_64.SpaceLeaf


namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.SetLossTimer.X86_64 (observe)
open Quic.PTOPeriod (apart)
open Quic.CloseTimer.X86_64 (foldRead subApart separateOffset stableWord read_write_word)
open Quic.Space.X86_64 (nonvolatile)

theorem lookup_schedule_equal : LookupScheduleExpected := by
  intro base probe s e
  let stack := s.regs.rsp - 8
  let cap := lookupAt base probe 21
  have indexAt : stack + BitVec.ofNat 64 8 = s.regs.rsp := by unfold stack; bv_omega
  have outputAt : stack + BitVec.ofNat 64 16 = s.regs.rsp + 8 := by unfold stack; bv_omega
  have timer16 : apart base image.length stack 16 := by
    simpa only [BitVec.add_zero] using subApart e.timerFrame (i := 0) (j := 0)
      (m := image.length) (n := 16) (by omega) (by decide)
  have leaf8 : apart (spaceBase base) 22 stack 8 := by
    simpa only [BitVec.add_zero] using subApart e.leafFrame (i := 0) (j := 0)
      (m := 22) (n := 8) (by decide) (by decide)
  have leafSlot (offset : Nat) (bounded : offset + 8 ≤ 24) :
      apart (spaceBase base) 22 (stack + BitVec.ofNat 64 offset) 8 := by
    simpa only [BitVec.add_zero] using subApart e.leafFrame (i := 0) (j := offset)
      (m := 22) (n := 8) (by decide) bounded
  have leafIndex : apart (spaceBase base) 22 s.regs.rsp 8 := by
    rw [← indexAt]
    exact leafSlot 8 (by decide)
  have leafOutput : apart (spaceBase base) 22 (s.regs.rsp + 8) 8 := by
    rw [← outputAt]
    exact leafSlot 16 (by decide)
  have stackIndex : apart s.regs.rsp 8 stack 8 := by
    intro i hi j hj
    exact fun he => (separateOffset stack (i := 0) (j := 8) (m := 8) (n := 8)
      (by decide) (by decide) j hj i hi)
      (by simpa only [BitVec.add_zero, indexAt] using he.symm)
  have stackOutput : apart stack 8 (s.regs.rsp + 8) 8 := by
    simpa only [BitVec.add_zero, outputAt] using
      separateOffset stack (i := 0) (j := 16) (m := 8) (n := 8) (by decide) (by decide)
  obtain ⟨timerTrace, u, run, timerObs, uLoc, uLive, uRegs, uMem, _, uAmbient⟩ :=
    lookup_call_with_ambient base probe s e.live e.pc e.timerImage timer16 e.target
  have leafImage : Quic.Space.X86_64.memoryImage (spaceBase base) u.mem =
      Quic.Space.Registered.image .linuxX86 := by
    rw [← e.leafImage]
    unfold Quic.Space.X86_64.memoryImage
    apply List.map_congr_left
    intro i hi
    apply congrArg UInt8.ofBitVec
    rw [uMem]
    refine foldRead [(s.regs.rsp, s.regs.rbp), (stack, cap)] (spaceBase base) 22 s.mem ?_ i
      (List.mem_range.mp hi)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact leafIndex
    · exact leaf8
  have leafIndexWord : Quic.Space.X86_64.input u = s.regs.rbp := by
    unfold Quic.Space.X86_64.input
    rw [uMem, uRegs]
    exact (stableWord _ _ _ _ stackIndex).trans (read_write_word _ _ _)
  have leafReturnWord : u.mem.readSize .q u.regs.rsp = cap := by
    rw [uMem, uRegs]
    exact read_write_word _ _ _
  have leafEntry : SpaceEntry (spaceBase base) u := by
    refine ⟨uLive, uLoc, leafImage, ?_, ?_, ?_, ?_⟩
    · rw [leafIndexWord]
      exact e.index
    · rw [leafReturnWord]
      exact e.continuation
    · intro i j hi hj
      rw [uRegs]
      exact stackOutput i hi j hj
    · intro i j hi hj
      rw [uRegs]
      exact leafOutput i hi j hj
  obtain ⟨leafTrace, t, leafRun, leafObs, tMem, tLoc, tRsp, tLive, tStatus, tRegs, tAmbient⟩ :=
    SpaceLeaf.equal _ u leafEntry
  have leafSchedule : leafTrace = publicLookupLeaf base s.regs.rsp := by
    rw [leafObs, uRegs]
    rfl
  refine ⟨u, t, (show timerTrace = publicLookup base s.regs.rsp probe from timerObs) ▸ run, leafSchedule ▸ leafRun, ?_, ?_, tLive, tStatus, ?_, ?_, ?_⟩
  · rw [tLoc, leafReturnWord]
  · rw [tRsp, uRegs]
    exact indexAt
  · rw [tRegs]
    unfold nonvolatile
    rw [uRegs]
  · rw [tMem, leafIndexWord, uMem, uRegs]
  · exact tAmbient.trans uAmbient

theorem lookup_return_with_ambient :
  ∀ base probe s, LookupEntry base probe s →
    ∃ timerTrace leafTrace u t,
      Fetched base s timerTrace u ∧
      Quic.Space.X86_64.Fetched (spaceBase base) u leafTrace t ∧
      timerTrace.length + leafTrace.length = 11 ∧
      t.rip = lookupAt base probe 21 ∧ t.regs.rsp = s.regs.rsp ∧
      t.ms = none ∧ t.regs.rax = 0 ∧ nonvolatile t = nonvolatile s ∧
      t.mem = ((s.mem.writeSize .q s.regs.rsp s.regs.rbp).writeSize .q
        (s.regs.rsp - 8) (lookupAt base probe 21)).writeSize .q
        (s.regs.rsp + 8) (Quic.Space.Registered.result s.regs.rbp) ∧
      Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s := by
  intro base probe s entry
  obtain ⟨u, t, call, leaf, rest⟩ := lookup_schedule_equal base probe s entry
  exact ⟨_, _, u, t, call, leaf, rfl, rest⟩

theorem lookup_return_equal : LookupReturnExpected := by
  intro base probe s entry
  obtain ⟨timerTrace, leafTrace, called, t, timerRun, leafRun, timing, pc, sp, live, status, kept, mem, _⟩ :=
    lookup_return_with_ambient base probe s entry
  exact ⟨timerTrace, leafTrace, called, t, timerRun, leafRun, timing, pc, sp, live, status, kept, mem⟩

end Quic.SetLossTimer.RFC9002.X86_64
