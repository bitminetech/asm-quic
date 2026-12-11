import Expected.QuicStreamHandleARM64
import Proofs.QuicCloseTimerARM64Prefix

namespace Quic.StreamHandle.ARM64

open Arm64 Quic.Baseline
open Quic.CloseTimer.ARM64 (stableImage subApart write64_canWrite)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

theorem wrapper_bytes (profile : Quic.Put24.Contract.Profile)
    (h : profile = .linuxArm ∨ profile = .windowsArm ∨ profile = .macosArm) :
    Linked.image profile =
      words.flatMap fun word => (List.range 4).map fun i =>
        UInt8.ofBitVec (word.extractLsb' (8 * i) 8) := by
  rcases h with rfl | rfl | rfl <;> decide +kernel

private def instruction : Nat → Instr
  | 0 => .stp .W64 (.gpr 29) .lr (.PreIndex .sp (-32#64))
  | 1 => .addSubImm .W64 .ADD (.gpr 29) .sp 0 false
  | 2 => .addSubShift .W64 .SUB (.gpr 9) (.gpr 1) (.gpr 0) .LSL 0
  | 3 => .str .X64 (.gpr 9) (.Offset .sp 16)
  | 4 => .moveWide .W64 .MOVZ (.gpr 9) 352 0
  | 5 => .str .X64 (.gpr 9) (.Offset .sp 24)
  | 6 => .logicalShift .W64 .ORR (.gpr 4) .xzr (.gpr 2) .LSL 0
  | 7 => .addSubImm .W64 .ADD (.gpr 1) (.gpr 0) 928 false
  | 8 => .addSubImm .W64 .ADD (.gpr 2) .sp 24 false
  | 9 => .addSubImm .W64 .ADD (.gpr 3) .sp 16 false
  | _ => .bl (-232#64)

private def partialMem (s : State) (i : Nat) : Memory :=
  ((saves s).take (if i = 0 then 0 else if i < 4 then 2 else if i < 6 then 3 else 4)).foldl
    (fun m (address, value) => m.write64 address value) s.mem

private def s1 (base : Address) (s : State) : State :=
  (((s.setMem (partialMem s 1)).writeReg64 .sp (frame s))).setPC (base + 4)

private def s2 (base : Address) (s : State) : State :=
  ((s1 base s).writeReg64 (.gpr 29) (frame s)).setPC (base + 8)

private def s3 (base : Address) (s : State) : State :=
  ((s2 base s).writeReg64 (.gpr 9) (argument s 1 - argument s 0)).setPC (base + 12)

private def s4 (base : Address) (s : State) : State :=
  ((s3 base s).setMem (partialMem s 4)).setPC (base + 16)

private def s5 (base : Address) (s : State) : State :=
  ((s4 base s).writeReg64 (.gpr 9) 352).setPC (base + 20)

private def s6 (base : Address) (s : State) : State :=
  ((s5 base s).setMem (partialMem s 6)).setPC (base + 24)

private def s7 (base : Address) (s : State) : State :=
  ((s6 base s).writeReg64 (.gpr 4) (argument s 2)).setPC (base + 28)

private def s8 (base : Address) (s : State) : State :=
  ((s7 base s).writeReg64 (.gpr 1) (argument s 0 + 928)).setPC (base + 32)

private def s9 (base : Address) (s : State) : State :=
  ((s8 base s).writeReg64 (.gpr 2) (frame s + 24)).setPC (base + 36)

private def s10 (base : Address) (s : State) : State :=
  ((s9 base s).writeReg64 (.gpr 3) (frame s + 16)).setPC (base + 40)

private def s11 (base : Address) (s : State) : State :=
  ((s10 base s).writeReg64 .lr (base + 44)).setPC (base + 40 + (-232#64))

private def stateAt (base : Address) (s : State) (i : Nat) : State :=
  match i with
  | 0 => s
  | 1 => s1 base s
  | 2 => s2 base s
  | 3 => s3 base s
  | 4 => s4 base s
  | 5 => s5 base s
  | 6 => s6 base s
  | 7 => s7 base s
  | 8 => s8 base s
  | 9 => s9 base s
  | 10 => s10 base s
  | _ => s11 base s

private theorem advance {s : State} {base : Address} {start stop : Nat}
    (hp : s.pc = base + BitVec.ofNat 64 start) (tick : start + 4 = stop) :
    s.advancePC = s.setPC (base + BitVec.ofNat 64 stop) := by
  unfold State.advancePC
  rw [hp, BitVec.add_assoc, ← BitVec.ofNat_add, tick]
  rfl

private theorem decoded (i : Fin 11) : decode words[i.val]! = some (instruction i) := by
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
      i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h <;>
    rw [h] <;> decide +kernel

private theorem alignedMask (a : Address) (h : a.toNat % 16 = 0) : a &&& 15#64 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod a.toNat 4).trans h

private theorem frameMask {s : State} (alignment : s.sp.toNat % 16 = 0) :
    frame s &&& 15#64 = 0 := by
  apply alignedMask
  unfold frame
  rw [BitVec.toNat_sub]
  have bound := s.sp.isLt
  change (2^64 - 32 + s.sp.toNat) % 2^64 % 16 = 0
  omega

private theorem subCorrect (a b : Address) : 1#64 + (~~~a + b) = b - a := by bv_omega

private theorem savePre (p : Program) (s : State) (off : Address)
    (align : s.spAligned = true) (lo : s.mem.canWrite (s.sp + off) 8 = true)
    (hi : s.mem.canWrite (s.sp + off + 8) 8 = true) :
    p.evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp off)) s =
      ((s.setMem ((s.mem.write64 (s.sp + off) (argument s 29)).write64
        (s.sp + off + 8) (argument s 30))).writeReg64 .sp (s.sp + off)).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [align]
  change (if !(s.mem.canWrite (s.sp + off) 8 && s.mem.canWrite (s.sp + off + 8) 8) then _ else _) = _
  rw [lo, hi]
  rfl

private theorem initialStage {base : Address} {s : State} (e : SetupEntry base s) :
    (program base).evalInst (instruction 0) (stateAt base s 0) = stateAt base s 1 := by
  have al : s.spAligned = true := by simp [State.spAligned, alignedMask _ e.alignment]
  have w0 : s.mem.canWrite (frame s) 8 = true := by simpa [atOffset] using e.stackWritable 0
  have w1 : s.mem.canWrite (frame s + 8) 8 = true := e.stackWritable 1
  change (program base).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp _)) s = _
  have w0' : s.mem.canWrite (s.sp + (-32#64)) 8 = true := by rw [← BitVec.sub_eq_add_neg]; exact w0
  have w1' : s.mem.canWrite (s.sp + (-32#64) + 8) 8 = true := by rw [← BitVec.sub_eq_add_neg]; exact w1
  rw [savePre _ _ _ al w0' w1', ← BitVec.sub_eq_add_neg]
  have save : ((s.mem.write64 (frame s) (argument s 29)).write64
      (frame s + 8) (argument s 30)) = partialMem s 1 := by simp [partialMem, saves]
  change ((s.setMem ((s.mem.write64 (frame s) (argument s 29)).write64
    (frame s + 8) (argument s 30))).writeReg64 .sp (frame s)).advancePC = s1 base s
  rw [save]
  apply advance (start := 0) (stop := 4) _ (by decide)
  change s.pc = base + 0#64
  rw [BitVec.add_zero]
  exact e.pc

private theorem addImm (p : Program) (s : State) (dst src : Reg) (imm : BitVec 12) :
    p.evalInst (.addSubImm .W64 .ADD dst src imm false) s =
      (s.writeReg64 dst (s.readReg64 src + imm.zeroExtend 64)).advancePC := by
  change (s.writeReg64 dst (AddWithCarry64 (s.readReg64 src) (imm.zeroExtend 64) false).1).advancePC = _
  have h : (AddWithCarry64 (s.readReg64 src) (imm.zeroExtend 64) false).1 =
      s.readReg64 src + imm.zeroExtend 64 := by
    simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]
  rw [h]

private theorem subRegs (p : Program) (s : State) (dst src sub : Reg) :
    p.evalInst (.addSubShift .W64 .SUB dst src sub .LSL 0) s =
      (s.writeReg64 dst (s.readReg64 src - s.readReg64 sub)).advancePC := by
  change (s.writeReg64 dst (AddWithCarry64 (s.readReg64 src)
    (~~~(shift64 (s.readReg64 sub) .LSL 0)) true).1).advancePC = _
  simp only [shift64, Nat.zero_mod, BitVec.shiftLeft_zero]
  have h : (AddWithCarry64 (s.readReg64 src) (~~~(s.readReg64 sub)) true).1 =
      s.readReg64 src - s.readReg64 sub := by
    simp [AddWithCarry64, BitVec.setWidth_add, BitVec.setWidth_not, subCorrect]
  rw [h]

private theorem copyReg (p : Program) (s : State) (dst src : Reg) :
    p.evalInst (.logicalShift .W64 .ORR dst .xzr src .LSL 0) s =
      (s.writeReg64 dst (s.readReg64 src)).advancePC := by
  change (s.writeReg64 dst (0 ||| (s.readReg64 src <<< 0))).advancePC = _
  simp

private theorem spill (p : Program) (s : State) (r : Reg) (off : Address)
    (aligned : s.spAligned = true) (writable : s.mem.canWrite (s.sp + off) 8 = true) :
    p.evalInst (.str .X64 r (.Offset .sp off)) s =
      (s.setMem (s.mem.write64 (s.sp + off) (s.readReg64 r))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canWrite (s.sp + off) 8) then _ else _) = _
  rw [writable]
  rfl

private theorem stage1 {base : Address} {s : State} :
    (program base).evalInst (instruction 1) (stateAt base s 1) = stateAt base s 2 := by
  simp only [instruction]
  rw [addImm]
  change ((s1 base s).writeReg64 (.gpr 29) (frame s + 0#64)).advancePC = s2 base s
  rw [BitVec.add_zero]
  exact advance (start := 4) (stop := 8) rfl (by decide)

private theorem stage2 {base : Address} {s : State} :
    (program base).evalInst (instruction 2) (stateAt base s 2) = stateAt base s 3 := by
  simp only [instruction]
  rw [subRegs]
  exact advance (start := 8) (stop := 12) rfl (by decide)

private theorem stage3 {base : Address} {s : State} (e : SetupEntry base s) :
    (program base).evalInst (instruction 3) (stateAt base s 3) = stateAt base s 4 := by
  simp only [instruction]
  have align : (stateAt base s 3).spAligned = true := by
    change (frame s &&& 15#64 == 0) = true
    rw [frameMask e.alignment]
    rfl
  have writable : (stateAt base s 3).mem.canWrite ((stateAt base s 3).sp + 16) 8 = true := by
    have hw : s.mem.canWrite (frame s + 16) 8 = true := e.stackWritable 2
    change (partialMem s 3).canWrite (frame s + 16) 8 = true
    simpa [partialMem, saves, write64_canWrite] using hw
  rw [spill _ _ _ _ align writable]
  rw [show (stateAt base s 3).sp = frame s from rfl, show
    (stateAt base s 3).readReg64 (.gpr 9) = argument s 1 - argument s 0 from rfl]
  have newMem : (stateAt base s 3).mem.write64 (frame s + 16) (argument s 1 - argument s 0) =
      partialMem s 4 := by
    rw [show (stateAt base s 3).mem = partialMem s 3 from rfl]
    simp [partialMem, saves]
  rw [newMem]
  change ((s3 base s).setMem (partialMem s 4)).advancePC = s4 base s
  exact advance (start := 12) (stop := 16) rfl (by decide)

private theorem stage4 {base : Address} {s : State} :
    (program base).evalInst (instruction 4) (stateAt base s 4) = stateAt base s 5 := by
  exact advance (start := 16) (stop := 20) rfl (by decide)

private theorem stage5 {base : Address} {s : State} (e : SetupEntry base s) :
    (program base).evalInst (instruction 5) (stateAt base s 5) = stateAt base s 6 := by
  simp only [instruction]
  have align : (stateAt base s 5).spAligned = true := by
    change (frame s &&& 15#64 == 0) = true
    rw [frameMask e.alignment]
    rfl
  have writable : (stateAt base s 5).mem.canWrite ((stateAt base s 5).sp + 24) 8 = true := by
    have hw : s.mem.canWrite (frame s + 24) 8 = true := e.stackWritable 3
    change (partialMem s 5).canWrite (frame s + 24) 8 = true
    simpa [partialMem, saves, write64_canWrite] using hw
  rw [spill _ _ _ _ align writable]
  rw [show (stateAt base s 5).sp = frame s from rfl, show
    (stateAt base s 5).readReg64 (.gpr 9) = 352 from rfl]
  have newMem : (stateAt base s 5).mem.write64 (frame s + 24) 352 =
      partialMem s 6 := by
    rw [show (stateAt base s 5).mem = partialMem s 5 from rfl]
    simp [partialMem, saves]
  rw [newMem]
  change ((s5 base s).setMem (partialMem s 6)).advancePC = s6 base s
  exact advance (start := 20) (stop := 24) rfl (by decide)

private theorem stage6 {base : Address} {s : State} :
    (program base).evalInst (instruction 6) (stateAt base s 6) = stateAt base s 7 := by
  simp only [instruction]
  rw [copyReg]
  exact advance (start := 24) (stop := 28) rfl (by decide)

private theorem stage7 {base : Address} {s : State} :
    (program base).evalInst (instruction 7) (stateAt base s 7) = stateAt base s 8 := by
  simp only [instruction]
  rw [addImm]
  exact advance (start := 28) (stop := 32) rfl (by decide)

private theorem stage8 {base : Address} {s : State} :
    (program base).evalInst (instruction 8) (stateAt base s 8) = stateAt base s 9 := by
  simp only [instruction]
  rw [addImm]
  exact advance (start := 32) (stop := 36) rfl (by decide)

private theorem stage9 {base : Address} {s : State} :
    (program base).evalInst (instruction 9) (stateAt base s 9) = stateAt base s 10 := by
  simp only [instruction]
  rw [addImm]
  exact advance (start := 36) (stop := 40) rfl (by decide)

private theorem stage10 {base : Address} {s : State} :
    (program base).evalInst (instruction 10) (stateAt base s 10) = stateAt base s 11 := by
  change (((s10 base s).writeReg64 .lr (base + 40 + 4)).setPC
    (base + 40 + (-232#64))) = _
  rw [BitVec.add_assoc base 40 4]
  rfl

private theorem stages {base : Address} {s : State} (e : SetupEntry base s) (i : Fin 11) :
    (program base).evalInst (instruction i) (stateAt base s i) = stateAt base s (i.val + 1) := by
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
      i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
  exact initialStage e
  exact stage1
  exact stage2
  exact stage3 e
  exact stage4
  exact stage5 e
  exact stage6
  exact stage7
  exact stage8
  exact stage9
  exact stage10

private theorem codeStable {base : Address} {s : State} (e : SetupEntry base s) (i : Nat) :
    HasImage base (partialMem s i) := by
  have cover (w : Address × Address)
      (h : w ∈ saves s) : Quic.PTOPeriod.apart base 52 w.1 8 := by
    have word (j : Nat) (bound : j + 8 ≤ 32) :
        Quic.PTOPeriod.apart base 52 (atOffset (frame s) j) 8 := by
      intro k hk l hl
      simp only [atOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact e.stackCodeApart k hk (j+l) (by omega)
    simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · simpa [atOffset] using word 0 (by decide)
    · exact word 8 (by decide)
    · exact word 16 (by decide)
    · exact word 24 (by decide)
  have fold (xs : List (Address × Address)) (m : Memory) (code : HasImage base m)
      (h : ∀ w ∈ xs, Quic.PTOPeriod.apart base 52 w.1 8) :
      HasImage base (xs.foldl (fun mem (addr, value) => mem.write64 addr value) m) := by
    induction xs generalizing m with
    | nil => exact code
    | cons w ws ih =>
      exact ih _ (stableImage code (h w (by simp))) (fun row mem => h row (by simp [mem]))
  exact fold _ _ e.code (fun w mem => cover w (List.mem_of_mem_take mem))

private theorem pcBefore {base : Address} {s : State} (e : SetupEntry base s) (i : Fin 11) :
    (stateAt base s i).pc = atOffset base (4 * i.val) := by
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
      i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
  · simpa only [stateAt, atOffset, Nat.mul_zero, BitVec.add_zero] using e.pc
  all_goals rfl

private theorem memoryBefore (base : Address) (s : State) (i : Fin 11) :
    (stateAt base s i).mem = partialMem s i := by
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
      i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
  all_goals rfl

private theorem pcStatus (s : State) (pc : Address) : (s.setPC pc).status = s.status := rfl
private theorem memStatus (s : State) (m : Memory) : (s.setMem m).status = s.status := rfl
private theorem regStatus (s : State) (r : Reg) (v : Address) : (s.writeReg64 r v).status = s.status := rfl

private theorem stateStatus {base : Address} {s : State} (i : Nat) :
    (stateAt base s i).status = s.status := by
  cases i with
  | zero => rfl
  | succ n =>
    have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
        n = 7 ∨ n = 8 ∨ n = 9 ∨ 10 ≤ n := by omega
    rcases choices with h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | rw [h]; simp only [stateAt, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10,
          pcStatus, memStatus, regStatus]
      | have equal : stateAt base s n.succ = s11 base s := by
          unfold stateAt
          split <;> first | rfl | omega
        rw [equal]
        simp only [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, pcStatus, memStatus, regStatus]

private theorem runningBefore {base : Address} {s : State} (e : SetupEntry base s) (i : Fin 11) :
    (stateAt base s i).status = .Running :=
  (stateStatus i.val).trans e.running

private theorem one {base : Address} {s u : State} {trace : List Quic.Handle.Registered.TraceEvent}
    (e : SetupEntry base s) (i : Fin 11)
    (tail : Fetched (program base) (stateAt base s (i.val + 1)) trace u) :
    Fetched (program base) (stateAt base s i)
      (observe (stateAt base s i) (instruction i) :: trace) u := by
  apply Fetched.next (runningBefore e i)
  · have within : i.val < words.length := by change i.val < 13; have := i.isLt; omega
    obtain ⟨align, permission, word⟩ := codeStable e i ⟨i.val, within⟩
    rw [pcBefore e i]
    simp only [memoryBefore, program, Program.fetchMem, align, permission, word, Bool.not_true]
    change decode words[i.val] = some (instruction i)
    simpa [getElem!_pos words i.val within] using decoded i
  · rwa [stages e i]

theorem setup : SetupExpected := by
  intro base s e
  have finalLive : (stateAt base s 11).status = .Running := (stateStatus 11).trans e.running
  refine ⟨stateAt base s 11, ?_, finalLive, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · have t10 := one e ⟨10, by decide⟩ (.done (stateAt base s 11))
    have t9 := one e ⟨9, by decide⟩ t10
    have t8 := one e ⟨8, by decide⟩ t9
    have t7 := one e ⟨7, by decide⟩ t8
    have t6 := one e ⟨6, by decide⟩ t7
    have t5 := one e ⟨5, by decide⟩ t6
    have t4 := one e ⟨4, by decide⟩ t5
    have t3 := one e ⟨3, by decide⟩ t4
    have t2 := one e ⟨2, by decide⟩ t3
    have t1 := one e ⟨1, by decide⟩ t2
    have t0 := one e ⟨0, by decide⟩ t1
    change Fetched (program base) s
      ([observe s (instruction 0), (base + 4, none, none), (base + 8, none, none),
        (base + 12, none, some (frame s + 16, 8)), (base + 16, none, none),
        (base + 20, none, some (frame s + 24, 8)), (base + 24, none, none),
        (base + 28, none, none), (base + 32, none, none), (base + 36, none, none),
        (base + 40, none, none)]) (stateAt base s 11) at t0
    have first : observe s (instruction 0) = (base, none, some (frame s, 16)) := by
      change (s.pc, none, some (s.sp + (-32#64), 16)) = _
      rw [e.pc, ← BitVec.sub_eq_add_neg]
      rfl
    rw [first] at t0
    exact t0
  · intro i a b c d x f l
    change i ≠ 1#5 at a
    change i ≠ 2#5 at b
    change i ≠ 3#5 at c
    change i ≠ 4#5 at d
    change i ≠ 9#5 at x
    change i ≠ 29#5 at f
    change i ≠ 30#5 at l
    simp [stateAt, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, State.setPC, State.setMem, State.writeReg64, State.writeReg, RegFile.read,
      RegFile.write, a, b, c, d, x, f, l]

theorem finish : FinishExpected := by
  intro base s e
  let restore : Instr := .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 32)
  let ret : Instr := .ret .lr
  let after := (((s.writeReg64 .sp (s.sp + 32)).writeReg64 (.gpr 29)
    (s.mem.read64 s.sp)).writeReg64 .lr (s.mem.read64 (s.sp + 8))).setPC (base + 48)
  let final := after.setPC (s.mem.read64 (s.sp + 8))
  have restored : (program base).evalInst restore s = after := by
    change (if !s.spAligned then _ else _) = _
    rw [e.alignment]
    change (if !(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8) 8) then _ else _) = _
    rw [e.lowReadable, e.highReadable]
    simp [State.advancePC, State.setPC, State.setMem, State.writeReg64, State.writeReg,
      State.readReg64, State.readReg, Memory.readSized, e.pc, after, Reg.lr, BitVec.add_assoc]
  have loadAt (i : Fin words.length) (st : State) (hpc : st.pc = atOffset base (4 * i.val))
      (hmem : st.mem = s.mem) (inst : Instr) (h : decode words[i.val] = some inst) :
      (program base).fetchMem st.mem st.pc = some inst := by
    obtain ⟨align, perm, listed⟩ := e.code i
    rw [hpc, hmem]
    simp only [program, Program.fetchMem, align, perm, listed, h, Bool.not_true]
    rfl
  have loadPair := loadAt ⟨11, by decide⟩ s e.pc rfl restore (by decide +kernel)
  have loadRet := loadAt ⟨12, by decide⟩ after rfl rfl ret (by decide +kernel)
  have tail : Fetched (program base) after [(base + 48, none, none)] final :=
    .next (show after.status = .Running from e.running) loadRet (.done _)
  have all : Fetched (program base) s (observe s restore :: [(base + 48, none, none)]) final := by
    apply Fetched.next e.running loadPair
    rwa [restored]
  have observed : observe s restore = (base + 44, some (s.sp, 16), none) := by
    change (s.pc, some (s.sp, 16), none) = _
    rw [e.pc]
  rw [observed] at all
  refine ⟨final, all, e.running, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i fp lr
  change i ≠ 29#5 at fp
  change i ≠ 30#5 at lr
  simp [final, after, State.setPC, State.writeReg64, State.writeReg, RegFile.read, RegFile.write, fp, lr]

end Quic.StreamHandle.ARM64
