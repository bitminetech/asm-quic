import Proofs.QuicDropSpaceRecordsARM64Ready

namespace Quic.DropSpaceRecords.ARM64
open Arm64 Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {b : Buffers} {s t u : State} {n : Nat}

theorem unitStep {i : Instr} {tail : List Event} (small : n < 63)
    (text : ImageAt b.base s.mem body) (running : s.status = .Running)
    (pc : s.pc = addr b.base n) (opcode : code n = i)
    (obs : observe s i = .fetch (addr b.base n) :: tail)
    (other : ∀ e ∈ tail, InBody b.base e)
    (eval : program.evalInst i s = t) :
    Route b s (.fetch (addr b.base n) :: tail) t := by
  have h := stepAt ⟨n,small⟩ pc running text (t := t) (opcode.symm ▸ eval)
  change Fetched s (observe s (code n)) t at h
  rw [opcode,obs] at h
  refine .scalar h ?_
  intro e he
  rcases List.mem_cons.mp he with rfl|mem
  · exact here b.base n small
  · exact other e mem

theorem tick {i : Instr} (small : n < 63)
    (text : ImageAt b.base s.mem body) (running : s.status = .Running)
    (pc : s.pc = addr b.base n) (opcode : code n = i) (obs : observe s i = [.fetch s.pc])
    (eval : program.evalInst i s = t) : Route b s [.fetch (addr b.base n)] t :=
  unitStep small text running pc opcode (by rw [obs,pc]) (by simp) eval

theorem advanceEq (h : s.pc = addr b.base n) :
    s.advancePC = s.setPC (addr b.base (n+1)) := by
  change s.setPC (s.pc+4) = _
  rw [h,nextAddr]

theorem move (s : State) (d r : BitVec 5) :
    program.evalInst (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr r) .LSL 0) s =
    (set s d (reg s r)).advancePC := by
  simp [program,Program.evalInst,execInstWithSvc,evalLogical,shiftVal,shift64,
    State.readReg,State.readReg64,State.writeReg,set,reg]

theorem addRegs (s : State) (d r k : BitVec 5) :
    program.evalInst (.addSubShift .W64 .ADD (.gpr d) (.gpr r) (.gpr k) .LSL 0) s =
    (set s d (reg s r + reg s k)).advancePC := Quic.RecordAt.ARM64.addExec 0 s d r k

theorem addImm (s : State) (d : BitVec 5) (r : Reg) (k : BitVec 12) :
    program.evalInst (.addSubImm .W64 .ADD (.gpr d) r k false) s =
      (set s d (s.readReg64 r + k.zeroExtend 64)).advancePC := by
  change (set s d (AddWithCarry64 (s.readReg64 r) (k.zeroExtend 64) false).1).advancePC = _
  rw [Quic.RecordAt.ARM64.noCarryAdd]

theorem saveStack (s : State) (d : BitVec 5) (al : s.spAligned = true)
    (ok : s.mem.canWrite (s.sp + 96) 8 = true) :
    program.evalInst (.str .X64 (.gpr d) (.Offset .sp 96)) s =
    (s.setMem (s.mem.write64 (s.sp+96) (reg s d))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [al]
  change (if !(s.mem.canWrite (s.sp+96) 8) then _ else _) = _
  rw [ok];rfl

theorem readStack (s : State) (al : s.spAligned = true)
    (ok : s.mem.canRead (s.sp + 104) 8 = true) :
    program.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 104)) s =
    (set s 0 (s.mem.read64 (s.sp+104))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [al]
  change (if !(s.mem.canRead (s.sp+104) 8) then _ else _) = _
  rw [ok];rfl

theorem callStep {disp : Word} (small : n < 63)
    (text : ImageAt b.base s.mem body) (running : s.status = .Running)
    (pc : s.pc = addr b.base n) (opcode : code n = .bl disp) (target : Word)
    (link : addr b.base n + disp = target) :
    Route b s [.fetch (addr b.base n)] ((set s 30 (addr b.base (n+1))).setPC target) := by
  subst target
  exact .scalar (branchLink b.base s ⟨n,small⟩ _ opcode pc running text)
    (by simpa using here b.base n small)


end Quic.DropSpaceRecords.ARM64
