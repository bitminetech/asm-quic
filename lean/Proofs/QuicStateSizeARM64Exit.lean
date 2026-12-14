import Proofs.QuicStateSizeARM64Result

namespace Quic.StateSize.ARM64

open Arm64 hiding TraceEvent
open Quic.Baseline (Address Region Equal)
open Quic.Put24.Contract (Load Profile Event)
open Quic.Layout.ARM64 (OS configPtr extentPtr outputPtr byteAt)
open Quic.Layout.Registered (Observation)
open Quic.StateSize.Registered
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.CloseTimer.ARM64 (word_roundtrip write64_readOutside write64_canRead)
open Quic.ShellInit.ARM64 (saveBase saved slot saveWords savePre save readPair readLast alignedMask saveAligned atSite)
open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)

variable {os : OS} {l : Load os.profile} {a : Invocation os}
open Quic.Layout.ARM64 (readWord_at)

open Quic.Layout (Result Outcome status)
open Quic.Layout.ARM64 (ambient)
private theorem addImm (p : Program) (s : State) (dst src : Reg) (imm : BitVec 12) :
    p.evalInst (.addSubImm .W64 .ADD dst src imm false) s =
      (s.writeReg64 dst (s.readReg64 src + imm.zeroExtend 64)).advancePC := by
  change (s.writeReg64 dst (AddWithCarry64 (s.readReg64 src) (imm.zeroExtend 64) false).1).advancePC = _
  have h : (AddWithCarry64 (s.readReg64 src) (imm.zeroExtend 64) false).1 =
      s.readReg64 src + imm.zeroExtend 64 := by
    simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]
  rw [h]


theorem loaded (p : Program) (u : State)
    (aligned : u.spAligned = true)
    (allow : u.mem.canRead (u.sp + 16#64) 8 = true) :
    p.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 16)) u =
      (u.writeReg64 (.gpr 9) (u.mem.read64 (u.sp + 16))).advancePC := by
  simp [Program.evalInst,execInstWithSvc,execLdr,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,Memory.readSized,allow,State.writeReg,aligned,State.readReg64]

theorem branch (p : Program) (u : State) :
    p.evalInst (.cbz .W64 true .x0 12) u =
      if u.readReg64 .x0 ≠ 0 then u.setPC (u.pc + 12) else u.advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg]

def Rest (s u : State) :=
  u.sp = work s ∧ u.status = .Running ∧ ambient (u.writeReg64 .sp s.sp) = ambient s ∧
    u.regs.read 18 = s.regs.read 18 ∧ u.regs.read 31 = s.regs.read 31

theorem epilogue {os b s u} (e : Start os b s) (k : Saved s u.mem) (rest : Rest s u)
    (pc : u.pc = atSite b 19) :
    ∃ t, Fetched (program os b) u ((atSite b 19,none,none)::endTrace b s) t ∧
      t.mem = u.mem ∧ t.readReg64 .x0 = u.readReg64 .x0 ∧ savedFrame s t := by
  obtain ⟨sp,live,env,r18,r31⟩ := rest
  have step : Fetched (program os b) u [(atSite b 19,none,none)] (beginRestore b s u) := by
    refine retiredPost (t := u) (stepIndex := 19) e k.safe live pc (by simp [words])
      (i := .addSubImm .W64 .ADD .sp .sp 48 false)
      (by cases os <;> decide +kernel) (by change (u.pc,none,none) = _; rw [pc]) ?_
    rw [addImm]
    change (u.writeReg64 .sp (u.sp + 48)).setPC (u.pc+4) = _
    rw [sp,← save_eq,pc,atSite,BitVec.add_assoc]
    rfl
  obtain ⟨t,run,done⟩ := restore e k live env r18 r31
  exact ⟨t,step.append run,done⟩

theorem savedAfter (e : Entry os l a) {m} (k : Storage a.cpu m 12) (n : Address) :
    Saved a.cpu (m.write64 (extentPtr a.cpu) n) := by
  have out : MemoryFrame (resultRegion a.cpu).Contains m (m.write64 (extentPtr a.cpu) n) :=
    .word _ _ _ (fun _ hi => inside e.geometry.outputValid hi)
  refine ⟨(k.safe.weaken (fun _ h => Or.inl h)).trans (out.weaken (fun _ h => Or.inr h)),?_⟩
  intro i hi
  exact (out.read64 _ (fun j hj => frameApart e (r := (buffers l a).output) (by simp)
    _ (e.start.inSave i hi j hj))).trans (k.restore i hi)

def exitTrace (b : Address) (s : State) (ok : Bool) : List TraceEvent :=
  [(atSite b 16,none,none)] ++
  (if ok then [(atSite b 17,some (work s+16,8),none),(atSite b 18,none,some (extentPtr s,8))] else []) ++
  ((atSite b 19,none,none)::endTrace b s)

def finalMem (s : State) : Memory :=
  let m := laidOut s (reference (cfg s))
  match output (cfg s) with
  | some n => m.write64 (extentPtr s) (BitVec.ofNat 64 n)
  | none => m

end Quic.StateSize.ARM64
