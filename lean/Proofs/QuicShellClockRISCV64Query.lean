import Proofs.QuicShellClockRISCV64Entropy
import Proofs.QuicShellClockFlow

noncomputable section
namespace Quic.ShellTime.RISCV64.ClockProof
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs read2 write2 add_immediate
  read5 read6 read9 read10 read11 read18 write5 write6 write9 write10 write11 write18
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}



theorem monoQuery (e : Loaded c l p s) (h : At c p s u 13 30)
    (arg : u.regs.get? .x9 = some p.arg) :
    ∃ t, Segment (engine c p) p.ret u [cpu .clock .linuxRV p 30 2 .none,cpu .clock .linuxRV p 32 2 .none,cpu .clock .linuxRV p 34 4 .none] t ∧
      At c p s t 13 38 ∧ Ready p t .kernel .monotonic ∧
      (args t).number = 113 ∧ (dest t).base = (Clock.scratch .linuxRV p) ∧
      t.regs.get? .x9 = some p.arg ∧ t.mem = u.mem := by
  let frame := p.frame .clock .linuxRV
  obtain ⟨seg1,at1⟩ := step30 e h
  let t1 := update p u 30 2 .x10 1
  have r9at1 : t1.regs.get? .x9 = some p.arg :=
    (updateOther p u 30 2 .x10 .x9 1 (by decide) (by decide) (by decide)).trans arg
  have r2at1 : t1.regs.get? .x2 = some frame :=
    (updateOther p u 30 2 .x10 .x2 1 (by decide) (by decide) (by decide)).trans h.sp
  have r10at1 : t1.regs.get? .x10 = some 1 :=
    updateHit p u 30 2 .x10 1 (by decide)
  obtain ⟨seg2,at2⟩ := step32 e at1 frame r2at1
  let t2 := update p t1 32 2 .x11 (frame+112)
  have r9at2 : t2.regs.get? .x9 = some p.arg :=
    (updateOther p t1 32 2 .x11 .x9 (frame+112) (by decide) (by decide) (by decide)).trans r9at1
  have r2at2 : t2.regs.get? .x2 = some frame :=
    (updateOther p t1 32 2 .x11 .x2 (frame+112) (by decide) (by decide) (by decide)).trans r2at1
  have r10at2 : t2.regs.get? .x10 = some 1 :=
    (updateOther p t1 32 2 .x11 .x10 (frame+112) (by decide) (by decide) (by decide)).trans r10at1
  have r11at2 : t2.regs.get? .x11 = some (frame+112) :=
    updateHit p t1 32 2 .x11 (frame+112) (by decide)
  obtain ⟨seg3,at3⟩ := step34 e at2
  let t3 := update p t2 34 4 .x17 113
  have r9at3 : t3.regs.get? .x9 = some p.arg :=
    (updateOther p t2 34 4 .x17 .x9 113 (by decide) (by decide) (by decide)).trans r9at2
  have r2at3 : t3.regs.get? .x2 = some frame :=
    (updateOther p t2 34 4 .x17 .x2 113 (by decide) (by decide) (by decide)).trans r2at2
  have r10at3 : t3.regs.get? .x10 = some 1 :=
    (updateOther p t2 34 4 .x17 .x10 113 (by decide) (by decide) (by decide)).trans r10at2
  have r11at3 : t3.regs.get? .x11 = some (frame+112) :=
    (updateOther p t2 34 4 .x17 .x11 113 (by decide) (by decide) (by decide)).trans r11at2
  have r17at3 : t3.regs.get? .x17 = some 113 :=
    updateHit p t2 34 4 .x17 113 (by decide)
  have num : (args t3).number = 113 := by simp [args,r17at3]
  refine ⟨t3,(seg1.append (seg2.append (seg3))),at3,?_,num,?_,r9at3,rfl⟩
  · refine ⟨(at3.stable.controls .cur_privilege (by decide)).trans e.privilege,at3.pc,at3.sp,
      by rw [r17at3];rfl,by rw [r10at3];rfl,by rw [r11at3];rfl,
      (fun _ _ eq => by cases eq),rfl,num,?_,?_⟩ <;>
      simp only [args,r10at3,r11at3,Option.getD_some] <;> rfl
  · unfold dest Clock.destination
    simp only [platform,Clock.linuxTime,ite_true,args,r11at3,r17at3,Option.getD_some]
    rfl

theorem wallQuery (e : Loaded c l p s) (h : At c p s u 13 80)
    (arg : u.regs.get? .x9 = some p.arg) :
    ∃ t, Segment (engine c p) p.ret u [cpu .clock .linuxRV p 80 2 .none,cpu .clock .linuxRV p 82 2 .none,cpu .clock .linuxRV p 84 4 .none] t ∧
      At c p s t 13 88 ∧ Ready p t .kernel .wall ∧
      (args t).number = 113 ∧ (dest t).base = (Clock.scratch .linuxRV p) ∧
      t.regs.get? .x9 = some p.arg ∧ t.mem = u.mem := by
  let frame := p.frame .clock .linuxRV
  obtain ⟨seg1,at1⟩ := step80 e h
  let t1 := update p u 80 2 .x10 0
  have r9at1 : t1.regs.get? .x9 = some p.arg :=
    (updateOther p u 80 2 .x10 .x9 0 (by decide) (by decide) (by decide)).trans arg
  have r2at1 : t1.regs.get? .x2 = some frame :=
    (updateOther p u 80 2 .x10 .x2 0 (by decide) (by decide) (by decide)).trans h.sp
  have r10at1 : t1.regs.get? .x10 = some 0 :=
    updateHit p u 80 2 .x10 0 (by decide)
  obtain ⟨seg2,at2⟩ := step82 e at1 frame r2at1
  let t2 := update p t1 82 2 .x11 (frame+112)
  have r9at2 : t2.regs.get? .x9 = some p.arg :=
    (updateOther p t1 82 2 .x11 .x9 (frame+112) (by decide) (by decide) (by decide)).trans r9at1
  have r2at2 : t2.regs.get? .x2 = some frame :=
    (updateOther p t1 82 2 .x11 .x2 (frame+112) (by decide) (by decide) (by decide)).trans r2at1
  have r10at2 : t2.regs.get? .x10 = some 0 :=
    (updateOther p t1 82 2 .x11 .x10 (frame+112) (by decide) (by decide) (by decide)).trans r10at1
  have r11at2 : t2.regs.get? .x11 = some (frame+112) :=
    updateHit p t1 82 2 .x11 (frame+112) (by decide)
  obtain ⟨seg3,at3⟩ := step84 e at2
  let t3 := update p t2 84 4 .x17 113
  have r9at3 : t3.regs.get? .x9 = some p.arg :=
    (updateOther p t2 84 4 .x17 .x9 113 (by decide) (by decide) (by decide)).trans r9at2
  have r2at3 : t3.regs.get? .x2 = some frame :=
    (updateOther p t2 84 4 .x17 .x2 113 (by decide) (by decide) (by decide)).trans r2at2
  have r10at3 : t3.regs.get? .x10 = some 0 :=
    (updateOther p t2 84 4 .x17 .x10 113 (by decide) (by decide) (by decide)).trans r10at2
  have r11at3 : t3.regs.get? .x11 = some (frame+112) :=
    (updateOther p t2 84 4 .x17 .x11 113 (by decide) (by decide) (by decide)).trans r11at2
  have r17at3 : t3.regs.get? .x17 = some 113 :=
    updateHit p t2 84 4 .x17 113 (by decide)
  have num : (args t3).number = 113 := by simp [args,r17at3]
  refine ⟨t3,(seg1.append (seg2.append (seg3))),at3,?_,num,?_,r9at3,rfl⟩
  · refine ⟨(at3.stable.controls .cur_privilege (by decide)).trans e.privilege,at3.pc,at3.sp,
      by rw [r17at3];rfl,by rw [r10at3];rfl,by rw [r11at3];rfl,
      (fun _ _ eq => by cases eq),rfl,num,?_,?_⟩ <;>
      simp only [args,r10at3,r11at3,Option.getD_some] <;> rfl
  · unfold dest Clock.destination
    simp only [platform,Clock.linuxTime,ite_true,args,r11at3,r17at3,Option.getD_some]
    rfl

end Quic.ShellTime.RISCV64.ClockProof
