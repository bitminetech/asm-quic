import Proofs.QuicShellClockRISCV64Kernel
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



open Quic.ShellClock (Bytes)

theorem askLinux (e : Loaded c l p s) {now unix : Word} {xs : Bytes}
    (h : Filling c p s now unix xs u) (len : xs.length+n = 32) (pos : 0 < n) :
    ∃ t, Segment (engine c p) p.ret u (Clock.askPlan p .linuxRV) t ∧
      At c p s t 13 136 ∧ Ready p t .kernel (.entropy (32-n) n) ∧
      (args t).number = 278 ∧ dest t = Clock.remaining p xs.length n ∧
      t.regs.get? .x9 = some p.arg ∧ t.regs.get? .x18 = some (BitVec.ofNat 64 xs.length) ∧
      t.mem = u.mem := by
  let idx := BitVec.ofNat 64 xs.length
  have small : idx.toNat < 32 := by
    simp [idx];omega
  obtain ⟨seg1,at1⟩ := step108 e h.toAt
  let t1 := update p u 108 4 .x5 32
  have r9at1 : t1.regs.get? .x9 = some p.arg :=
    (updateOther p u 108 4 .x5 .x9 32 (by decide) (by decide) (by decide)).trans h.arg
  have r18at1 : t1.regs.get? .x18 = some idx :=
    (updateOther p u 108 4 .x5 .x18 32 (by decide) (by decide) (by decide)).trans h.index
  have r5at1 : t1.regs.get? .x5 = some 32 :=
    updateHit p u 108 4 .x5 32 (by decide)
  obtain ⟨seg2,at2⟩ := skip112 e at1 idx r18at1 32 r5at1 (beforeLimit _ small)
  let t2 := branch p t1 112 4 116 false
  have r9at2 : t2.regs.get? .x9 = some p.arg :=
    (branchOther p t1 112 4 116 false .x9 (by decide) (by decide)).trans r9at1
  have r18at2 : t2.regs.get? .x18 = some idx :=
    (branchOther p t1 112 4 116 false .x18 (by decide) (by decide)).trans r18at1
  obtain ⟨seg3,at3⟩ := step116 e at2 p.arg r9at2
  let t3 := update p t2 116 4 .x10 (p.arg+16)
  have r9at3 : t3.regs.get? .x9 = some p.arg :=
    (updateOther p t2 116 4 .x10 .x9 (p.arg+16) (by decide) (by decide) (by decide)).trans r9at2
  have r18at3 : t3.regs.get? .x18 = some idx :=
    (updateOther p t2 116 4 .x10 .x18 (p.arg+16) (by decide) (by decide) (by decide)).trans r18at2
  have r10at3 : t3.regs.get? .x10 = some (p.arg+16) :=
    updateHit p t2 116 4 .x10 (p.arg+16) (by decide)
  obtain ⟨seg4,at4⟩ := step120 e at3 (p.arg+16) r10at3 idx r18at3
  let t4 := update p t3 120 2 .x10 (p.arg+16+ idx)
  have r9at4 : t4.regs.get? .x9 = some p.arg :=
    (updateOther p t3 120 2 .x10 .x9 (p.arg+16+ idx) (by decide) (by decide) (by decide)).trans r9at3
  have r18at4 : t4.regs.get? .x18 = some idx :=
    (updateOther p t3 120 2 .x10 .x18 (p.arg+16+ idx) (by decide) (by decide) (by decide)).trans r18at3
  have r10at4 : t4.regs.get? .x10 = some (p.arg+16+ idx) :=
    updateHit p t3 120 2 .x10 (p.arg+16+ idx) (by decide)
  obtain ⟨seg5,at5⟩ := step122 e at4
  let t5 := update p t4 122 4 .x11 32
  have r9at5 : t5.regs.get? .x9 = some p.arg :=
    (updateOther p t4 122 4 .x11 .x9 32 (by decide) (by decide) (by decide)).trans r9at4
  have r18at5 : t5.regs.get? .x18 = some idx :=
    (updateOther p t4 122 4 .x11 .x18 32 (by decide) (by decide) (by decide)).trans r18at4
  have r10at5 : t5.regs.get? .x10 = some (p.arg+16+ idx) :=
    (updateOther p t4 122 4 .x11 .x10 32 (by decide) (by decide) (by decide)).trans r10at4
  have r11at5 : t5.regs.get? .x11 = some 32 :=
    updateHit p t4 122 4 .x11 32 (by decide)
  obtain ⟨seg6,at6⟩ := step126 e at5 32 r11at5 idx r18at5
  let t6 := update p t5 126 4 .x11 (32- idx)
  have r9at6 : t6.regs.get? .x9 = some p.arg :=
    (updateOther p t5 126 4 .x11 .x9 (32- idx) (by decide) (by decide) (by decide)).trans r9at5
  have r18at6 : t6.regs.get? .x18 = some idx :=
    (updateOther p t5 126 4 .x11 .x18 (32- idx) (by decide) (by decide) (by decide)).trans r18at5
  have r10at6 : t6.regs.get? .x10 = some (p.arg+16+ idx) :=
    (updateOther p t5 126 4 .x11 .x10 (32- idx) (by decide) (by decide) (by decide)).trans r10at5
  have r11at6 : t6.regs.get? .x11 = some (32- idx) :=
    updateHit p t5 126 4 .x11 (32- idx) (by decide)
  obtain ⟨seg7,at7⟩ := step130 e at6
  let t7 := update p t6 130 2 .x12 0
  have r9at7 : t7.regs.get? .x9 = some p.arg :=
    (updateOther p t6 130 2 .x12 .x9 0 (by decide) (by decide) (by decide)).trans r9at6
  have r18at7 : t7.regs.get? .x18 = some idx :=
    (updateOther p t6 130 2 .x12 .x18 0 (by decide) (by decide) (by decide)).trans r18at6
  have r10at7 : t7.regs.get? .x10 = some (p.arg+16+ idx) :=
    (updateOther p t6 130 2 .x12 .x10 0 (by decide) (by decide) (by decide)).trans r10at6
  have r11at7 : t7.regs.get? .x11 = some (32- idx) :=
    (updateOther p t6 130 2 .x12 .x11 0 (by decide) (by decide) (by decide)).trans r11at6
  have r12at7 : t7.regs.get? .x12 = some 0 :=
    updateHit p t6 130 2 .x12 0 (by decide)
  obtain ⟨seg8,at8⟩ := step132 e at7
  let t8 := update p t7 132 4 .x17 278
  have r9at8 : t8.regs.get? .x9 = some p.arg :=
    (updateOther p t7 132 4 .x17 .x9 278 (by decide) (by decide) (by decide)).trans r9at7
  have r18at8 : t8.regs.get? .x18 = some idx :=
    (updateOther p t7 132 4 .x17 .x18 278 (by decide) (by decide) (by decide)).trans r18at7
  have r10at8 : t8.regs.get? .x10 = some (p.arg+16+ idx) :=
    (updateOther p t7 132 4 .x17 .x10 278 (by decide) (by decide) (by decide)).trans r10at7
  have r11at8 : t8.regs.get? .x11 = some (32- idx) :=
    (updateOther p t7 132 4 .x17 .x11 278 (by decide) (by decide) (by decide)).trans r11at7
  have r12at8 : t8.regs.get? .x12 = some 0 :=
    (updateOther p t7 132 4 .x17 .x12 278 (by decide) (by decide) (by decide)).trans r12at7
  have r17at8 : t8.regs.get? .x17 = some 278 :=
    updateHit p t7 132 4 .x17 278 (by decide)
  have addr : p.arg+16+ idx = plus p.arg (16+xs.length) := by
    rw [plus,BitVec.ofNat_add,BitVec.add_assoc];rfl
  have left : 32- idx = BitVec.ofNat 64 n := by
    have eq : (32 : Word) = idx + BitVec.ofNat 64 n := by unfold idx; rw [← BitVec.ofNat_add,len] <;> rfl
    rw [eq,BitVec.add_comm,BitVec.add_sub_cancel]
  refine ⟨t8,(seg1.append (seg2.append (seg3.append (seg4.append (seg5.append (seg6.append (seg7.append (seg8)))))))),at8,?_,?_,?_,r9at8,r18at8,rfl⟩
  · refine ⟨(at8.stable.controls .cur_privilege (by decide)).trans e.privilege,at8.pc,at8.sp,
      by rw [r17at8];rfl,by rw [r10at8];rfl,by rw [r11at8];rfl,
      fun _ _ _ => by rw [r12at8];rfl,?_⟩
    rw [show 32-n = xs.length by omega]
    refine ⟨len,pos,rfl,?_,?_,?_,?_⟩ <;>
      simp only [args,r17at8,r10at8,r11at8,r12at8,Option.getD_some,addr,left] <;> rfl
  · simp [args,r17at8]
  · have number : (args t8).number = 278 := by simp [args,r17at8]
    unfold dest Clock.destination
    simp only [platform,number,Clock.linuxTime,if_neg (show (278 : Word) ≠ 113 by decide)]
    simp only [args,r10at8,r11at8,Option.getD_some,addr,left]
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl

end Quic.ShellTime.RISCV64.ClockProof
