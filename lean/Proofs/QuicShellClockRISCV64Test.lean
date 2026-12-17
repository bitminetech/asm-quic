import Proofs.QuicShellClockRISCV64Query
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




theorem failedTime (x : BitVec 64) (bad : 2^64-4095 ≤ x.toNat) :
    zopz0zKzJ_u x (-4096+1) = true := by
  simp [zopz0zKzJ_u,Sail.BitVec.toNatInt]
  omega

theorem monoOK (e : Loaded c l p s) (h : At c p s u 13 42) (arg : u.regs.get? .x9 = some p.arg)
    (value : u.regs.get? .x10 = some 0) :
    ∃ t, Segment (engine c p) p.ret u (Clock.monoTestPlan p .linuxRV) t ∧
      At c p s t 13 50 ∧ t.regs.get? .x9 = some p.arg ∧ t.mem = u.mem := by
  obtain ⟨seg1,at1⟩ := step42 e h
  let t1 := update p u 42 2 .x31 (-4096)
  have r9at1 : t1.regs.get? .x9 = some p.arg :=
    (updateOther p u 42 2 .x31 .x9 (-4096) (by decide) (by decide) (by decide)).trans arg
  have r10at1 : t1.regs.get? .x10 = some 0 :=
    (updateOther p u 42 2 .x31 .x10 (-4096) (by decide) (by decide) (by decide)).trans value
  have r31at1 : t1.regs.get? .x31 = some (-4096) :=
    updateHit p u 42 2 .x31 (-4096) (by decide)
  obtain ⟨seg2,at2⟩ := step44 e at1 (-4096) r31at1
  let t2 := update p t1 44 2 .x31 (-4096+1)
  have r9at2 : t2.regs.get? .x9 = some p.arg :=
    (updateOther p t1 44 2 .x31 .x9 (-4096+1) (by decide) (by decide) (by decide)).trans r9at1
  have r10at2 : t2.regs.get? .x10 = some 0 :=
    (updateOther p t1 44 2 .x31 .x10 (-4096+1) (by decide) (by decide) (by decide)).trans r10at1
  have r31at2 : t2.regs.get? .x31 = some (-4096+1) :=
    updateHit p t1 44 2 .x31 (-4096+1) (by decide)
  obtain ⟨seg3,at3⟩ := skip46 e at2 0 r10at2 (-4096+1) r31at2 (by decide +kernel)
  let t3 := branch p t2 46 4 50 false
  have r9at3 : t3.regs.get? .x9 = some p.arg :=
    (branchOther p t2 46 4 50 false .x9 (by decide) (by decide)).trans r9at2
  have r10at3 : t3.regs.get? .x10 = some 0 :=
    (branchOther p t2 46 4 50 false .x10 (by decide) (by decide)).trans r10at2
  exact ⟨t3,(seg1.append (seg2.append (seg3))),at3,r9at3,rfl⟩

theorem monoFailed (e : Loaded c l p s) (h : At c p s u 13 42) (arg : u.regs.get? .x9 = some p.arg)
    (x : Word) (value : u.regs.get? .x10 = some x) (bad : 2^64-4095 ≤ x.toNat) :
    ∃ t, Segment (engine c p) p.ret u (Clock.monoTestPlan p .linuxRV) t ∧
      At c p s t 13 152 ∧ t.regs.get? .x9 = some p.arg ∧ t.mem = u.mem := by
  obtain ⟨seg1,at1⟩ := step42 e h
  let t1 := update p u 42 2 .x31 (-4096)
  have r9at1 : t1.regs.get? .x9 = some p.arg :=
    (updateOther p u 42 2 .x31 .x9 (-4096) (by decide) (by decide) (by decide)).trans arg
  have r10at1 : t1.regs.get? .x10 = some x :=
    (updateOther p u 42 2 .x31 .x10 (-4096) (by decide) (by decide) (by decide)).trans value
  have r31at1 : t1.regs.get? .x31 = some (-4096) :=
    updateHit p u 42 2 .x31 (-4096) (by decide)
  obtain ⟨seg2,at2⟩ := step44 e at1 (-4096) r31at1
  let t2 := update p t1 44 2 .x31 (-4096+1)
  have r9at2 : t2.regs.get? .x9 = some p.arg :=
    (updateOther p t1 44 2 .x31 .x9 (-4096+1) (by decide) (by decide) (by decide)).trans r9at1
  have r10at2 : t2.regs.get? .x10 = some x :=
    (updateOther p t1 44 2 .x31 .x10 (-4096+1) (by decide) (by decide) (by decide)).trans r10at1
  have r31at2 : t2.regs.get? .x31 = some (-4096+1) :=
    updateHit p t1 44 2 .x31 (-4096+1) (by decide)
  obtain ⟨seg3,at3⟩ := take46 e at2 x r10at2 (-4096+1) r31at2 (failedTime x bad)
  let t3 := branch p t2 46 4 152 true
  have r9at3 : t3.regs.get? .x9 = some p.arg :=
    (branchOther p t2 46 4 152 true .x9 (by decide) (by decide)).trans r9at2
  have r10at3 : t3.regs.get? .x10 = some x :=
    (branchOther p t2 46 4 152 true .x10 (by decide) (by decide)).trans r10at2
  exact ⟨t3,(seg1.append (seg2.append (seg3))),at3,r9at3,rfl⟩

theorem wallOK (e : Loaded c l p s) (h : At c p s u 13 92) (arg : u.regs.get? .x9 = some p.arg)
    (value : u.regs.get? .x10 = some 0) :
    ∃ t, Segment (engine c p) p.ret u (Clock.wallTestPlan p .linuxRV) t ∧
      At c p s t 13 100 ∧ t.regs.get? .x9 = some p.arg ∧ t.mem = u.mem := by
  obtain ⟨seg1,at1⟩ := step92 e h
  let t1 := update p u 92 2 .x31 (-4096)
  have r9at1 : t1.regs.get? .x9 = some p.arg :=
    (updateOther p u 92 2 .x31 .x9 (-4096) (by decide) (by decide) (by decide)).trans arg
  have r10at1 : t1.regs.get? .x10 = some 0 :=
    (updateOther p u 92 2 .x31 .x10 (-4096) (by decide) (by decide) (by decide)).trans value
  have r31at1 : t1.regs.get? .x31 = some (-4096) :=
    updateHit p u 92 2 .x31 (-4096) (by decide)
  obtain ⟨seg2,at2⟩ := step94 e at1 (-4096) r31at1
  let t2 := update p t1 94 2 .x31 (-4096+1)
  have r9at2 : t2.regs.get? .x9 = some p.arg :=
    (updateOther p t1 94 2 .x31 .x9 (-4096+1) (by decide) (by decide) (by decide)).trans r9at1
  have r10at2 : t2.regs.get? .x10 = some 0 :=
    (updateOther p t1 94 2 .x31 .x10 (-4096+1) (by decide) (by decide) (by decide)).trans r10at1
  have r31at2 : t2.regs.get? .x31 = some (-4096+1) :=
    updateHit p t1 94 2 .x31 (-4096+1) (by decide)
  obtain ⟨seg3,at3⟩ := skip96 e at2 0 r10at2 (-4096+1) r31at2 (by decide +kernel)
  let t3 := branch p t2 96 4 100 false
  have r9at3 : t3.regs.get? .x9 = some p.arg :=
    (branchOther p t2 96 4 100 false .x9 (by decide) (by decide)).trans r9at2
  have r10at3 : t3.regs.get? .x10 = some 0 :=
    (branchOther p t2 96 4 100 false .x10 (by decide) (by decide)).trans r10at2
  exact ⟨t3,(seg1.append (seg2.append (seg3))),at3,r9at3,rfl⟩

theorem wallFailed (e : Loaded c l p s) (h : At c p s u 13 92) (arg : u.regs.get? .x9 = some p.arg)
    (x : Word) (value : u.regs.get? .x10 = some x) (bad : 2^64-4095 ≤ x.toNat) :
    ∃ t, Segment (engine c p) p.ret u (Clock.wallTestPlan p .linuxRV) t ∧
      At c p s t 13 152 ∧ t.regs.get? .x9 = some p.arg ∧ t.mem = u.mem := by
  obtain ⟨seg1,at1⟩ := step92 e h
  let t1 := update p u 92 2 .x31 (-4096)
  have r9at1 : t1.regs.get? .x9 = some p.arg :=
    (updateOther p u 92 2 .x31 .x9 (-4096) (by decide) (by decide) (by decide)).trans arg
  have r10at1 : t1.regs.get? .x10 = some x :=
    (updateOther p u 92 2 .x31 .x10 (-4096) (by decide) (by decide) (by decide)).trans value
  have r31at1 : t1.regs.get? .x31 = some (-4096) :=
    updateHit p u 92 2 .x31 (-4096) (by decide)
  obtain ⟨seg2,at2⟩ := step94 e at1 (-4096) r31at1
  let t2 := update p t1 94 2 .x31 (-4096+1)
  have r9at2 : t2.regs.get? .x9 = some p.arg :=
    (updateOther p t1 94 2 .x31 .x9 (-4096+1) (by decide) (by decide) (by decide)).trans r9at1
  have r10at2 : t2.regs.get? .x10 = some x :=
    (updateOther p t1 94 2 .x31 .x10 (-4096+1) (by decide) (by decide) (by decide)).trans r10at1
  have r31at2 : t2.regs.get? .x31 = some (-4096+1) :=
    updateHit p t1 94 2 .x31 (-4096+1) (by decide)
  obtain ⟨seg3,at3⟩ := take96 e at2 x r10at2 (-4096+1) r31at2 (failedTime x bad)
  let t3 := branch p t2 96 4 152 true
  have r9at3 : t3.regs.get? .x9 = some p.arg :=
    (branchOther p t2 96 4 152 true .x9 (by decide) (by decide)).trans r9at2
  have r10at3 : t3.regs.get? .x10 = some x :=
    (branchOther p t2 96 4 152 true .x10 (by decide) (by decide)).trans r10at2
  exact ⟨t3,(seg1.append (seg2.append (seg3))),at3,r9at3,rfl⟩

end Quic.ShellTime.RISCV64.ClockProof
