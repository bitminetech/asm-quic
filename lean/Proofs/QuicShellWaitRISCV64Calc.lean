import Proofs.QuicShellWaitRISCV64Sample
import Proofs.QuicShellClockMicros

noncomputable section
namespace Quic.ShellTime.RISCV64.WaitProof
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



theorem step48 (e : Loaded c l p s) (f : At c p s t 13 48) (v : Word)
    (seen : Holds t (plus c.stack 160) v) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 48 2 (.frame .read 160 8)] (update p t 48 2 .x5 v) ∧
    At c p s (update p t 48 2 .x5 v) 13 50 := by
  let u := stage p t 48 2
  have fu := f.toSaved.nextPC 48 2
  have sp : u.regs.get? .x2 = some (p.frame .wait .linuxRV) :=
    (read_put_other _ .nextPC .x2 _ (by decide)).trans f.sp
  have grant := e.restore u fu.stable 160 (by decide) (by decide) v seen
  refine regStep e f (by decide) (by decide) (decoded48 e f) _ _ (by decide) (by decide) (by decide) ?_ ?_
  · change (execute_LOAD 160 (r 2) (r 5) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write5 u v)
    exact grantRead e fu.stable _ (read2 _ _ sp) grant
      (alignedOffset _ 160 (stackAlign e.geometry) (by decide))
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt p.entry 48 (by decide)]
    unfold observeAt
    simp only [f.sp];rfl

theorem step50 (e : Loaded c l p s) (f : At c p s t 13 50) (v : Word)
    (seen : Holds t (plus c.stack 168) v) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 50 2 (.frame .read 168 8)] (update p t 50 2 .x6 v) ∧
    At c p s (update p t 50 2 .x6 v) 13 52 := by
  let u := stage p t 50 2
  have fu := f.toSaved.nextPC 50 2
  have sp : u.regs.get? .x2 = some (p.frame .wait .linuxRV) :=
    (read_put_other _ .nextPC .x2 _ (by decide)).trans f.sp
  have grant := e.restore u fu.stable 168 (by decide) (by decide) v seen
  refine regStep e f (by decide) (by decide) (decoded50 e f) _ _ (by decide) (by decide) (by decide) ?_ ?_
  · change (execute_LOAD 168 (r 2) (r 6) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write6 u v)
    exact grantRead e fu.stable _ (read2 _ _ sp) grant
      (alignedOffset _ 168 (stackAlign e.geometry) (by decide))
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt p.entry 50 (by decide)]
    unfold observeAt
    simp only [f.sp];rfl

open Quic.ShellWait (Resources)

theorem readTime (e : Loaded c l p s) {w : Resources} (sample : Timespec)
    (fits : sample.micros < 2^64) (input : FirstLinux c p s w (.linux sample fits) u) :
    ∃ t, Segment (engine c p) p.ret u (Wait.readPlan p .linuxRV) t ∧
      At c p s t 13 74 ∧ t.regs.get? .x9 = some p.arg ∧ t.regs.get? .x18 = some w.deadline ∧
      t.regs.get? .x7 = some 1000000 ∧ t.regs.get? .x28 = some 1000 ∧
      t.regs.get? .x5 = some (BitVec.ofNat 64 sample.micros) := by
  obtain ⟨h,arg,deadline,bytes⟩ := input
  change TimespecBytes c u (.time sample) at bytes
  obtain ⟨secs,subsec⟩ := bytes
  let ns := BitVec.ofNat 64 sample.nanos.val
  obtain ⟨seg1,f1⟩ := step48 e h sample.seconds secs
  let a := update p u 48 2 .x5 sample.seconds
  obtain ⟨seg2,f2⟩ := step50 e f1 ns subsec
  let b := update p a 50 2 .x6 ns
  have addr : b.regs.get? .x9 = some p.arg :=
    (updateOther p a 50 2 .x6 .x9 ns (by decide) (by decide) (by decide)).trans
      ((updateOther p u 48 2 .x5 .x9 sample.seconds (by decide) (by decide) (by decide)).trans arg)
  have dline : b.regs.get? .x18 = some w.deadline :=
    (updateOther p a 50 2 .x6 .x18 ns (by decide) (by decide) (by decide)).trans
      ((updateOther p u 48 2 .x5 .x18 sample.seconds (by decide) (by decide) (by decide)).trans deadline)
  have time : b.regs.get? .x5 = some sample.seconds :=
    (updateOther p a 50 2 .x6 .x5 ns (by decide) (by decide) (by decide)).trans
      (updateHit p u 48 2 .x5 sample.seconds (by decide))
  have nanos := updateHit p a 50 2 .x6 ns (by decide)
  obtain ⟨seg3,at3⟩ := step52 e f2
  let t3 := update p b 52 4 .x7 999424
  have r9at3 : t3.regs.get? .x9 = some p.arg :=
    (updateOther p b 52 4 .x7 .x9 999424 (by decide) (by decide) (by decide)).trans addr
  have r18at3 : t3.regs.get? .x18 = some w.deadline :=
    (updateOther p b 52 4 .x7 .x18 999424 (by decide) (by decide) (by decide)).trans dline
  have r5at3 : t3.regs.get? .x5 = some sample.seconds :=
    (updateOther p b 52 4 .x7 .x5 999424 (by decide) (by decide) (by decide)).trans time
  have r6at3 : t3.regs.get? .x6 = some ns :=
    (updateOther p b 52 4 .x7 .x6 999424 (by decide) (by decide) (by decide)).trans nanos
  have r7at3 : t3.regs.get? .x7 = some 999424 :=
    updateHit p b 52 4 .x7 999424 (by decide)
  obtain ⟨seg4,at4⟩ := step56 e at3 999424 r7at3
  let t4 := update p t3 56 4 .x7 (999424+576)
  have r9at4 : t4.regs.get? .x9 = some p.arg :=
    (updateOther p t3 56 4 .x7 .x9 (999424+576) (by decide) (by decide) (by decide)).trans r9at3
  have r18at4 : t4.regs.get? .x18 = some w.deadline :=
    (updateOther p t3 56 4 .x7 .x18 (999424+576) (by decide) (by decide) (by decide)).trans r18at3
  have r5at4 : t4.regs.get? .x5 = some sample.seconds :=
    (updateOther p t3 56 4 .x7 .x5 (999424+576) (by decide) (by decide) (by decide)).trans r5at3
  have r6at4 : t4.regs.get? .x6 = some ns :=
    (updateOther p t3 56 4 .x7 .x6 (999424+576) (by decide) (by decide) (by decide)).trans r6at3
  have r7at4 : t4.regs.get? .x7 = some (999424+576) :=
    updateHit p t3 56 4 .x7 (999424+576) (by decide)
  obtain ⟨seg5,at5⟩ := step60 e at4 sample.seconds r5at4 (999424+576) r7at4
  let t5 := update p t4 60 4 .x5 (sample.seconds * (999424+576))
  have r9at5 : t5.regs.get? .x9 = some p.arg :=
    (updateOther p t4 60 4 .x5 .x9 (sample.seconds * (999424+576)) (by decide) (by decide) (by decide)).trans r9at4
  have r18at5 : t5.regs.get? .x18 = some w.deadline :=
    (updateOther p t4 60 4 .x5 .x18 (sample.seconds * (999424+576)) (by decide) (by decide) (by decide)).trans r18at4
  have r5at5 : t5.regs.get? .x5 = some (sample.seconds * (999424+576)) :=
    updateHit p t4 60 4 .x5 (sample.seconds * (999424+576)) (by decide)
  have r6at5 : t5.regs.get? .x6 = some ns :=
    (updateOther p t4 60 4 .x5 .x6 (sample.seconds * (999424+576)) (by decide) (by decide) (by decide)).trans r6at4
  obtain ⟨seg6,at6⟩ := step64 e at5
  let t6 := update p t5 64 4 .x28 1000
  have r9at6 : t6.regs.get? .x9 = some p.arg :=
    (updateOther p t5 64 4 .x28 .x9 1000 (by decide) (by decide) (by decide)).trans r9at5
  have r18at6 : t6.regs.get? .x18 = some w.deadline :=
    (updateOther p t5 64 4 .x28 .x18 1000 (by decide) (by decide) (by decide)).trans r18at5
  have r5at6 : t6.regs.get? .x5 = some (sample.seconds * (999424+576)) :=
    (updateOther p t5 64 4 .x28 .x5 1000 (by decide) (by decide) (by decide)).trans r5at5
  have r6at6 : t6.regs.get? .x6 = some ns :=
    (updateOther p t5 64 4 .x28 .x6 1000 (by decide) (by decide) (by decide)).trans r6at5
  have r28at6 : t6.regs.get? .x28 = some 1000 :=
    updateHit p t5 64 4 .x28 1000 (by decide)
  obtain ⟨seg7,at7⟩ := step68 e at6 ns r6at6 1000 r28at6 (by decide)
  let t7 := update p t6 68 4 .x6 (ns / 1000)
  have r9at7 : t7.regs.get? .x9 = some p.arg :=
    (updateOther p t6 68 4 .x6 .x9 (ns / 1000) (by decide) (by decide) (by decide)).trans r9at6
  have r18at7 : t7.regs.get? .x18 = some w.deadline :=
    (updateOther p t6 68 4 .x6 .x18 (ns / 1000) (by decide) (by decide) (by decide)).trans r18at6
  have r5at7 : t7.regs.get? .x5 = some (sample.seconds * (999424+576)) :=
    (updateOther p t6 68 4 .x6 .x5 (ns / 1000) (by decide) (by decide) (by decide)).trans r5at6
  have r6at7 : t7.regs.get? .x6 = some (ns / 1000) :=
    updateHit p t6 68 4 .x6 (ns / 1000) (by decide)
  obtain ⟨seg8,at8⟩ := step72 e at7 (sample.seconds * (999424+576)) r5at7 (ns / 1000) r6at7
  let t8 := update p t7 72 2 .x5 (sample.seconds * (999424+576) + ns / 1000)
  have r9at8 : t8.regs.get? .x9 = some p.arg :=
    (updateOther p t7 72 2 .x5 .x9 (sample.seconds * (999424+576) + ns / 1000) (by decide) (by decide) (by decide)).trans r9at7
  have r18at8 : t8.regs.get? .x18 = some w.deadline :=
    (updateOther p t7 72 2 .x5 .x18 (sample.seconds * (999424+576) + ns / 1000) (by decide) (by decide) (by decide)).trans r18at7
  have r5at8 : t8.regs.get? .x5 = some (sample.seconds * (999424+576) + ns / 1000) :=
    updateHit p t7 72 2 .x5 (sample.seconds * (999424+576) + ns / 1000) (by decide)
  have r6at8 : t8.regs.get? .x6 = some (ns / 1000) :=
    (updateOther p t7 72 2 .x5 .x6 (sample.seconds * (999424+576) + ns / 1000) (by decide) (by decide) (by decide)).trans r6at7
  refine ⟨t8,seg1.append (seg2.append (seg3.append (seg4.append
    (seg5.append (seg6.append (seg7.append seg8)))))),at8,r9at8,r18at8,?_,?_,?_⟩
  · simp (disch := decide) only [t8,t7,t6,t5,update,stage,read_put_other,r7at4] <;> rfl
  · simp (disch := decide) only [t8,t7,update,stage,read_put_other,r28at6]
  rw [r5at8]
  exact congrArg some (Clock.microsCalc sample.seconds sample.nanos)

end Quic.ShellTime.RISCV64.WaitProof
