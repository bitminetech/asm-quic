import Proofs.QuicShellClockRISCV64Output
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



theorem nowOutput (e : Loaded c l p s) (now : Word) (input : FirstLinux c p s now u) :
    ∃ t, Segment (engine c p) p.ret u [cpu .clock .linuxRV p 50 2 (.frame .read 112 8),cpu .clock .linuxRV p 52 2 (.frame .read 120 8),cpu .clock .linuxRV p 54 4 .none,cpu .clock .linuxRV p 58 4 .none,cpu .clock .linuxRV p 62 4 .none,cpu .clock .linuxRV p 66 4 .none,cpu .clock .linuxRV p 70 4 .none,cpu .clock .linuxRV p 74 2 .none,cpu .clock .linuxRV p 76 4 (.buffer .write 0 8)] t ∧
      At c p s t 13 80 ∧ t.regs.get? .x9 = some p.arg ∧ word t (c.physical p.arg) = now := by
  obtain ⟨h,arg,sample,secs,subsec,value⟩ := input
  let ns := BitVec.ofNat 64 sample.nanos.val
  obtain ⟨seg1,f1⟩ := step50 e h sample.seconds secs
  let a := update p u 50 2 .x5 sample.seconds
  obtain ⟨seg2,f2⟩ := step52 e f1 ns subsec
  let b := update p a 52 2 .x6 ns
  have addr : b.regs.get? .x9 = some p.arg :=
    (updateOther p a 52 2 .x6 .x9 ns (by decide) (by decide) (by decide)).trans
      ((updateOther p u 50 2 .x5 .x9 sample.seconds (by decide) (by decide) (by decide)).trans arg)
  have time : b.regs.get? .x5 = some sample.seconds :=
    (updateOther p a 52 2 .x6 .x5 ns (by decide) (by decide) (by decide)).trans
      (updateHit p u 50 2 .x5 sample.seconds (by decide))
  have nanos := updateHit p a 52 2 .x6 ns (by decide)
  obtain ⟨seg3,at3⟩ := step54 e f2
  let t3 := update p b 54 4 .x7 999424
  have r9at3 : t3.regs.get? .x9 = some p.arg :=
    (updateOther p b 54 4 .x7 .x9 999424 (by decide) (by decide) (by decide)).trans addr
  have r5at3 : t3.regs.get? .x5 = some sample.seconds :=
    (updateOther p b 54 4 .x7 .x5 999424 (by decide) (by decide) (by decide)).trans time
  have r6at3 : t3.regs.get? .x6 = some ns :=
    (updateOther p b 54 4 .x7 .x6 999424 (by decide) (by decide) (by decide)).trans nanos
  have r7at3 : t3.regs.get? .x7 = some 999424 :=
    updateHit p b 54 4 .x7 999424 (by decide)
  obtain ⟨seg4,at4⟩ := step58 e at3 999424 r7at3
  let t4 := update p t3 58 4 .x7 (999424+576)
  have r9at4 : t4.regs.get? .x9 = some p.arg :=
    (updateOther p t3 58 4 .x7 .x9 (999424+576) (by decide) (by decide) (by decide)).trans r9at3
  have r5at4 : t4.regs.get? .x5 = some sample.seconds :=
    (updateOther p t3 58 4 .x7 .x5 (999424+576) (by decide) (by decide) (by decide)).trans r5at3
  have r6at4 : t4.regs.get? .x6 = some ns :=
    (updateOther p t3 58 4 .x7 .x6 (999424+576) (by decide) (by decide) (by decide)).trans r6at3
  have r7at4 : t4.regs.get? .x7 = some (999424+576) :=
    updateHit p t3 58 4 .x7 (999424+576) (by decide)
  obtain ⟨seg5,at5⟩ := step62 e at4 sample.seconds r5at4 (999424+576) r7at4
  let t5 := update p t4 62 4 .x5 (sample.seconds * (999424+576))
  have r9at5 : t5.regs.get? .x9 = some p.arg :=
    (updateOther p t4 62 4 .x5 .x9 (sample.seconds * (999424+576)) (by decide) (by decide) (by decide)).trans r9at4
  have r5at5 : t5.regs.get? .x5 = some (sample.seconds * (999424+576)) :=
    updateHit p t4 62 4 .x5 (sample.seconds * (999424+576)) (by decide)
  have r6at5 : t5.regs.get? .x6 = some ns :=
    (updateOther p t4 62 4 .x5 .x6 (sample.seconds * (999424+576)) (by decide) (by decide) (by decide)).trans r6at4
  obtain ⟨seg6,at6⟩ := step66 e at5
  let t6 := update p t5 66 4 .x28 1000
  have r9at6 : t6.regs.get? .x9 = some p.arg :=
    (updateOther p t5 66 4 .x28 .x9 1000 (by decide) (by decide) (by decide)).trans r9at5
  have r5at6 : t6.regs.get? .x5 = some (sample.seconds * (999424+576)) :=
    (updateOther p t5 66 4 .x28 .x5 1000 (by decide) (by decide) (by decide)).trans r5at5
  have r6at6 : t6.regs.get? .x6 = some ns :=
    (updateOther p t5 66 4 .x28 .x6 1000 (by decide) (by decide) (by decide)).trans r6at5
  have r28at6 : t6.regs.get? .x28 = some 1000 :=
    updateHit p t5 66 4 .x28 1000 (by decide)
  obtain ⟨seg7,at7⟩ := step70 e at6 ns r6at6 1000 r28at6 (by decide)
  let t7 := update p t6 70 4 .x6 (ns / 1000)
  have r9at7 : t7.regs.get? .x9 = some p.arg :=
    (updateOther p t6 70 4 .x6 .x9 (ns / 1000) (by decide) (by decide) (by decide)).trans r9at6
  have r5at7 : t7.regs.get? .x5 = some (sample.seconds * (999424+576)) :=
    (updateOther p t6 70 4 .x6 .x5 (ns / 1000) (by decide) (by decide) (by decide)).trans r5at6
  have r6at7 : t7.regs.get? .x6 = some (ns / 1000) :=
    updateHit p t6 70 4 .x6 (ns / 1000) (by decide)
  obtain ⟨seg8,at8⟩ := step74 e at7 (sample.seconds * (999424+576)) r5at7 (ns / 1000) r6at7
  let t8 := update p t7 74 2 .x5 (sample.seconds * (999424+576) + ns / 1000)
  have r9at8 : t8.regs.get? .x9 = some p.arg :=
    (updateOther p t7 74 2 .x5 .x9 (sample.seconds * (999424+576) + ns / 1000) (by decide) (by decide) (by decide)).trans r9at7
  have r5at8 : t8.regs.get? .x5 = some (sample.seconds * (999424+576) + ns / 1000) :=
    updateHit p t7 74 2 .x5 (sample.seconds * (999424+576) + ns / 1000) (by decide)
  have r6at8 : t8.regs.get? .x6 = some (ns / 1000) :=
    (updateOther p t7 74 2 .x5 .x6 (sample.seconds * (999424+576) + ns / 1000) (by decide) (by decide) (by decide)).trans r6at7
  have ready : t8.regs.get? .x5 = some now := by
    rw [r5at8,value]
    exact congrArg some (Clock.microsCalc sample.seconds sample.nanos)
  obtain ⟨z,write,fz,ptr,mem⟩ := step76 e at8 r9at8 now ready
  refine ⟨z,seg1.append (seg2.append ((seg3.append (seg4.append (seg5.append (seg6.append (seg7.append (seg8)))))).append write)),fz,ptr,?_⟩
  have zero : plus p.arg 0 = p.arg := by simp [plus]
  rw [zero] at mem
  exact (wordCongr (s := patchWord t8 (c.physical p.arg) now) (t := z)
    (fun _ _ => by rw [mem])).trans (wordWrite _ _ _)

theorem unixOutput (e : Loaded c l p s) (now unix : Word) (input : SecondLinux c p s now unix u) :
    ∃ t, Segment (engine c p) p.ret u (Clock.randomSetupPlan p .linuxRV) t ∧
      Filling c p s now unix [] t := by
  obtain ⟨h,arg,kept,secs⟩ := input
  obtain ⟨load,fl⟩ := step100 e h unix secs
  let a := update p u 100 2 .x5 unix
  have addr := (updateOther p u 100 2 .x5 .x9 unix (by decide) (by decide) (by decide)).trans arg
  obtain ⟨z,write,fz,ptr,mem⟩ := step102 e fl addr unix (updateHit p u 100 2 .x5 unix (by decide))
  obtain ⟨zero,ft⟩ := step106 e fz
  let t := update p z 106 2 .x18 0
  have view (v : Word) : word t v = word (patchWord a (c.physical (p.arg+8)) unix) v :=
    wordCongr (fun _ _ => by change z.mem[_]? = _;rw [mem];rfl)
  refine ⟨t,load.append (write.append zero),⟨ft,
    (updateOther p z 106 2 .x18 .x9 0 (by decide) (by decide) (by decide)).trans ptr,
    updateHit p z 106 2 .x18 0 (by decide),?_,?_,?_⟩⟩
  · exact (view _).trans ((preserveNow e a unix).trans kept)
  · exact (view _).trans (wordWrite _ _ _)
  · intro i hi;cases hi

end Quic.ShellTime.RISCV64.ClockProof
