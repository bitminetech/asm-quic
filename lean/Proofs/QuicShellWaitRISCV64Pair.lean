import Proofs.QuicShellWaitTimeout
import Proofs.QuicShellWaitRISCV64Timeout
import Proofs.QuicShellWaitFlow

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




open Quic.ShellWait (delay)



def Timeout (c : Layout) (us : Nat) (t : RAMMachine) :=
  Holds t (plus c.stack 144) (BitVec.ofNat 64 (us / 1000000)) ∧
  Holds t (plus c.stack 152) (BitVec.ofNat 64 (us % 1000000 * 1000))

theorem convert (e : Loaded c l p s) (h : At c p s u 13 98) (us : Nat) (ok : us ≤ 60000000)
    (arg : u.regs.get? .x9 = some p.arg) (divisor : u.regs.get? .x7 = some 1000000)
    (scale : u.regs.get? .x28 = some 1000) (v : u.regs.get? .x29 = some (BitVec.ofNat 64 us)) :
    ∃ t, Segment (engine c p) p.ret u (Wait.convertPlan p .linuxRV) t ∧
      At c p s t 13 114 ∧ t.regs.get? .x9 = some p.arg ∧ Timeout c us t := by
  let val := BitVec.ofNat 64 us
  obtain ⟨seg1,at1⟩ := step98 e h val v 1000000 divisor (by decide)
  let t1 := update p u 98 4 .x30 (val/1000000)
  have r9at1 : t1.regs.get? .x9 = some p.arg :=
    (updateOther p u 98 4 .x30 .x9 (val/1000000) (by decide) (by decide) (by decide)).trans arg
  have r7at1 : t1.regs.get? .x7 = some 1000000 :=
    (updateOther p u 98 4 .x30 .x7 (val/1000000) (by decide) (by decide) (by decide)).trans divisor
  have r28at1 : t1.regs.get? .x28 = some 1000 :=
    (updateOther p u 98 4 .x30 .x28 (val/1000000) (by decide) (by decide) (by decide)).trans scale
  have r29at1 : t1.regs.get? .x29 = some val :=
    (updateOther p u 98 4 .x30 .x29 (val/1000000) (by decide) (by decide) (by decide)).trans v
  have r30at1 : t1.regs.get? .x30 = some (val/1000000) :=
    updateHit p u 98 4 .x30 (val/1000000) (by decide)
  obtain ⟨seg2,at2⟩ := step102 e at1 val r29at1 1000000 r7at1 (by decide)
  let t2 := update p t1 102 4 .x31 (val%1000000)
  have r9at2 : t2.regs.get? .x9 = some p.arg :=
    (updateOther p t1 102 4 .x31 .x9 (val%1000000) (by decide) (by decide) (by decide)).trans r9at1
  have r7at2 : t2.regs.get? .x7 = some 1000000 :=
    (updateOther p t1 102 4 .x31 .x7 (val%1000000) (by decide) (by decide) (by decide)).trans r7at1
  have r28at2 : t2.regs.get? .x28 = some 1000 :=
    (updateOther p t1 102 4 .x31 .x28 (val%1000000) (by decide) (by decide) (by decide)).trans r28at1
  have r29at2 : t2.regs.get? .x29 = some val :=
    (updateOther p t1 102 4 .x31 .x29 (val%1000000) (by decide) (by decide) (by decide)).trans r29at1
  have r30at2 : t2.regs.get? .x30 = some (val/1000000) :=
    (updateOther p t1 102 4 .x31 .x30 (val%1000000) (by decide) (by decide) (by decide)).trans r30at1
  have r31at2 : t2.regs.get? .x31 = some (val%1000000) :=
    updateHit p t1 102 4 .x31 (val%1000000) (by decide)
  obtain ⟨seg3,at3⟩ := step106 e at2 (val%1000000) r31at2 1000 r28at2
  let t3 := update p t2 106 4 .x31 (val%1000000*1000)
  have r9at3 : t3.regs.get? .x9 = some p.arg :=
    (updateOther p t2 106 4 .x31 .x9 (val%1000000*1000) (by decide) (by decide) (by decide)).trans r9at2
  have r7at3 : t3.regs.get? .x7 = some 1000000 :=
    (updateOther p t2 106 4 .x31 .x7 (val%1000000*1000) (by decide) (by decide) (by decide)).trans r7at2
  have r28at3 : t3.regs.get? .x28 = some 1000 :=
    (updateOther p t2 106 4 .x31 .x28 (val%1000000*1000) (by decide) (by decide) (by decide)).trans r28at2
  have r29at3 : t3.regs.get? .x29 = some val :=
    (updateOther p t2 106 4 .x31 .x29 (val%1000000*1000) (by decide) (by decide) (by decide)).trans r29at2
  have r30at3 : t3.regs.get? .x30 = some (val/1000000) :=
    (updateOther p t2 106 4 .x31 .x30 (val%1000000*1000) (by decide) (by decide) (by decide)).trans r30at2
  have r31at3 : t3.regs.get? .x31 = some (val%1000000*1000) :=
    updateHit p t2 106 4 .x31 (val%1000000*1000) (by decide)
  obtain ⟨sec,nsec,_⟩ := ShellWait.parts us ok
  let a := BitVec.ofNat 64 (us / 1000000)
  let b := BitVec.ofNat 64 (us % 1000000 * 1000)
  obtain ⟨seg4,at4⟩ := step110 e at3 a (r30at3.trans (congrArg some sec))
  let t4 := saveTime c p t3 110 144 a
  have nanos : t4.regs.get? .x31 = some b :=
    (saveOther c p t3 110 144 a .x31 (by decide) (by decide)).trans (r31at3.trans (congrArg some nsec))
  obtain ⟨seg5,at5⟩ := step112 e at4 b nanos
  let t5 := saveTime c p t4 112 152 b
  refine ⟨t5,seg1.append (seg2.append (seg3.append (seg4.append seg5))),at5,?_,?_,?_⟩
  · exact (saveOther c p t4 112 152 b .x9 (by decide) (by decide)).trans
      ((saveOther c p t3 110 144 a .x9 (by decide) (by decide)).trans r9at3)
  · intro i hi
    change (patchWord (stage p t4 112 2) (plus c.stack 152) b).mem[_]? = _
    rw [patchWord_outside _ _ _ _ ?_]
    · exact patchWord_byte (stage p t3 110 2) (plus c.stack 144) a i hi
    intro j hj eq
    have same := congrArg (fun x : Word => (x-c.stack).toNat) (BitVec.eq_of_toNat_eq eq)
    simp only [plus,BitVec.add_assoc] at same
    simp only [BitVec.add_comm c.stack,BitVec.add_sub_cancel,
      BitVec.toNat_add,BitVec.toNat_ofNat] at same
    omega
  · exact patchWord_byte (stage p t4 112 2) (plus c.stack 152) b

end Quic.ShellTime.RISCV64.WaitProof
