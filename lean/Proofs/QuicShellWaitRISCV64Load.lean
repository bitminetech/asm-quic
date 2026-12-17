import Proofs.QuicShellWaitTimeout
import Proofs.QuicShellWaitRISCV64Guard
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




open Quic.ShellWait (Resources)



theorem step134 (e : Loaded c l p s) (f : At c p s t 13 134)
    (i : Nat) (hi : i < 4)
    (src : t.regs.get? .x5 = some (BitVec.ofNat 64 i * 40 + p.arg)) (d : Word)
    (initial : word s (c.physical (plus p.arg (16+40 * i))) = d) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 134 4 (.buffer .read (16+40 * i) 8)]
      (update p t 134 4 .x5 d) ∧ At c p s (update p t 134 4 .x5 d) 13 138 := by
  have addr : BitVec.ofNat 64 i * 40 + p.arg + 16#64 = plus p.arg (16+40 * i) := by
    simp only [plus,BitVec.ofNat_add,BitVec.ofNat_mul]
    rw [BitVec.mul_comm]
    rw [BitVec.add_comm _ p.arg,BitVec.add_assoc,BitVec.add_comm _ 16#64];rfl
  refine regStep e f (by decide) (by decide) (decoded134 e f) _ _ (by decide)
    (by decide) (by decide) ?_ ?_
  · let u := stage p t 134 4
    have fu := f.toSaved.nextPC 134 4
    have src' := read5 u _ ((read_put_other _ .nextPC .x5 _ (by decide)).trans src)
    have aligned : AlignedWord (16+40 * i) := by unfold AlignedWord;omega
    have grant := e.contextRead u fu.stable _ aligned
    have cell := e.cells _ aligned
    rw [readInput e fu cell.1 cell.2,initial] at grant
    change (execute_LOAD 16 (r 5) (r 5) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write5 u d)
    change (vmem_read (r 5) (16#64) 8 (.Load .Data) false false false).run u = _
    apply grantRead e fu.stable _ src'
    · rw [addr];exact grant
    · rw [addr];exact alignedOffset _ _ e.geometry.aligned aligned.2
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 134 (by decide)]
    change (do let a ← t.regs.get? .x5
               pure (⟨plus p.entry 134,4,[(.read,a+16,8)]⟩ : Event)) = _
    rw [src];simp [Operand.data];exact addr

theorem load (e : Loaded c l p s) {w : Resources} (input : Wait.Inputs (model c) p s w)
    {us i : Nat} (h : Loop c p s w us i 124 u) (lt : i < w.sockets.length) :
    ∃ t, Segment (engine c p) p.ret u ((Wait.slotPlan p i .linuxRV).take 4) t ∧
      Loop c p s w us i 138 t ∧ t.regs.get? .x5 = some w.sockets[i] := by
  let idx := BitVec.ofNat 64 i
  let n := BitVec.ofNat 64 w.sockets.length
  obtain ⟨seg1,at1⟩ := step124 e h.toAt
  let t1 := update p u 124 4 .x6 40
  have r9at1 : t1.regs.get? .x9 = some p.arg :=
    (updateOther p u 124 4 .x6 .x9 40 (by decide) (by decide) (by decide)).trans h.arg
  have r19at1 : t1.regs.get? .x19 = some n :=
    (updateOther p u 124 4 .x6 .x19 40 (by decide) (by decide) (by decide)).trans h.count
  have r20at1 : t1.regs.get? .x20 = some idx :=
    (updateOther p u 124 4 .x6 .x20 40 (by decide) (by decide) (by decide)).trans h.idx
  have r6at1 : t1.regs.get? .x6 = some 40 :=
    updateHit p u 124 4 .x6 40 (by decide)
  obtain ⟨seg2,at2⟩ := step128 e at1 idx r20at1 40 r6at1
  let t2 := update p t1 128 4 .x5 (idx*40)
  have r9at2 : t2.regs.get? .x9 = some p.arg :=
    (updateOther p t1 128 4 .x5 .x9 (idx*40) (by decide) (by decide) (by decide)).trans r9at1
  have r19at2 : t2.regs.get? .x19 = some n :=
    (updateOther p t1 128 4 .x5 .x19 (idx*40) (by decide) (by decide) (by decide)).trans r19at1
  have r20at2 : t2.regs.get? .x20 = some idx :=
    (updateOther p t1 128 4 .x5 .x20 (idx*40) (by decide) (by decide) (by decide)).trans r20at1
  have r5at2 : t2.regs.get? .x5 = some (idx*40) :=
    updateHit p t1 128 4 .x5 (idx*40) (by decide)
  obtain ⟨seg3,at3⟩ := step132 e at2 (idx*40) r5at2 p.arg r9at2
  let t3 := update p t2 132 2 .x5 (idx*40+p.arg)
  have r9at3 : t3.regs.get? .x9 = some p.arg :=
    (updateOther p t2 132 2 .x5 .x9 (idx*40+p.arg) (by decide) (by decide) (by decide)).trans r9at2
  have r19at3 : t3.regs.get? .x19 = some n :=
    (updateOther p t2 132 2 .x5 .x19 (idx*40+p.arg) (by decide) (by decide) (by decide)).trans r19at2
  have r20at3 : t3.regs.get? .x20 = some idx :=
    (updateOther p t2 132 2 .x5 .x20 (idx*40+p.arg) (by decide) (by decide) (by decide)).trans r20at2
  have r5at3 : t3.regs.get? .x5 = some (idx*40+p.arg) :=
    updateHit p t2 132 2 .x5 (idx*40+p.arg) (by decide)
  have len := input.permitted.1
  obtain ⟨seg4,at4⟩ := step134 e at3 i (by omega) r5at3 _ (Option.some.inj (input.slot i lt))
  let t4 := update p t3 134 4 .x5 w.sockets[i]
  refine ⟨t4,seg1.append (seg2.append (seg3.append seg4)),⟨at4,?_,⟨h.timed.1,h.timed.2⟩,?_,?_,?_⟩,?_⟩
  · exact (updateOther p t3 134 4 .x5 .x9 w.sockets[i] (by decide) (by decide) (by decide)).trans r9at3
  · exact (updateOther p t3 134 4 .x5 .x19 w.sockets[i] (by decide) (by decide) (by decide)).trans r19at3
  · exact (updateOther p t3 134 4 .x5 .x20 w.sockets[i] (by decide) (by decide) (by decide)).trans r20at3
  · intro j hj hj';exact h.rows j hj hj'
  · exact updateHit _ _ _ _ _ _ (by decide)

end Quic.ShellTime.RISCV64.WaitProof
