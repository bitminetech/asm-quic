import Proofs.QuicFrameAckX86EcnPrep
import Proofs.QuicFrameAckEcnInput
import Proofs.QuicFrameAckX86DecoderFrame
import Proofs.QuicFrameAckX86Launch

namespace Quic.FrameAck.X86_64

open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamAdvance.X86_64 (MemoryFrame)

set_option maxRecDepth 40000
set_option maxHeartbeats 1500000


open Quic.Slot.Registered (Obs)

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def ecnCallLog (a : Invocation os) (i : Nat) (wire : Wire) (rest : Children Cpu) :
    List (Observation (decoderChildren a rest).Log) :=
  (ecnPrepLog os a.b).map Observation.step ++
    [.step (callEvent os.profile a.b .ecn),.nested .triple (.inl (decoderTrace a .ecn i wire))]

theorem ecnCall (e : Loaded l a) (d : DecoderLease a)
    {x : Packet} {u0 : Cpu} {i prior index : Nat} {wire : Wire} {ys : Slots}
    (act0 : Active a x.q u0 617)
    (bank0 : Working os.profile a.b (bytes a.initial.mem) (bytes u0.mem) (loopSlots a 0 prior index) ys)
    (cursor : u0.regs.rbp = a.b.packet + BitVec.ofNat 64 i)
    (stop : u0.regs.r12 = packetEnd a.b)
    (le : i ≤ a.b.stop) (input : bytesAt a.b (bytes a.initial.mem) i = wire) (rest : Children Cpu) :
    ∃ t, Route engine os.profile a.b (decoderChildren a rest) (ecnCallLog a i wire rest) u0 t ∧
      Active a x.q t 653 ∧
      Working os.profile a.b (bytes a.initial.mem) (bytes t.mem) (loopSlots a 0 prior index) ys ∧
      TripleSite.ecn.Decoded os.profile a.b i wire (bytes t.mem) (some t.regs.rax) ∧
      (decoderTrace a .ecn i wire).length ≤ 320 := by
  have g := e.geometry
  obtain ⟨v,prep,act,bank,pkt,bounds,output⟩ :=
    ecnPrep e (i := i) (prior := prior) (index := index) act0 bank0 cursor stop
  let s := invoke a.b .ecn v
  have canon : canonical (a.b.child .triple) = true := (d.exec _
    (by simp [tripleCode,Region.Contains];cases os <;> decide)).2
  obtain ⟨callPath,start⟩ := launch .ecn e act bank canon
  change Launched a (bytes a.initial.mem)
    ((40,BitVec.ofNat 64 a.b.stop)::(32,BitVec.ofNat 64 i)::loopSlots a 0 prior index) ys .ecn s at start
  have firstWord : wordAt (bytes s.mem) (cell os.profile a.b 32) = BitVec.ofNat 64 i :=
    start.bank.bank.value 32 _ (by simp)
  have lastWord : wordAt (bytes s.mem) (cell os.profile a.b 32+8) = BitVec.ofNat 64 a.b.stop := by
    rw [cell,BitVec.add_assoc]
    exact start.bank.bank.value 40 _ (by simp)
  have ready : DecoderReady a s .ecn i := by
    refine ⟨start.frame,le,(by cases os <;> exact firstWord),(by cases os <;> exact lastWord),start.pc,start.live,start.sp,
      pkt,(by cases os <;> exact bounds),(by cases os <;> exact output),?_,start.direction⟩
    · rw [← start.sp,start.link]
      cases os <;> rfl
  obtain ⟨t,run,abi,fr,decoded,limit⟩ := runDecoder e d ready input rest
  obtain ⟨frame,diff⟩ := decoderFrame (t := t) e d ready fr
  have trim := start.bank.restrict (zs := loopSlots a 0 prior index)
    (fun _ hv => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))
  have working := trim.stackChange (u := bytes t.mem) g (d := 48) (n := 32)
    (by cases os <;> decide) (by decide)
    (by cases os <;> exact diff)
    (by intro j hj;simp [loopSlots,held,saved] at hj;omega)
  obtain ⟨live,pc,sp,ambient,keep⟩ := abi
  have top : t.regs.rsp = a.b.fp os.profile := by
    change t.regs.rsp = v.regs.rsp-8+8 at sp
    rw [sp,BitVec.sub_add_cancel,act.sp]
  have k13 : t.regs.r13 = v.regs.r13 := keep .r13 (by simp [Quic.HeapAlloc.X86_64.preserved])
  have k14 : t.regs.r14 = v.regs.r14 := keep .r14 (by simp [Quic.HeapAlloc.X86_64.preserved])
  have k15 : t.regs.r15 = v.regs.r15 := keep .r15 (by simp [Quic.HeapAlloc.X86_64.preserved])
  have kb : t.regs.rbx = v.regs.rbx := keep .rbx (by simp [Quic.HeapAlloc.X86_64.preserved])
  have next : t.rip = a.b.entry+653 := by
    change t.rip = (TripleSite.ecn.args os.profile a.b i).ret at pc
    cases os <;> exact pc
  have now : Active a x.q t 653 :=
    ⟨frame,next,top,k15.trans act.arena,k14.trans act.work,k13.trans act.space,kb.trans act.connection,
      live,(congrArg Prod.fst ambient).trans act.direction,ambient.trans act.ambient⟩
  exact ⟨t,(Route.block prep (ecnPrepScope e)).append
    ((Route.block callPath (callScope e .ecn)).append run),now,working,decoded,limit⟩

end Quic.FrameAck.X86_64
