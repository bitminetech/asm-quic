import Proofs.QuicFrameAckARM64EcnPrep
import Proofs.QuicFrameAckEcnInput
import Proofs.QuicFrameAckARM64DecoderFrame
import Proofs.QuicFrameAckARM64Launch

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamAdvance.ARM64 (MemoryFrame)

set_option maxRecDepth 40000
set_option maxHeartbeats 1500000


open Quic.Slot.Registered (Obs)

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def ecnCallLog (a : Invocation os) (i : Nat) (wire : Wire) (rest : Children Arm64.State) :
    List (Observation (decoderChildren a rest).Log) :=
  (ecnPrepLog os a.b).map Observation.step ++
    [.step (callEvent a.b .ecn),.nested .triple (.inl (decoderTrace a .ecn i wire))]

theorem ecnCall (e : Loaded l a) (d : DecoderLease a)
    {x : Packet} {u0 : Arm64.State} {i prior index : Nat} {wire : Wire} {ys : Slots}
    (act0 : Active a x.q u0 508)
    (bank0 : Working os.profile a.b (bytes a.initial.mem) (bytes u0.mem) (loopSlots a 0 prior index) ys)
    (cursor : reg u0 20 = a.b.packet + BitVec.ofNat 64 i)
    (stop : reg u0 21 = packetEnd a.b)
    (count0 : reg u0 26 = BitVec.ofNat 64 index)
    (le : i ≤ a.b.stop) (input : bytesAt a.b (bytes a.initial.mem) i = wire) (rest : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b (decoderChildren a rest) (ecnCallLog a i wire rest) u0 t ∧
      Active a x.q t 536 ∧
      Working os.profile a.b (bytes a.initial.mem) (bytes t.mem) (loopSlots a 0 prior index) ys ∧
      TripleSite.ecn.Decoded os.profile a.b i wire (bytes t.mem) (some (reg t 0)) ∧
      (decoderTrace a .ecn i wire).length ≤ 320 ∧
      reg t 26 = BitVec.ofNat 64 index := by
  have g := e.geometry
  obtain ⟨v,prep,act,bank,pkt,bounds,output,count⟩ :=
    ecnPrep e (i := i) (prior := prior) (index := index) act0 bank0 cursor stop count0
  let s := invoke a.b .ecn v

  obtain ⟨callPath,start⟩ := launch .ecn e act bank
  change Launched a (bytes a.initial.mem)
    ((104,BitVec.ofNat 64 a.b.stop)::(96,BitVec.ofNat 64 i)::loopSlots a 0 prior index) ys .ecn s at start
  have firstWord : wordAt (bytes s.mem) (cell os.profile a.b 96) = BitVec.ofNat 64 i :=
    start.bank.bank.value 96 _ (by simp)
  have lastWord : wordAt (bytes s.mem) (cell os.profile a.b 96+8) = BitVec.ofNat 64 a.b.stop := by
    rw [cell,BitVec.add_assoc]
    exact start.bank.bank.value 104 _ (by simp)
  have ready : DecoderReady a s .ecn i := by
    refine ⟨start.frame,le,(by cases os <;> exact firstWord),(by cases os <;> exact lastWord),start.pc,start.live,start.sp,
      pkt,(by cases os <;> exact bounds),(by cases os <;> exact output),?_⟩
    · cases os <;> exact start.link
  obtain ⟨t,run,abi,fr,decoded,limit⟩ := runDecoder e d ready input rest
  obtain ⟨frame,diff⟩ := decoderFrame (t := t) e d ready fr
  have trim := start.bank.restrict (zs := loopSlots a 0 prior index)
    (fun _ hv => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))
  have working := trim.stackChange (u := bytes t.mem) g (d := 112) (n := 32)
    (by cases os <;> decide) (by decide)
    (by cases os <;> exact diff)
    (by intro j hj;simp [loopSlots,held,saved] at hj;omega)
  obtain ⟨live,pc,sp,ambient,keep⟩ := abi
  have next : t.pc = a.b.entry+536 := by
    change t.pc = (TripleSite.ecn.args os.profile a.b i).ret at pc
    cases os <;> exact pc
  have now : Active a x.q t 536 :=
    ⟨frame,next,sp.trans act.sp,(keep 27 (by decide) (by decide)).trans act.arena,
      (keep 28 (by decide) (by decide)).trans act.work,
      (keep 22 (by decide) (by decide)).trans act.space,
      (keep 19 (by decide) (by decide)).trans act.connection,
      (keep 23 (by decide) (by decide)).trans act.ranges,live,
      (congrArg Prod.fst ambient).trans act.vectors,(keep 18 (by decide) (by decide)).trans act.platform⟩
  exact ⟨t,(Route.block prep (ecnPrepScope e)).append
    ((Route.block callPath (callScope e .ecn)).append run),now,working,decoded,limit,
    (keep 26 (by decide) (by decide)).trans count⟩

end Quic.FrameAck.ARM64
