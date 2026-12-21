import Proofs.QuicFrameAckSpaceChoice
import Proofs.QuicFrameAckRISCV64HeaderCases
import Proofs.QuicFrameAckRISCV64BeforeSpace

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView)
open Quic.Baseline (Region Equal)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.TPRead.Registered (readsImage)
open Quic.Lookup (atByte)

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000


open Quic.Slot.Registered (Obs)

variable {l : Load .linuxRV} {a : Invocation}

def selectedLog (a : Invocation) (x : Packet) (rest : Children RAMMachine) :
    List (Observation (decoderChildren a (spaceChildren a rest)).Log) :=
  checkedLog a x (spaceChildren a rest) ++
    ((beforeSpaceLog a.b).map Observation.step ++
      [.step (callEvent a.b .choose),
       .nested .space (.inr (.inl (pnTrace a.b (selectSpace x.q))))])

theorem throughSpace (e : Loaded l a) (d : DecoderLease a) (z : SpaceImage a) {x : Packet}
    (valid : x.Valid a.b (bytes a a.initial)) (rest : Children RAMMachine)
    {largest delay count : Nat} {suffix : Wire}
    (full : triple x.wire = some (largest,delay,count,suffix)) :
    let next := x.first + (x.wire.length - suffix.length)
    ∃ t, Route engine .linuxRV a.b (decoderChildren a (spaceChildren a rest)) (selectedLog a x rest) a.initial t ∧
      Active l a x.q t 104 ∧
      HasWord t 18 (a.b.packet + BitVec.ofNat 64 next) ∧
      HasWord t 19 (a.b.packet + BitVec.ofNat 64 a.b.stop) ∧
      Working .linuxRV a.b (bytes a a.initial) (bytes a t)
        ((184,(selectSpace x.q).offset)::held a)
        [(88,BitVec.ofNat 64 next),(80,BitVec.ofNat 64 count),(72,BitVec.ofNat 64 delay),
         (64,BitVec.ofNat 64 largest),(104,0),(96,x.q.kind)] ∧
      wordAt (bytes a t) (a.b.connection + (selectSpace x.q).offset + 8) = x.nextPN ∧
      next ≤ a.b.stop ∧ bytesAt a.b (bytes a t) next = suffix ∧
      (decoderTrace a .header x.first x.wire).length ≤ 320 := by
  intro next
  obtain ⟨s,path,act,stop,bank,bound,_,limit⟩ :=
    completeHeader e d valid (spaceChildren a rest) full
  obtain ⟨u,start,ready,args,inp,out,cur,last⟩ := beforeSpace e act valid.select bank
  obtain ⟨callPath,enter⟩ := enterSpace (k := selectSpace x.q) e z ready args inp out
  obtain ⟨t,child,done⟩ := enter.run e z rest
  obtain ⟨after,result,cursor,keep⟩ :=
    spaceBack ready e (by simp [held,saved]) enter done
  refine ⟨t,path.append ((Route.block start (beforeSpaceScope e)).append
    ((Route.block callPath (callScope e .choose)).append child)),after,
    cursor _ cur,keep _ (last _ stop),result,valid.nextWord e.geometry result,bound,?_,limit⟩
  have eq := bytesAt_equal (m := bytes a t) (t := bytes a a.initial) e.geometry
    (fun v hv => result.fixed v (e.geometry.protectedRead (by simp) hv)) next
  rw [eq]
  unfold next
  rw [← bytesAt_suffix e.geometry,valid.bytes]
  exact (triple_fields full).suffix.symm

end Quic.FrameAck.RISCV64
