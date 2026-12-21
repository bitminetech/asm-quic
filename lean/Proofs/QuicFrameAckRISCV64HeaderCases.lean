import Proofs.QuicFrameAckRISCV64HeaderCheck
import Proofs.QuicFrameAckRISCV64Truncated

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

def checkedLog (a : Invocation) (x : Packet) (rest : Children RAMMachine) :=
  headerLog a x rest ++ (headerCheck a.b).map Observation.step

def shortLog (a : Invocation) (x : Packet) (rest : Children RAMMachine) :=
  checkedLog a x rest ++ (truncLog a.b ++ (resultLog a.b ++ restoreLog a.b)).map Observation.step

theorem shortHeader (e : Loaded l a) (d : DecoderLease a) {x : Packet}
    (valid : x.Valid a.b (bytes a a.initial)) (rest : Children RAMMachine) (short : triple x.wire = none) :
    ∃ t, Route engine .linuxRV a.b (decoderChildren a rest) (shortLog a x rest) a.initial t ∧
      restores a t ∧ HasWord t 10 0 ∧
      wordAt (bytes a t) a.b.result = 0 ∧ wordAt (bytes a t) (a.b.result+8) = 7 ∧
      (∀ v : Address, a.b.state.Contains v → bytes a t v.toNat = bytes a a.initial v.toNat) ∧
      (∀ v : Address, untouched .linuxRV a.b v → bytes a t v.toNat = bytes a a.initial v.toNat) ∧
      (decoderTrace a .header x.first x.wire).length ≤ 320 := by
  obtain ⟨s,run,act,stop,work,decoded,limit⟩ := throughHeader e d valid rest
  rw [TripleSite.Decoded,short] at decoded
  obtain ⟨u,check,after,same,_⟩ := checkHeader e act (status := 2) decoded stop
  have held' := work.saved
  rw [← same] at held'
  obtain ⟨t,tail,abi,status,out⟩ := truncated e (after.result held') (decoderChildren a rest)
  rw [same] at out
  obtain ⟨next,err⟩ := finishResult e.geometry out
  refine ⟨t,(run.append (.block check (checkScope e))).append tail,abi,status,next,err,?_,?_,limit⟩
  · exact fun v hv => (finishState e.geometry out v hv).trans (work.arena v hv)
  · exact fun v hv => (finishOutside e.geometry out v (hv _ (by simp))).trans (work.fixed v hv)

theorem completeHeader (e : Loaded l a) (d : DecoderLease a) {x : Packet}
    (valid : x.Valid a.b (bytes a a.initial)) (rest : Children RAMMachine)
    {largest delay count : Nat} {suffix : Wire}
    (full : triple x.wire = some (largest,delay,count,suffix)) :
    let next := x.first + (x.wire.length - suffix.length)
    ∃ t, Route engine .linuxRV a.b (decoderChildren a rest) (checkedLog a x rest) a.initial t ∧
      Active l a x.q t 84 ∧
      HasWord t 19 (a.b.packet + BitVec.ofNat 64 a.b.stop) ∧
      Working .linuxRV a.b (bytes a a.initial) (bytes a t) (held a)
        [(88,BitVec.ofNat 64 next),(80,BitVec.ofNat 64 count),(72,BitVec.ofNat 64 delay),
         (64,BitVec.ofNat 64 largest),(104,0),(96,x.q.kind)] ∧
      next ≤ a.b.stop ∧ bytesAt a.b (bytes a t) next = suffix ∧
      (decoderTrace a .header x.first x.wire).length ≤ 320 := by
  intro next
  obtain ⟨s,run,act,stop,work,decoded,limit⟩ := throughHeader e d valid rest
  rw [TripleSite.Decoded,full] at decoded
  obtain ⟨bound,code,pub⟩ := decoded
  obtain ⟨t,check,after,same,last⟩ := checkHeader e act (status := 0) code stop
  have result := headerWords (i := x.first) work pub
  rw [← same] at result
  refine ⟨t,run.append (.block check (checkScope e)),after,last,result,bound,?_,limit⟩
  have eq := bytesAt_equal (m := bytes a t) (t := bytes a a.initial) e.geometry
    (fun v hv => result.fixed v (e.geometry.protectedRead (by simp) hv)) next
  rw [eq]
  unfold next
  rw [← bytesAt_suffix e.geometry,valid.bytes]
  exact (triple_fields full).suffix.symm

end Quic.FrameAck.RISCV64
