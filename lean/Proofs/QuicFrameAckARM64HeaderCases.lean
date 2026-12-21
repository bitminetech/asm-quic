import Proofs.QuicFrameAckARM64HeaderCheck
import Proofs.QuicFrameAckARM64Truncated

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamAdvance.ARM64 (MemoryFrame)

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000


open Quic.Slot.Registered (Obs)

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def checkedLog (a : Invocation os) (x : Packet) (rest : Children Arm64.State) :=
  headerLog a x rest ++ (headerCheck a.b).map Observation.step

def shortLog (a : Invocation os) (x : Packet) (rest : Children Arm64.State) :=
  checkedLog a x rest ++ (truncLog a.b ++ (resultLog os a.b ++ restoreLog os.profile a.b)).map Observation.step

theorem shortHeader (e : Loaded l a) (d : DecoderLease a) {x : Packet}
    (valid : x.Valid a.b (bytes a.initial.mem)) (rest : Children Arm64.State) (short : triple x.wire = none) :
    ∃ t, Route engine os.profile a.b (decoderChildren a rest) (shortLog a x rest) a.initial t ∧
      restores a t ∧ reg t 0 = 0 ∧
      wordAt (bytes t.mem) a.b.result = 0 ∧ wordAt (bytes t.mem) (a.b.result+8) = 7 ∧
      (∀ v : Address, a.b.state.Contains v → bytes t.mem v.toNat = bytes a.initial.mem v.toNat) ∧
      (∀ v : Address, untouched os.profile a.b v → bytes t.mem v.toNat = bytes a.initial.mem v.toNat) ∧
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
    (valid : x.Valid a.b (bytes a.initial.mem)) (rest : Children Arm64.State)
    {largest delay count : Nat} {suffix : Wire}
    (full : triple x.wire = some (largest,delay,count,suffix)) :
    let next := x.first + (x.wire.length - suffix.length)
    ∃ t, Route engine os.profile a.b (decoderChildren a rest) (checkedLog a x rest) a.initial t ∧
      Active a x.q t 88 ∧
      reg t 21 = a.b.packet + BitVec.ofNat 64 a.b.stop ∧
      Working os.profile a.b (bytes a.initial.mem) (bytes t.mem) (held a)
        [(88,BitVec.ofNat 64 next),(80,BitVec.ofNat 64 count),(72,BitVec.ofNat 64 delay),
         (64,BitVec.ofNat 64 largest),(104,0),(96,x.q.kind)] ∧
      next ≤ a.b.stop ∧ bytesAt a.b (bytes t.mem) next = suffix ∧
      (decoderTrace a .header x.first x.wire).length ≤ 320 := by
  intro next
  obtain ⟨s,run,act,stop,work,decoded,limit⟩ := throughHeader e d valid rest
  rw [TripleSite.Decoded,full] at decoded
  obtain ⟨bound,code,pub⟩ := decoded
  obtain ⟨t,check,after,same,last⟩ := checkHeader e act (status := 0) code stop
  have result := headerWords (i := x.first) work pub
  rw [← same] at result
  refine ⟨t,run.append (.block check (checkScope e)),after,last,result,bound,?_,limit⟩
  have eq := bytesAt_equal (m := bytes t.mem) (t := bytes a.initial.mem) e.geometry
    (fun v hv => result.fixed v (e.geometry.protectedRead (by simp) hv)) next
  rw [eq]
  unfold next
  rw [← bytesAt_suffix e.geometry,valid.bytes]
  exact (triple_fields full).suffix.symm

end Quic.FrameAck.ARM64
