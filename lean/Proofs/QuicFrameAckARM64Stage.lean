import Proofs.QuicFrameAckARM64Prepare
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckARM64FirstSites
import Proofs.QuicFrameAckARM64SaveFrame

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def firstStageLog (os : OS) (b : Buffers) (cur : Address) (wire : Wire) : List Event :=
  firstPrepareLog os b ++
    (copyLog (byteLog .first os.profile b cur) 0 (window .first wire).length ++ firstArgumentsLog os b)

theorem firstStage (e : Loaded l a) {q : Input} {u0 : Arm64.State} {cur last : Address}
    {m : Bytes} {wire : Wire} {xs ys : Slots} (c : Children Arm64.State)
    (seg : Segment a.b m cur last wire) (ne : wire.length ≠ 0)
    (act : Active a q u0 192)
    (bank : Working os.profile a.b m (bytes u0.mem) xs ys)
    (away : ∀ j ∈ xs.map Prod.fst, 152 ≤ j ∨ j+8 ≤ 96)
    (cursor : reg u0 0 = cur) (stop : reg u0 1 = last) :
    ∃ t, Route engine os.profile a.b c ((firstStageLog os a.b cur wire).map Observation.step) u0 t ∧
      Active a q t 256 ∧
      Working os.profile a.b m (bytes t.mem) ((104,clipped .first wire)::((128,cur)::xs)) ys ∧
      TPRead.Stores (byte (bytes t.mem)) (a.b.slot os.profile) (window .first wire) ∧
      reg t 0 = a.b.slot os.profile ∧
      reg t 1 = arg os.profile a.b 8 ∧
      reg t 2 = arg os.profile a.b 16 ∧
      reg t 20 = reg u0 20 ∧
      reg t 21 = reg u0 21 ∧
      reg t 24 = reg u0 24 ∧
      reg t 25 = reg u0 25 ∧
      reg t 26 = reg u0 26 := by
  obtain ⟨u,path,ready,words,src,ptr,len,ix,p0,p1,p2,p3,p4⟩ :=
    firstPrepare e seg act bank away cursor stop
  have spare : ∀ j ∈ ((104,clipped .first wire)::((128,cur)::xs)).map Prod.fst,
      sharedOffset os.profile + capacity .first ≤ j ∨ j+8 ≤ sharedOffset os.profile := by
    intro j hj
    rw [show sharedOffset os.profile = 96 by cases os <;> rfl,capacity]
    simp only [List.map_cons,List.mem_cons] at hj
    rcases hj with rfl|rfl|hj
    all_goals first | decide | have := away j hj; omega
  obtain ⟨v,copy,after,bank',data,dest,c0,c1,c2,c3,c4⟩ :=
    copyBytes .first e c seg (window_pos _ ne) ready words spare src ptr len ix
  obtain ⟨t,setup,done,same,buf,num,out,a0,a1,a2,a3,a4⟩ :=
    firstArguments e after dest
  rw [firstStageLog,List.map_append,List.map_append]
  refine ⟨t,(Route.block path (firstPrepareScope e)).append
    (copy.append (.block setup (firstArgumentsScope e))),done,?_,?_,buf,num,out,
    a0.trans (c0.trans p0),
    a1.trans (c1.trans p1),
    a2.trans (c2.trans p2),
    a3.trans (c3.trans p3),
    a4.trans (c4.trans p4)⟩
  · rw [same];exact bank'
  · rw [same];exact data

def extraStageLog (os : OS) (b : Buffers) (cur : Address) (wire : Wire) : List Event :=
  extraPrepareLog os b ++
    (copyLog (byteLog .extra os.profile b cur) 0 (window .extra wire).length ++ extraArgumentsLog os b)

theorem extraStage (e : Loaded l a) {q : Input} {u0 : Arm64.State} {cur last : Address}
    {m : Bytes} {wire : Wire} {xs ys : Slots} (c : Children Arm64.State)
    (seg : Segment a.b m cur last wire) (ne : wire.length ≠ 0)
    (act : Active a q u0 340)
    (bank : Working os.profile a.b m (bytes u0.mem) xs ys)
    (away : ∀ j ∈ xs.map Prod.fst, 152 ≤ j ∨ j+8 ≤ 96)
    (cursor : reg u0 0 = cur) (stop : reg u0 1 = last) :
    ∃ t, Route engine os.profile a.b c ((extraStageLog os a.b cur wire).map Observation.step) u0 t ∧
      Active a q t 404 ∧
      Working os.profile a.b m (bytes t.mem) ((112,clipped .extra wire)::((144,cur)::xs)) ys ∧
      TPRead.Stores (byte (bytes t.mem)) (a.b.slot os.profile) (window .extra wire) ∧
      reg t 0 = a.b.slot os.profile ∧
      reg t 1 = arg os.profile a.b 16 ∧
      reg t 2 = arg os.profile a.b 24 ∧
      reg t 20 = reg u0 20 ∧
      reg t 21 = reg u0 21 ∧
      reg t 24 = reg u0 24 ∧
      reg t 25 = reg u0 25 ∧
      reg t 26 = reg u0 26 := by
  obtain ⟨u,path,ready,words,src,ptr,len,ix,p0,p1,p2,p3,p4⟩ :=
    extraPrepare e seg act bank away cursor stop
  have spare : ∀ j ∈ ((112,clipped .extra wire)::((144,cur)::xs)).map Prod.fst,
      sharedOffset os.profile + capacity .extra ≤ j ∨ j+8 ≤ sharedOffset os.profile := by
    intro j hj
    rw [show sharedOffset os.profile = 96 by cases os <;> rfl,capacity]
    simp only [List.map_cons,List.mem_cons] at hj
    rcases hj with rfl|rfl|hj
    all_goals first | decide | have := away j hj; omega
  obtain ⟨v,copy,after,bank',data,dest,c0,c1,c2,c3,c4⟩ :=
    copyBytes .extra e c seg (window_pos _ ne) ready words spare src ptr len ix
  obtain ⟨t,setup,done,same,buf,num,out,a0,a1,a2,a3,a4⟩ :=
    extraArguments e after dest
  rw [extraStageLog,List.map_append,List.map_append]
  refine ⟨t,(Route.block path (extraPrepareScope e)).append
    (copy.append (.block setup (extraArgumentsScope e))),done,?_,?_,buf,num,out,
    a0.trans (c0.trans p0),
    a1.trans (c1.trans p1),
    a2.trans (c2.trans p2),
    a3.trans (c3.trans p3),
    a4.trans (c4.trans p4)⟩
  · rw [same];exact bank'
  · rw [same];exact data

end Quic.FrameAck.ARM64
