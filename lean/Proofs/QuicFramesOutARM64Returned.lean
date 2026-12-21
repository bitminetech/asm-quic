import Proofs.QuicFramesOutARM64Phase

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)

structure Returned (a : Invocation os) (c : Children Arm64.State) (log : List (Observation c.Log))
    (t : Arm64.State) : Prop where
  route : Route engine os.profile a.b c log a.initial t
  frame : Framed a t
  abi : restores a t
  value : reg t 0 = 0
  delivered : Delivery a.b (byteView (bytes a.initial.mem)) (result a) 0
    (wordAt (bytes t.mem)) (byteView (bytes t.mem))
  keep : DataKeep os.profile a.b (bytes a.initial.mem) (bytes t.mem)
  first : First engine os.profile a.b c a.initial t
  unique : ∀ u, First engine os.profile a.b c a.initial u → t = u

theorem completePath (e : Loaded l a) {c : Children Arm64.State} {log : List (Observation c.Log)}
    (run : Route engine os.profile a.b c log a.initial s) (h : Live a s 1160 (result a)) :
    ∃ t, Returned a c (log ++ (exitLog a).map Observation.step) t := by
  obtain ⟨t,path,frame,abi,value,delivery,keep⟩ := finish e c h
  have route := run.append path
  obtain ⟨first,unique⟩ := route.complete e.geometry.separate deterministic (congrArg some abi.1)
  exact ⟨t,route,frame,abi,value,delivery,keep,first,unique⟩

def deferredLog (a : Invocation os) := (phaseTrace a ++ closeGuardLog a.b) ++ exitLog a

theorem deferredBound (a : Invocation os) : (deferredLog a).length ≤ 80 := by
  have starting := outsideCost a
  have phase : (phaseLog a.b).length ≤ 3 := by exact Nat.le_of_ble_eq_true rfl
  have guard : (closeGuardLog a.b).length ≤ 8 := by
    unfold closeGuardLog
    split <;> exact Nat.le_of_ble_eq_true rfl
  simp only [deferredLog,phaseTrace,List.length_append]
  omega

theorem deferred (e : Loaded l a) (c : Children Arm64.State)
    (hp : a.b.phase = 3) (skip : deferClose a.b) :
    ∃ t, Returned a c ((deferredLog a).map Observation.step) t ∧
      wordAt (bytes t.mem) a.b.report = 0 := by
  obtain ⟨u,beg,atClose⟩ := dispatch e c
  rw [if_pos hp] at atClose
  obtain ⟨v,path,_,fin⟩ := dispatchClose e c atClose
  rw [if_pos skip] at fin
  have resultEq : result a = starting a := noClose a.b _ hp skip
  have live := fin.live e
  rw [← resultEq] at live
  obtain ⟨t,done⟩ := completePath e (beg.append path) live
  refine ⟨t,?_,?_⟩
  · rw [deferredLog,List.map_append,List.map_append]
    exact done
  · have count := done.delivered.report
    rw [resultEq] at count
    exact BitVec.toNat_inj.mp count

theorem deferredEqual {d : Invocation os} (same : a.b = d.b) :
    deferredLog a = deferredLog d := by
  unfold deferredLog phaseTrace startLog exitLog
  rw [same]

end Quic.FramesOut.ARM64
