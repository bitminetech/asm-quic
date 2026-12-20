import Proofs.QuicFramesOutRISCV64Phase

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)

structure Returned (a : Invocation) (c : Children RAMMachine) (log : List (Observation c.Log))
    (t : RAMMachine) : Prop where
  route : Route engine .linuxRV a.b c log a.initial t
  abi : restores a t
  value : HasWord t 10 0
  delivered : Delivery a.b (byteView (bytes a a.initial)) (result a) 0
    (wordAt (bytes a t)) (byteView (bytes a t))
  keep : DataKeep .linuxRV a.b (bytes a a.initial) (bytes a t)
  first : First engine .linuxRV a.b c a.initial t
  unique : ∀ u, First engine .linuxRV a.b c a.initial u → t = u

theorem completePath (e : Loaded l a) {c : Children RAMMachine} {log : List (Observation c.Log)}
    (run : Route engine .linuxRV a.b c log a.initial s) (h : Live l a s 970 (result a)) :
    ∃ t, Returned a c (log ++ (exitLog a).map Observation.step) t := by
  obtain ⟨t,path,abi,value,delivery,keep⟩ := finish e c h
  have route := run.append path
  obtain ⟨first,unique⟩ := route.complete e.geometry.separate deterministic abi.1
  exact ⟨t,route,abi,value,delivery,keep,first,unique⟩

def deferredLog (a : Invocation) := (phaseTrace a ++ closeGuardLog a.b) ++ exitLog a

theorem deferredBound (a : Invocation) : (deferredLog a).length ≤ 80 := by
  have starting := outsideCost a
  have phase : (phaseLog a.b).length ≤ 3 := by exact Nat.le_of_ble_eq_true rfl
  have guard : (closeGuardLog a.b).length ≤ 8 := by
    unfold closeGuardLog
    split <;> exact Nat.le_of_ble_eq_true rfl
  simp only [deferredLog,phaseTrace,List.length_append]
  omega

theorem deferred (e : Loaded l a) (c : Children RAMMachine)
    (hp : a.b.phase = 3) (skip : deferClose a.b) :
    ∃ t, Returned a c ((deferredLog a).map Observation.step) t ∧
      wordAt (bytes a t) a.b.report = 0 := by
  obtain ⟨u,beg,atClose⟩ := dispatch e c
  rw [if_pos hp] at atClose
  obtain ⟨v,path,fin⟩ := dispatchClose e c atClose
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

theorem deferredEqual {d : Invocation} (same : a.b = d.b) :
    deferredLog a = deferredLog d := by
  unfold deferredLog phaseTrace startLog exitLog
  rw [same]
  rfl

end Quic.FramesOut.RISCV64
