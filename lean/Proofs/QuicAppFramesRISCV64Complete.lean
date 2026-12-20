import Proofs.QuicAppFramesRISCV64Opening
import Proofs.QuicAppFramesRISCV64Engine
noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {layout : WriterMap .linuxRV}

def exitLog (a : Invocation) : List (Observation Log) :=
  (reportLog a.b).map Observation.step ++ (restoreLog a.b).map Observation.step

noncomputable def fullLog (a : Invocation) (ring : Load .linuxRV) (xs : List (Observation StreamLog)) :=
  prefixLog a ring ++ (xs.map (relabel embed) ++ exitLog a)

structure Complete (a : Invocation) {layout : WriterMap .linuxRV} {ring : Load .linuxRV}
    (img : Images a layout ring) (xs : List (Observation StreamLog)) (t : RAMMachine) : Prop where
  route : Route engine .linuxRV a.b (children img) (fullLog a ring xs) a.initial t
  bound : cost (chargeLog .linuxRV) (fullLog a ring xs) ≤ budget a.b
  seen : Walk a layout ring a.b.slots (controlled a.b (bytes a a.initial)) xs
  abi : restores a t
  value : HasWord t 10 0
  delivered : Delivery a.b (byteView (bytes a a.initial)) (answer a.b (bytes a a.initial)) 0 (wordAt (bytes a t)) (byteView (bytes a t))
  keep : DataKeep .linuxRV a.b (bytes a a.initial) (bytes a t)
  first : First engine .linuxRV a.b (children img) a.initial t
  unique : ∀ u, First engine .linuxRV a.b (children img) a.initial u → t = u

theorem singleRun (e : Loaded l a) (img : Images a layout ring) :
    ∃ xs t, Complete a img xs t := by
  obtain ⟨v,m,beg,atIndex,data,early⟩ := openStreams e img
  obtain ⟨u,out,xs,run,seen,bound,active,bank,done⟩ :=
    walkStreams e img.index img.writer (fun _ h => h) e.geometry.unique data atIndex
  obtain ⟨r,path,ready,code,reply⟩ := reportExit e (children img) active bank
  obtain ⟨t,last,abi,value,mem⟩ := epilogue e ready (children img) code
  obtain ⟨delivered,keep⟩ := done.delivery e.geometry bank
    (u := (bytes a t)) (by rw [mem];exact reply)
  have route : Route engine .linuxRV a.b (children img) (fullLog a ring xs) a.initial t :=
    .append beg (.append (embedRoute img run) (.append path last))
  obtain ⟨first,unique⟩ := route.complete e.geometry.separate deterministic abi.1
  refine ⟨xs,t,route,?_,seen,abi,value,delivered,keep,first,unique⟩
  have tail : cost (chargeLog .linuxRV) (exitLog a) ≤ 40 := by
    rw [exitLog,costAppend,costSteps,costSteps]
    exact Nat.le_of_ble_eq_true rfl
  rw [fullLog,costAppend,costAppend,costRelabel embed (streamCharge .linuxRV) _ (fun _ => rfl),budget]
  omega

end Quic.AppFrames.RISCV64
