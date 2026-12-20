import Proofs.QuicFramesOutRISCV64Prepare
import Proofs.QuicFramesOutRISCV64Report
import Proofs.QuicFramesOutRISCV64Engine
import Proofs.QuicFramesOutDelivery
import Proofs.QuicFramesOutInitial
import Proofs.QuicFramesOutCost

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

def startLog (a : Invocation) : List Event :=
  observe a.b.entry 0 a.initial :: prepareLog a.b

def exitLog (a : Invocation) : List Event :=
  reportLog a.b ++ restoreLog a.b

theorem outsideCost (a : Invocation) :
    (startLog a).length + (exitLog a).length ≤ 64 := by
  exact Nat.le_of_ble_eq_true rfl

def starting (a : Invocation) := initial a.b (byteView (bytes a a.initial))
def result (a : Invocation) := answer a.b (bytes a a.initial)

def Live (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (i : Nat) (q : Quic.FramesOut.State) :=
  Active l a s i q.app.wire.length ∧
    ∃ m, Installed .linuxRV a.b m (bytes a s) (dataSlots a) ∧
      DataView .linuxRV a.b (bytes a a.initial) m q

theorem enter (e : Loaded l a) (c : Children RAMMachine) :
    ∃ s, Route engine .linuxRV a.b c ((startLog a).map Observation.step) a.initial s ∧
      Live l a s 60 (starting a) := by
  obtain ⟨s,run,h,bank⟩ := prepare e c
  refine ⟨s,run,h,_,bank,DataView.initialState e.geometry e.fields ?_⟩
  intro v fit
  exact mappedWord fit rfl

theorem finish (e : Loaded l a) (c : Children RAMMachine)
    (h : Live l a s 970 (result a)) :
    ∃ t, Route engine .linuxRV a.b c ((exitLog a).map Observation.step) s t ∧
      restores a t ∧ HasWord t 10 0 ∧
      Delivery a.b (byteView (bytes a a.initial)) (result a) 0
        (wordAt (bytes a t)) (byteView (bytes a t)) ∧
      DataKeep .linuxRV a.b (bytes a a.initial) (bytes a t) := by
  obtain ⟨active,m,bank,view⟩ := h
  obtain ⟨u,path,ready,code,reply⟩ := reportExit e c active bank
  obtain ⟨t,last,abi,value,mem⟩ := epilogue e ready c code
  have delivered := view.delivery e.geometry bank (u := (bytes a t)) (by rw [mem];exact reply)
  refine ⟨t,?_,abi,value,delivered⟩
  rw [exitLog,List.map_append]
  exact .append path last

end Quic.FramesOut.RISCV64
