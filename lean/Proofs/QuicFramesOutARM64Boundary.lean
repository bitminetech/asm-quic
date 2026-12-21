import Proofs.QuicFramesOutARM64Prepare
import Proofs.QuicFramesOutARM64Report
import Proofs.QuicFramesOutARM64Engine
import Proofs.QuicFramesOutDelivery
import Proofs.QuicFramesOutInitial
import Proofs.QuicFramesOutCost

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

def startLog (a : Invocation os) : List Event :=
  firstEvent a.b :: prepareLog os.profile a.b

def exitLog (a : Invocation os) : List Event :=
  reportLog os.profile a.b ++ restoreLog os.profile a.b

theorem outsideCost (a : Invocation os) :
    (startLog a).length + (exitLog a).length ≤ 64 := by
  exact Nat.le_of_ble_eq_true rfl

def starting (a : Invocation os) := initial a.b (byteView (bytes a.initial.mem))
def result (a : Invocation os) := answer a.b (bytes a.initial.mem)

def Live (a : Invocation os) (s : Arm64.State) (i : Nat) (q : Quic.FramesOut.State) :=
  Active a s i q.app.wire.length ∧
    ∃ m, Installed os.profile a.b m (bytes s.mem) (dataSlots a) ∧
      DataView os.profile a.b (bytes a.initial.mem) m q

theorem enter (e : Loaded l a) (c : Children Arm64.State) :
    ∃ s, Route engine os.profile a.b c ((startLog a).map Observation.step) a.initial s ∧
      Live a s 76 (starting a) := by
  obtain ⟨s,run,h,bank⟩ := prepare e c
  refine ⟨s,run,h,_,bank,DataView.initialState e.geometry e.fields ?_⟩
  intro v fit
  exact Quic.TPWrite.ARM64.read_word _ _ fit

theorem finish (e : Loaded l a) (c : Children Arm64.State)
    (h : Live a s 1160 (result a)) :
    ∃ t, Route engine os.profile a.b c ((exitLog a).map Observation.step) s t ∧
      Framed a t ∧ restores a t ∧ reg t 0 = 0 ∧
      Delivery a.b (byteView (bytes a.initial.mem)) (result a) 0
        (wordAt (bytes t.mem)) (byteView (bytes t.mem)) ∧
      DataKeep os.profile a.b (bytes a.initial.mem) (bytes t.mem) := by
  obtain ⟨active,m,bank,view⟩ := h
  obtain ⟨u,path,ready,code,reply⟩ := reportExit e c active bank
  obtain ⟨t,last,abi,value,mem⟩ := epilogue e ready c code
  have delivered := view.delivery e.geometry bank (u := (bytes t.mem)) (by rw [mem];exact reply)
  have frame : Framed a t := by
    unfold Framed
    rw [mem]
    exact ready.frame
  refine ⟨t,?_,frame,abi,value,delivered⟩
  rw [exitLog,List.map_append]
  exact .append path last

end Quic.FramesOut.ARM64
