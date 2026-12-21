import Proofs.QuicFramesOutARM64Regular
import Proofs.QuicFramesOutARM64Suffix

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

variable {α : Type}

open Quic.StreamFrame.Registered (Placed)
open Quic.StreamFree.Registered (wordAt)

theorem regularBound (charge : α → Nat) (a : Invocation os) :
    cost (spaceCharge (varintCharge charge)) (regularTrace α a) ≤ 288 := by
  have outside := earlyBound (varintCharge (α := PutLog) charge) a
  have suffix : (suffixLog a.b (closeBody a.b).length).length ≤ 7 := by
    unfold suffixLog
    split <;> exact Nat.le_of_ble_eq_true rfl
  have encode : cost (spaceCharge (varintCharge charge))
      ((errorTrace α os.profile a.b).map (relabel Sum.inr)) ≤ 76 := by
    unfold errorTrace tagLog
    split <;> exact Nat.le_of_ble_eq_true rfl
  have transfer : (errorCopyLog os.profile a.b 1).length ≤ 66 := by
    have := VarField.error.small a.b
    have feed : (feedErrorLog os.profile a.b).length = 5 := rfl
    simp only [errorCopyLog,List.length_append,copyCost,List.length_singleton]
    omega
  simp only [earlyTrace,costAppend,costSteps] at outside
  simp only [regularTrace,costAppend,costSteps]
  omega

end Quic.FramesOut.ARM64
