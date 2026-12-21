import Proofs.QuicOnAckARM64Evidence
import Proofs.QuicOnAckARM64Decision
import Proofs.QuicOnAckDecisionReference

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

def largestLog (α : Type) (a : Invocation os) (k : SpaceID) (d : Decision) :
    List (Observation (Sum SpaceLog α)) :=
  throughLog α a k ++
    ((compareLog os.profile a.b k ++ decisionLog a.b k d).map Observation.step)

theorem beforeHistory (e : Loaded l a) (z : SpaceImage a) (rest : Children Arm64.State)
    (input : Arguments a.b (bytes a.initial.mem) q) (nonempty : q.count ≠ 0)
    (fit : 16 ≤ a.b.rangeExtent) (k : SpaceID) (first : k.call = .choose)
    (key : q.space = k.value) :
    let m := bytes a.initial.mem
    let d := decision a.b q k m
    ∃ t, Route engine os.profile a.b (spaceChildren a rest) (largestLog rest.Log a k d) a.initial t ∧
      Staged a q k m (d.update a.b m k) d.flags t 164 := by
  obtain ⟨s,start,act,bank,batch⟩ := throughSpace e z rest input nonempty k first key
  obtain ⟨u,loads,view,slots,zero,ptr,high,old⟩ := compareInputs e fit act bank batch
  obtain ⟨t,steps,done⟩ := decideLargest e (k := k) (q := q) (m := bytes a.initial.mem)
    (s := u) ⟨view,slots,zero,ptr,high,old⟩
  exact ⟨t,.append start (.block (loads.append steps)
    ((compareScope e k fit).append (decisionScope e k _))),done⟩

theorem largestCorrect (e : Loaded l a) (z : SpaceImage a) (rest : Children Arm64.State)
    (input : Arguments a.b (bytes a.initial.mem) q) (nonempty : q.count ≠ 0)
    (fit : 16 ≤ a.b.rangeExtent) (k : SpaceID) (first : k.call = .choose)
    (key : q.space = k.value) (prev : Quic.OnAck.State)
    (old : prev.largestAcked q.space.toNat = optional (prior a.b (bytes a.initial.mem) k))
    (bounded : (largest a.b (bytes a.initial.mem)).toNat < 2^62)
    (role : prev.isServer = decide (wordAt (bytes a.initial.mem) (a.b.connection+16) ≠ 0))
    (confirmed : prev.handshakeConfirmed = decide (wordAt (bytes a.initial.mem) (a.b.connection+72) &&& 8 ≠ 0)) :
    let m := bytes a.initial.mem
    let d := decision a.b q k m
    let after := prev.advanceLargest q.space.toNat (largest a.b m).toNat
    ∃ t, Route engine os.profile a.b (spaceChildren a rest) (largestLog rest.Log a k d) a.initial t ∧
      Staged a q k m (d.update a.b m k) d.flags t 164 ∧
      optional (prior a.b (bytes t.mem) k) = after.largestAcked q.space.toNat ∧
      (d.flags = 8 ↔ prev.peerCompletedAddressValidation = false ∧
        after.peerCompletedAddressValidation = true) := by
  obtain ⟨t,route,h⟩ := beforeHistory e z rest input nonempty fit k first key
  have same : prior a.b (bytes t.mem) k =
      prior a.b ((decision a.b q k (bytes a.initial.mem)).update a.b (bytes a.initial.mem) k) k :=
    h.bank.prior e.geometry k
  exact ⟨t,route,h,(congrArg optional same).trans (decisionLargest prev old bounded),
    decisionValidation prev old role confirmed⟩

end Quic.OnAck.ARM64
