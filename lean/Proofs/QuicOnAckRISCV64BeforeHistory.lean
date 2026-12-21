import Proofs.QuicOnAckRISCV64Evidence
import Proofs.QuicOnAckRISCV64Decision
import Proofs.QuicOnAckDecisionReference

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

def largestLog (α : Type) (a : Invocation) (k : SpaceID) (d : Decision) :
    List (Observation (Sum SpaceLog α)) :=
  throughLog α a k ++
    ((compareLog a.b k ++ decisionLog a.b k d).map Observation.step)

theorem beforeHistory (e : Loaded l a) (z : SpaceImage a) (rest : Children RAMMachine)
    (input : Arguments a.b (bytes a a.initial) q) (nonempty : q.count ≠ 0)
    (fit : 16 ≤ a.b.rangeExtent) (k : SpaceID) (first : k.call = .choose)
    (key : q.space = k.value) :
    let m := bytes a a.initial
    let d := decision a.b q k m
    ∃ t, Route engine .linuxRV a.b (spaceChildren a rest) (largestLog rest.Log a k d) a.initial t ∧
      Staged l a q k m (d.update a.b m k) d.flags t 140 := by
  obtain ⟨s,start,act,bank,batch⟩ := throughSpace e z rest input nonempty k first key
  obtain ⟨u,loads,view,slots,zero,ptr,high,old⟩ := compareInputs e fit act bank batch
  obtain ⟨t,steps,done⟩ := decideLargest e (k := k) (q := q) (m := bytes a a.initial)
    (s := u) ⟨view,slots,zero,ptr,high,old⟩
  exact ⟨t,.append start (.block (loads.append steps)
    ((compareScope e k fit).append (decisionScope e k _))),done⟩

theorem largestCorrect (e : Loaded l a) (z : SpaceImage a) (rest : Children RAMMachine)
    (input : Arguments a.b (bytes a a.initial) q) (nonempty : q.count ≠ 0)
    (fit : 16 ≤ a.b.rangeExtent) (k : SpaceID) (first : k.call = .choose)
    (key : q.space = k.value) (prev : Quic.OnAck.State)
    (old : prev.largestAcked q.space.toNat = optional (prior a.b (bytes a a.initial) k))
    (bounded : (largest a.b (bytes a a.initial)).toNat < 2^62)
    (role : prev.isServer = decide (wordAt (bytes a a.initial) (a.b.connection+16) ≠ 0))
    (confirmed : prev.handshakeConfirmed = decide (wordAt (bytes a a.initial) (a.b.connection+72) &&& 8 ≠ 0)) :
    let m := bytes a a.initial
    let d := decision a.b q k m
    let after := prev.advanceLargest q.space.toNat (largest a.b m).toNat
    ∃ t, Route engine .linuxRV a.b (spaceChildren a rest) (largestLog rest.Log a k d) a.initial t ∧
      Staged l a q k m (d.update a.b m k) d.flags t 140 ∧
      optional (prior a.b (bytes a t) k) = after.largestAcked q.space.toNat ∧
      (d.flags = 8 ↔ prev.peerCompletedAddressValidation = false ∧
        after.peerCompletedAddressValidation = true) := by
  obtain ⟨t,route,h⟩ := beforeHistory e z rest input nonempty fit k first key
  have same : prior a.b (bytes a t) k =
      prior a.b ((decision a.b q k (bytes a a.initial)).update a.b (bytes a a.initial) k) k :=
    h.bank.prior e.geometry k
  exact ⟨t,route,h,(congrArg optional same).trans (decisionLargest prev old bounded),
    decisionValidation prev old role confirmed⟩

end Quic.OnAck.RISCV64
