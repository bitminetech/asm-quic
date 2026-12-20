import Proofs.QuicStreamOutRISCV64ThroughPublish

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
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

variable {q : Quic.StreamOut.State} {c : Control}

theorem Scheduled.clear (e : Loaded l a) (put : PutImage a) (ring : Load .linuxRV)
    (rest : Children RAMMachine) (h : Scheduled l a s (clearPC c) q) :
    ∃ t, Route engine .linuxRV a.b (controlChildren a put ring rest)
        ((clearLog a.b c).map Observation.step) s t ∧
      Scheduled l a t (afterClear c) (q.clear c.bit) := by
  obtain ⟨act,m,bank,view⟩ := h
  obtain ⟨t,run,done,slots⟩ := clearControl e c act bank view.flags
  exact ⟨t,.block run (clearScope e c),done,_,slots,view.clear e.geometry c⟩

theorem Scheduled.encode (e : Loaded l a) (put : PutImage a) (ring : Load .linuxRV)
    (rest : Children RAMMachine) (h : Scheduled l a s (emitAt c) q)
    (fit : q.wire.length + c.reserve ≤ a.b.q.room) :
    ∃ t, Route engine .linuxRV a.b (controlChildren a put ring rest)
        (controlBytesLog (Sum RecordLog (Sum MarkLog rest.Log)) a.b a.calls q.wire.length c) s t ∧
      Scheduled l a t (encodedPC c) (encodedState a.b q c) := by
  obtain ⟨act,m,bank,view⟩ := h
  obtain ⟨t,u,run,done,placed,slots⟩ := controlBytes e put ring (recordChildren a (markChildren a rest))
    c act bank (view.data e.geometry) fit
  refine ⟨t,run,?_,u,slots,view.encode e.geometry fit placed⟩
  simpa only [encodedState,List.length_append] using done

noncomputable def commitLog (α : Type) (b : Buffers) (calls : Calls .linuxRV)
    (c : Control) (count : UInt64) : List (Observation (ControlLog α)) :=
  let clear := (clearLog b c).map Observation.step
  let publish := publishLog α b calls c count
  if c = .credit then publish ++ clear else clear ++ publish

theorem commitCost {α : Type} (charge : α → Nat) (b : Buffers) (calls : Calls .linuxRV)
    (c : Control) (count : UInt64) :
    cost (controlCharge charge) (commitLog α b calls c count) ≤ 38 := by
  have length : (clearLog b c).length ≤ 5 := by cases c <;> exact Nat.le_of_ble_eq_true rfl
  have bound := publishCost charge b calls c count
  simp only [commitLog]
  split <;> rw [costAppend,costSteps] <;> omega

theorem Scheduled.commit (e : Loaded l a) (put : PutImage a) (recImage : RecordImage a)
    (mark : MarkImage a) (ring : Load .linuxRV) (rest : Children RAMMachine)
    (h : Scheduled l a s (encodedPC c) (encodedState a.b q c))
    (allowed : MayElicit.allowed {q.gate with needsReference := 1} = true) :
    ∃ t, Route engine .linuxRV a.b (controlChildren a put ring rest)
        (commitLog rest.Log a.b a.calls c q.gate.referenceCount) s t ∧
      Scheduled l a t (guardExit c .skip) (emitControl a.b.q q c) := by
  cases c
  · obtain ⟨v,clear,ready⟩ := Scheduled.clear (c := .reset) e put ring rest h
    obtain ⟨t,publish,done⟩ := throughPublish (c := .reset) e put recImage mark ring rest ready allowed
    exact ⟨t,.append clear publish,done⟩
  · obtain ⟨v,clear,ready⟩ := Scheduled.clear (c := .stop) e put ring rest h
    obtain ⟨t,publish,done⟩ := throughPublish (c := .stop) e put recImage mark ring rest ready allowed
    exact ⟨t,.append clear publish,done⟩
  · obtain ⟨v,publish,ready⟩ := throughPublish (c := .credit) e put recImage mark ring rest h allowed
    obtain ⟨t,clear,done⟩ := Scheduled.clear (c := .credit) e put ring rest ready
    exact ⟨t,.append publish clear,done⟩

end Quic.StreamOut.RISCV64
