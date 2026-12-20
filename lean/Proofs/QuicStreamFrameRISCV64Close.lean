import Expected.QuicStreamFrameRISCV64Images
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64MarkBack

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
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

variable {fit : representable a.b.q}

abbrev Trace := List (Observation (Nested MarkLog))

def markSteps (b : Buffers) (calls : Calls .linuxRV) : Trace :=
  (markEntryLog b).map Observation.step ++
    [.nested .mark (.inr (.inr (.inr (.inr (.inr (markLog .linuxRV b calls))))))]

theorem markStepsCost (b : Buffers) (calls : Calls .linuxRV) :
    cost (nestedCost .linuxRV List.length) (markSteps b calls) ≤ 10 := by
  exact Nat.le_of_ble_eq_true rfl

theorem throughMark (e : Loaded l a) (img : Images a ring) (h : AfterAdd l a fit s) :
    ∃ t, Route engine .linuxRV a.b (children img) (markSteps a.b a.calls) s t ∧ ToReport l a fit t := by
  obtain ⟨u,path,live⟩ := enterMark e img.mark.aligned h
  obtain ⟨t,run,proof,unique,post⟩ := live.run e img.mark
  have done := live.back e post
  refine ⟨t,(.append (.block path (markEntryScope e)) ?_),done⟩
  exact .call .mark (Call.elicit.present _) live.pc ⟨rfl,run⟩ proof
    (fun v other => unique v other.2)

def successLog (b : Buffers) (calls : Calls .linuxRV) (fit : representable b.q) (pre : Trace) : Trace :=
  sentLog b (pre ++ appendLog MarkLog b fit ++ markSteps b calls)

theorem successCost (b : Buffers) (calls : Calls .linuxRV) (fit : representable b.q) (pre : Trace) :
    cost (nestedCost .linuxRV List.length) (successLog b calls fit pre) ≤
      cost (nestedCost .linuxRV List.length) pre + 170 := by
  apply Nat.le_trans (sentCost b _ _)
  rw [costAppend,costAppend]
  have h := appendCost (List.length (α := Elicit.Registered.TraceEvent)) b fit
  have k := markStepsCost b calls
  rw [Nat.add_assoc, Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add h (Nat.add_le_add k (Nat.le_refl 20))) _

theorem finishReadSuccess (e : Loaded l a) (img : Images a ring) {pre : Trace}
    (head : Route engine .linuxRV a.b (children img) pre a.initial s)
    (checked : CheckedReader l a fit s 0) (reach : reachesReader a.b.q fit) :
    ∃ t, Complete a (children img) (successLog a.b a.calls fit pre) t := by
  obtain ⟨u,first,h⟩ := throughAdd e ring img.put img.add (markChildren a) checked reach
  obtain ⟨v,last,w⟩ := throughMark e img h
  exact finishSent e ((head.append first).append last) w

end Quic.StreamFrame.RISCV64
