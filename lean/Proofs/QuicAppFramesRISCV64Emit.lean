import Proofs.QuicAppFramesControlStep
import Proofs.QuicAppFramesRISCV64Echo
import Proofs.QuicAppFramesRISCV64RetireClear
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesRISCV64GateImage
import Proofs.QuicAppFramesRISCV64Fields

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 520000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {j : Field} {m : Bytes} {n : Nat}
open Quic.Put24.Contract (Profile)

open Quic.StreamFrame.Registered (Placed)


open Quic.StreamFree.Registered (wordAt)
open Quic.StreamFrame.Registered (Placed)

def encodedPC : Control → Nat
  | .done => clearPC .done
  | .response => clearPC .response
  | .retire => fieldEnd .retire
  | .data => clearPC .data
  | .streams => clearPC .streams

noncomputable def controlBytesLog (α : Type) (b : Buffers) (calls : Calls .linuxRV)
    (n : Nat) : Control → List (Observation (Sum MayElicit.Contract.Observations (Sum PutLog α)))
  | .done => (tagLog b n .done).map Observation.step
  | .response => (echoLog b n).map Observation.step
  | .retire => (tagLog b n .retire).map Observation.step ++ encodeLog α b calls (n+1) .retire
  | .data => (tagLog b n .data).map Observation.step ++ encodeLog α b calls (n+1) .data
  | .streams => (tagLog b n .streams).map Observation.step ++ encodeLog α b calls (n+1) .streams

theorem controlBytesCost {α : Type} (charge : α → Nat) (b : Buffers) (calls : Calls .linuxRV)
    (n : Nat) (c : Control) :
    cost (gateCharge (varintCharge charge)) (controlBytesLog α b calls n c) ≤ 122 := by
  cases c
  · rw [controlBytesLog,costSteps];exact Nat.le_of_ble_eq_true rfl
  · rw [controlBytesLog,costSteps];exact Nat.le_of_ble_eq_true rfl
  · have len : (tagLog b n .retire).length ≤ 3 := Nat.le_of_ble_eq_true rfl
    have := encodeCost charge b calls (n+1) .retire
    rw [controlBytesLog,costAppend,costSteps]
    omega
  · have len : (tagLog b n .data).length ≤ 3 := Nat.le_of_ble_eq_true rfl
    have := encodeCost charge b calls (n+1) .data
    rw [controlBytesLog,costAppend,costSteps]
    omega
  · have len : (tagLog b n .streams).length ≤ 3 := Nat.le_of_ble_eq_true rfl
    have := encodeCost charge b calls (n+1) .streams
    rw [controlBytesLog,costAppend,costSteps]
    omega

theorem controlBytes (e : Loaded l a) (z : PutImage a) (ring : Load .linuxRV)
    (rest : Children RAMMachine) (c : Control) (h : Active l a s (emitAt c) n)
    (bank : Prepared a m s c) {orig : Bytes} {q : Quic.AppFrames.State}
    (view : ControlView a.b orig m q)
    (want : c.pendingBit q.flags q.pending = true) (fit : n + c.reserve ≤ a.b.q.room) :
    ∃ t m', Route engine .linuxRV a.b (gateChildren a ring (varintChildren a z rest))
        (controlBytesLog rest.Log a.b a.calls n c) s t ∧
      Active l a t (encodedPC c) (n + (c.encode (readRequest a.b orig)).length) ∧
      Placed m m' (a.b.atByte n) (c.encode (readRequest a.b orig)) ∧
      Prepared a m' t c := by
  have g := e.geometry
  have room : n < a.b.q.room := by
    have : 0 < c.reserve := by cases c <;> decide
    omega
  cases c
  · obtain ⟨t,u,path,act,put,slots,scope⟩ := writeTag e .done h bank room
    exact ⟨t,u,.block path scope,act,put,slots⟩
  · have challenge : wordAt m (a.b.connection+2376) = wordAt orig (a.b.connection+2376) :=
      view.keep.conn g (d := 2376) (by decide) (by decide)
    obtain ⟨t,u,path,act,put,slots,scope⟩ := echo e h bank.1 challenge fit
    exact ⟨t,u,.block path scope,act,put,⟨slots,by intro eq;cases eq⟩⟩
  · obtain ⟨u,v,path,act,put,slots,scope⟩ := writeTag e .retire h bank room
    have unchanged (x : Address) (hit : a.b.state.Contains x) : v x.toNat = m x.toNat :=
      g.outsideWire room put x (g.stateWire x hit)
    have data := (view.data g).preserve g unchanged
    have needed : Field.retire = .retire → wordAt v (a.b.connection+224) = a.b.q.sequence.toBitVec := by
      intro _
      refine (sameWord g.state (g.connectionRead (i := 224) (by decide)) unchanged).trans ?_
      change q.pending = true at want
      exact view.retirement.trans (if_pos want)
    have bound : n+1+(Field.retire.encoded a.b.q).length ≤ a.b.q.room := by
      change n+9 ≤ _ at fit
      have := Field.retire.small a.b.q
      omega
    obtain ⟨t,w,run,next,placed,kept⟩ := encodeField e z ring rest .retire act slots data needed bound
    have all := placedAppend g put placed (by
      change n+(1+(Field.retire.encoded a.b.q).length) ≤ a.b.q.room;omega)
    have equal : Control.retire.encode (readRequest a.b orig) =
        [tag (Recorded.retire.control)] ++ Field.retire.encoded a.b.q := by
      simp only [Control.encode,readRequest,request,Recorded.control,tag,List.cons_append,
        List.nil_append,Field.encoded,Field.number]
    rw [equal]
    refine ⟨t,w,.append (.block path scope) run,?_,all,kept⟩
    rw [List.length_append,← Nat.add_assoc];exact next
  · obtain ⟨u,v,path,act,put,slots,scope⟩ := writeTag e .data h bank room
    have unchanged (x : Address) (hit : a.b.state.Contains x) : v x.toNat = m x.toNat :=
      g.outsideWire room put x (g.stateWire x hit)
    have data := (view.data g).preserve g unchanged
    have needed : Field.data = .retire → wordAt v (a.b.connection+224) = a.b.q.sequence.toBitVec := by
      intro eq;cases eq
    have bound : n+1+(Field.data.encoded a.b.q).length ≤ a.b.q.room := by
      change n+9 ≤ _ at fit
      have := Field.data.small a.b.q
      omega
    obtain ⟨t,w,run,next,placed,kept⟩ := encodeField e z ring rest .data act slots data needed bound
    have all := placedAppend g put placed (by
      change n+(1+(Field.data.encoded a.b.q).length) ≤ a.b.q.room;omega)
    have equal : Control.data.encode (readRequest a.b orig) =
        [tag (Recorded.data.control)] ++ Field.data.encoded a.b.q := by
      simp only [Control.encode,readRequest,request,Recorded.control,tag,List.cons_append,
        List.nil_append,Field.encoded,Field.number]
    rw [equal]
    refine ⟨t,w,.append (.block path scope) run,?_,all,kept⟩
    rw [List.length_append,← Nat.add_assoc];exact next
  · obtain ⟨u,v,path,act,put,slots,scope⟩ := writeTag e .streams h bank room
    have unchanged (x : Address) (hit : a.b.state.Contains x) : v x.toNat = m x.toNat :=
      g.outsideWire room put x (g.stateWire x hit)
    have data := (view.data g).preserve g unchanged
    have needed : Field.streams = .retire → wordAt v (a.b.connection+224) = a.b.q.sequence.toBitVec := by
      intro eq;cases eq
    have bound : n+1+(Field.streams.encoded a.b.q).length ≤ a.b.q.room := by
      change n+9 ≤ _ at fit
      have := Field.streams.small a.b.q
      omega
    obtain ⟨t,w,run,next,placed,kept⟩ := encodeField e z ring rest .streams act slots data needed bound
    have all := placedAppend g put placed (by
      change n+(1+(Field.streams.encoded a.b.q).length) ≤ a.b.q.room;omega)
    have equal : Control.streams.encode (readRequest a.b orig) =
        [tag (Recorded.streams.control)] ++ Field.streams.encoded a.b.q := by
      simp only [Control.encode,readRequest,request,Recorded.control,tag,List.cons_append,
        List.nil_append,Field.encoded,Field.number]
    rw [equal]
    refine ⟨t,w,.append (.block path scope) run,?_,all,kept⟩
    rw [List.length_append,← Nat.add_assoc];exact next

end Quic.AppFrames.RISCV64
