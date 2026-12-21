import Proofs.QuicFramesOutRISCV64WritePair
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutCryptoPlan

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
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

variable {q : Quic.FramesOut.State}


def payloadStart (b : Buffers) (q : Quic.FramesOut.State) := offsetEnd b q + 2

def headerState (b : Buffers) (q : Quic.FramesOut.State) :=
  extend (offsetState b q) (lengthBytes b q)

theorem headerLength (b : Buffers) (q : Quic.FramesOut.State) :
    (headerState b q).app.wire.length = payloadStart b q := by
  simp only [headerState,extend,List.length_append,offsetLength,lengthBytes_eq,payloadStart]
  rfl

structure BeforePayload (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) (q : Quic.FramesOut.State) : Prop where
  active : Active l a t 666 (sizeCursor a.b q)
  dst : HasWord t 10 (a.b.atByte (payloadStart a.b q))
  state : ∃ m, Installed .linuxRV a.b m (bytes a t) (cryptoSlots a q) ∧
    DataView .linuxRV a.b (bytes a a.initial) m (headerState a.b q)

noncomputable def headerTrace (α : Type) (a : Invocation) (q : Quic.FramesOut.State) :=
  (offsetTrace (Sum Quic.Put24.Contract.Public α) a q ++
    (lengthTrace α a).map (relabel (Sum.inr (α := PutLog)))) ++
    (pairLog a.b (offsetEnd a.b q)).map Observation.step

theorem throughHeader (e : Loaded l a) (z : PutImage a) (len : LengthImage a) (rest : Children RAMMachine)
    (start : Live l a s 522 q) (budget : BudgetReg a.b s q)
    (go : emitCrypto a.b q = true) (sent : q.sent = a.b.cryptoSent) :
    ∃ t, Route engine .linuxRV a.b (varintChildren a z (lengthChildren a rest))
      (headerTrace rest.Log a q) s t ∧ BeforePayload l a t q := by
  obtain ⟨u,first,offset⟩ := throughOffset e z (lengthChildren a rest) start budget go sent
  obtain ⟨v,second,out⟩ := throughLength e len rest offset
  have only : OnlyCalls (fun k => k = .length) (lengthTrace rest.Log a) := by
    unfold lengthTrace
    refine OnlyCalls.append (OnlyCalls.steps _ _) (OnlyCalls.append (OnlyCalls.steps _ _) ?_)
    intro k x hit
    simp at hit
    exact hit.1
  have step := second.liftCalls (d := varintChildren a z (lengthChildren a rest)) Sum.inr only
    (by rintro k rfl s t;exact Iff.rfl) (by rintro k rfl s t x h;exact h)
  obtain ⟨t,transfer,h,dst,wrote⟩ := writePair e out go
  have fit : a.b.start + offsetEnd a.b q + 2 ≤ 1184 :=
    Nat.le_trans (Nat.le_add_right _ _) (pairRoom go)
  obtain ⟨m,bank,view⟩ := out.state
  have kept : Installed .linuxRV a.b m (bytes a v) (cryptoSlots a q) := bank.drop.drop
  have enough : a.b.start + (offsetState a.b q).app.wire.length + (lengthBytes a.b q).length ≤ 1184 := by
    rw [offsetLength,lengthBytes_eq];exact fit
  exact ⟨t,.append (.append first step) (.block transfer (pairScope e fit)),h,dst,
    kept.extendView e.geometry view enough (by rw [offsetLength];exact wrote)⟩

theorem headerTraceEqual {q' : Quic.FramesOut.State} (same : Same q q') {d : Invocation}
    (buffers : a.b = d.b) (calls : a.calls = d.calls) (α : Type) :
    headerTrace α a q = headerTrace α d q' := by
  unfold headerTrace offsetTrace offsetEnd lengthTrace minLog
  simp only [buffers,calls,same.app.length,takeAllEq d.b same]

theorem headerCost {α : Type} (charge : α → Nat) (a : Invocation) (q : Quic.FramesOut.State) :
    cost (varintCharge (lengthCharge .linuxRV charge)) (headerTrace α a q) ≤ 178 := by
  have first := offsetCost (lengthCharge .linuxRV charge) a q
  have len : cost (varintCharge (lengthCharge .linuxRV charge))
      ((lengthTrace α a).map (relabel (Sum.inr (α := PutLog)))) ≤ 20 := by
    exact Nat.le_of_ble_eq_true rfl
  have pair : (pairLog a.b (offsetEnd a.b q)).length ≤ 6 := Nat.le_of_ble_eq_true rfl
  simp only [headerTrace,costAppend,costSteps]
  omega

end Quic.FramesOut.RISCV64
