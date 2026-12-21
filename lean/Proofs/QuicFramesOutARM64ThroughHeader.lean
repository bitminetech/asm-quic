import Proofs.QuicFramesOutARM64WritePair
import Proofs.QuicFramesOutCryptoPlan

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
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


def payloadStart (b : Buffers) (q : Quic.FramesOut.State) := offsetEnd b q + 2

def headerState (b : Buffers) (q : Quic.FramesOut.State) :=
  extend (offsetState b q) (lengthBytes b q)

theorem headerLength (b : Buffers) (q : Quic.FramesOut.State) :
    (headerState b q).app.wire.length = payloadStart b q := by
  simp only [headerState,extend,List.length_append,offsetLength,lengthBytes_eq,payloadStart]
  rfl

structure BeforePayload (a : Invocation os) (t : Arm64.State) (q : Quic.FramesOut.State) : Prop where
  active : Active a t 796 (sizeCursor a.b q)
  dst : reg t 0 = (a.b.atByte (payloadStart a.b q))
  state : ∃ m, Installed os.profile a.b m (bytes t.mem) (cryptoSlots a q) ∧
    DataView os.profile a.b (bytes a.initial.mem) m (headerState a.b q)

noncomputable def headerTrace (α : Type) (a : Invocation os) (q : Quic.FramesOut.State) :=
  (offsetTrace (Sum Quic.Put24.Contract.Public α) a q ++
    (lengthTrace α a).map (relabel (Sum.inr (α := PutLog)))) ++
    (pairLog os.profile a.b (offsetEnd a.b q)).map Observation.step

theorem throughHeader (e : Loaded l a) (z : PutImage a) (len : LengthImage a) (rest : Children Arm64.State)
    (start : Live a s 632 q) (budget : BudgetReg a.b s q)
    (go : emitCrypto a.b q = true) (sent : q.sent = a.b.cryptoSent) :
    ∃ t, Route engine os.profile a.b (varintChildren a (lengthChildren a rest))
      (headerTrace rest.Log a q) s t ∧ BeforePayload a t q := by
  obtain ⟨u,first,offset⟩ := throughOffset e z (lengthChildren a rest) start budget go sent
  obtain ⟨v,second,out⟩ := throughLength e len rest offset
  have only : OnlyCalls (fun k => k = .length) (lengthTrace rest.Log a) := by
    unfold lengthTrace
    refine OnlyCalls.append (OnlyCalls.steps _ _) (OnlyCalls.append (OnlyCalls.steps _ _) ?_)
    intro k x hit
    simp at hit
    exact hit.1
  have step := second.liftCalls (d := varintChildren a (lengthChildren a rest)) Sum.inr only
    (by rintro k rfl s t;exact Iff.rfl) (by rintro k rfl s t x h;exact h)
  obtain ⟨t,transfer,h,dst,wrote⟩ := writePair e out go
  have fit : a.b.start + offsetEnd a.b q + 2 ≤ 1184 :=
    Nat.le_trans (Nat.le_add_right _ _) (pairRoom go)
  obtain ⟨m,bank,view⟩ := out.state
  have kept : Installed os.profile a.b m (bytes v.mem) (cryptoSlots a q) := bank.drop.drop
  have enough : a.b.start + (offsetState a.b q).app.wire.length + (lengthBytes a.b q).length ≤ 1184 := by
    rw [offsetLength,lengthBytes_eq];exact fit
  exact ⟨t,.append (.append first step) (.block transfer (pairScope e fit)),h,dst,
    kept.extendView e.geometry view enough (by rw [offsetLength];exact wrote)⟩

theorem headerTraceEqual {q' : Quic.FramesOut.State} (same : Same q q') {d : Invocation os}
    (buffers : a.b = d.b) (calls : a.calls = d.calls) (α : Type) :
    headerTrace α a q = headerTrace α d q' := by
  unfold headerTrace offsetTrace offsetEnd lengthTrace minLog
  rw [buffers,calls,same.app.length]

theorem headerCost {α : Type} (charge : α → Nat) (a : Invocation os) (q : Quic.FramesOut.State) :
    cost (varintCharge (lengthCharge os.profile charge)) (headerTrace α a q) ≤ 178 := by
  have first := offsetCost (lengthCharge os.profile charge) a q
  have len : cost (varintCharge (lengthCharge os.profile charge))
      ((lengthTrace α a).map (relabel (Sum.inr (α := PutLog)))) ≤ 20 := by
    cases os <;> exact Nat.le_of_ble_eq_true rfl
  have pair : (pairLog os.profile a.b (offsetEnd a.b q)).length ≤ 6 := Nat.le_of_ble_eq_true rfl
  simp only [headerTrace,costAppend,costSteps]
  omega

end Quic.FramesOut.ARM64
