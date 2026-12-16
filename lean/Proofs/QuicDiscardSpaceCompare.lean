import Expected.QuicDiscardSpacePublic
import Proofs.QuicDiscardSpaceTimerInputs
import Proofs.QuicDiscardSpaceTransition

namespace Quic.DiscardSpace.Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (inputsAt)
open Quic.SetLossTimer (spaceBase spaceLossOffset spaceFlightOffset spaceSentOffset)
open Quic.DropSpaceRecords (Request readWord decode)
set_option maxHeartbeats 450000
set_option maxRecDepth 18000

variable {q q' : Request} {m n x y : Bytes}

theorem TimerBytes.comparison (h : TimerBytes q x m) : TimerAgrees q x m := by
  refine ⟨StreamDropRx.readLE_agree (fun j hj => h _ (.inl (by omega))),?_⟩
  intro i hi
  have fit := public_slot_bounds hi
  exact StreamDropRx.readLE_agree (fun j hj => h _ (.inr (by omega)))

theorem TimerAgrees.transfer (same : TimerAgrees q m n) (eq : q = q')
    (left : TimerBytes q x m) (right : TimerBytes q' y n) : TimerAgrees q x y := by
  subst q'
  exact ⟨left.comparison.clock.trans (same.clock.trans right.comparison.clock.symm),
    fun i hi => (left.comparison.fields i hi).trans
      ((same.fields i hi).trans (right.comparison.fields i hi).symm)⟩

theorem TimerAgrees.config (same : TimerAgrees q m n)
    (room : q.connection + 2520 ≤ 2^64) :
    timerInput m q.connection = timerInput n q.connection := by
  apply match_public
  · exact congrArg (BitVec.ofNat 64) same.clock
  intro i hi
  have bound := public_slot_bounds hi
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact congrArg (BitVec.ofNat 64) (same.fields i hi)

variable {p r : Buffers} {a : Input m p} {b : Input n r}

theorem Agrees.conn (same : Agrees a b) : ptrConn m p = ptrConn n r := by
  have index : connIndex m p = connIndex n r := by
    have he := congrArg DropSpaceRecords.Request.connection same.request
    simp only [decode] at he
    unfold connIndex
    exact he
  have word := BitVec.eq_of_toNat_eq ((conn_nat m p).trans (index.trans (conn_nat n r).symm))
  unfold ptrConn
  rw [word,same.buffers]

theorem Agrees.space (same : Agrees a b) : spaceWord m p = spaceWord n r := by
  have index : spaceIndex m p = spaceIndex n r := by
    have he := congrArg DropSpaceRecords.Request.space same.request
    simp only [decode] at he
    unfold spaceIndex
    exact he
  exact BitVec.eq_of_toNat_eq ((space_nat m p).trans (index.trans (space_nat n r).symm))

end Quic.DiscardSpace.Registered
