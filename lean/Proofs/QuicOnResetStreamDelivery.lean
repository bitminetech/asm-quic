import Proofs.QuicOnResetStreamAccounting

namespace Quic.OnResetStream.Registered

open Quic.HeapAlloc Quic.Baseline
open Quic.RxLimits (ReceiveState Request)
open Quic.StreamDrop (write_other)
open Quic.HeapFree (WriteApart)

set_option maxHeartbeats 1800000
variable {b : Buffers} {m : Bytes} (r : Resources b m)

theorem credit_zero :
    creditError r = 0#64 ↔ (creditResult r).decision = .accepted := by
  unfold creditError
  cases (creditResult r).decision <;> decide

theorem finalBound (s : ReceiveState) (req : Request) (fin : req.declaresFinal ≠ 0)
    (ok : (RxLimits.reference s req).decision = .accepted) :
    s.streamSeen.toNat ≤ req.endOffset.toNat ∧
    s.connectionSeen.toNat + (req.endOffset.toNat - s.streamSeen.toNat) < 2^64 := by
  unfold RxLimits.reference at ok
  dsimp only at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  · rename_i final
    have le : s.streamSeen.toNat ≤ req.endOffset.toNat :=
      Nat.le_of_not_lt (fun lt => final (.inr ⟨fin,lt⟩))
    split at ok
    · contradiction
    · rename_i flow
      have bound := s.connectionMax.isLt
      have seen := s.connectionSeen.isLt
      rw [Nat.max_eq_left le] at flow
      exact ⟨le,by omega⟩

theorem readNat (mem : Bytes) (i : Nat) :
    (BitVec.ofNat 64 (readLE mem i 8)).toNat = readLE mem i 8 := by
  have bound : readLE mem i 8 < 2^64 := DropSpaceRecords.readBound mem i
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]

theorem sizeNat : (BitVec.ofNat 64 r.size.val).toNat = r.size.val := by
  have := r.size.isLt
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

def creditArena := credited (resolved r) (conn r) r.size

theorem creditPreserves (v : Nat)
    (away : (v+8 ≤ (resolved r).offset + 320 ∨ (resolved r).offset + 336 ≤ v) ∧
      (v+8 ≤ conn r + 2136 ∨ conn r + 2144 ≤ v)) :
    readLE (creditArena r) v 8 = readLE (resolved r).arena v 8 := by
  unfold creditArena credited
  dsimp only
  refine (write_other _ _ _ _ ?_).trans ((write_other _ _ _ _ ?_).trans (write_other _ _ _ _ ?_))
  all_goals
    simp only [WriteApart,RxLimits.streamFinalOffset,RxLimits.streamSeenOffset,
      RxLimits.connectionSeenOffset]
    omega

def delivered := readLE (creditArena r) ((resolved r).offset+312) 8
def total := readLE (creditArena r) (conn r+2144) 8

theorem deliveryBounds (o : Owned r) (nz : (resolved r).offset ≠ 0)
    (ok : (creditResult r).decision = .accepted) :
    delivered r ≤ r.size.val ∧ total r + (r.size.val - delivered r) < 2^64 := by
  obtain ⟨_,_,ready⟩ := o.resolve
  have account := (ready nz).2.2
  unfold accounted at account
  obtain ⟨order,room⟩ := finalBound
    (credit (resolved r).arena (conn r) (resolved r).offset)
    (declaration r.size) (by change (1 : BitVec 64) ≠ 0; decide) ok
  simp only [credit,declaration,RxLimits.streamSeenOffset,RxLimits.connectionSeenOffset,
    readNat,sizeNat] at order room
  have sep := (connectionBounds r nz).1
  unfold delivered total
  rw [creditPreserves r _ (by omega),creditPreserves r _ (by omega)]
  omega

end Quic.OnResetStream.Registered
