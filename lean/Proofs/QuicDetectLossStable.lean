import Proofs.QuicDetectLossRetain
import Proofs.QuicDetectLossPrefix

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

set_option maxHeartbeats 500000
set_option maxRecDepth 24000
open Quic.HeapAlloc (readLE heapOffsetField)
open Quic.RecordGone (putWord Same)

variable {p : Buffers} {mem m u : Bytes} {n j : Nat}

def Keep (a : Input mem p) (i : Nat) :=
  Retained a.c (heapBase (stateBytes mem p)) (timerOffset a.c a.x) i ∧
    (i < timerOffset a.c a.x ∨ timerOffset a.c a.x+8 ≤ i)

def Unvisited (a : Input mem p) (n i : Nat) :=
  ∀ k < n, ∀ slot, a.x.occupied[k]? = some slot →
    i < slot.offset+16 ∨ slot.offset+24 ≤ i

def Stable (a : Input mem p) (n : Nat) (u : Bytes) :=
  ∀ i < p.extent, Keep a i → Unvisited a n i → u i = stateBytes mem p i

theorem early_bytes (a : Input mem p) (valid : a.x.space ≤ 2)
    (i : Nat) (lo : i < a.c+2520) : Unvisited a n i := by
  intro k _ slot atSlot
  have later := a.later valid atSlot
  omega

theorem Stable.heap {a : Input mem p} (h : Stable a n m) (valid : a.x.space ≤ 2) :
    heapBase m = heapBase (stateBytes mem p) := by
  have start := a.afterHeader
  have room := a.full.2
  have limits := timer_bounds a.c a.x
  apply StreamDropRx.readLE_agree
  intro i hi
  unfold heapOffsetField
  exact h _ (by omega) ⟨.inl (by omega),.inl (by omega)⟩ (early_bytes a valid _ (by omega))

theorem Progress.stable {a : Input mem p}
    (h : Progress p.extent a.c a.x (stateBytes mem p) n m) (valid : a.x.space ≤ 2) :
    Stable a n m := by
  induction h with
  | reset effect =>
    intro j hj keep _
    rw [effect j hj,putWord]
    exact dif_neg (by have sep := keep.2;omega)
  | @keep k before slot out prev atSlot _ effect ih =>
    intro j hj keep free
    have old : Unvisited a k j := fun i hi => free i (by omega)
    rw [effect j hj,putWord]
    exact (dif_neg (by have sep := keep.2;omega)).trans (ih j hj keep old)
  | @remove k before slot arg out prev atSlot lost req effect ih =>
    intro j hj keep free
    have handler := a.handler valid prev atSlot lost
    have old : Unvisited a k j := fun i hi => free i (by omega)
    exact (handler.retained a.afterHeader a.full.2 a.fits (a.later valid atSlot)
      (ih.heap valid) req effect hj keep.1 (free k (by omega) slot atSlot)).trans (ih j hj keep old)

theorem deadline_fits (x : Expected.Input) (i : Nat) : deadline x i < 2^64 := by
  unfold deadline encodeLossTime
  split <;> unfold timerNone <;> omega

theorem written_timer (m : Bytes) (off : Nat) (v : Nat) (fit : v < 2^64) :
    (readWord (putWord m off v) off).toNat = v := by
  have eq : putWord m off v = StreamLost.writeWord m off (BitVec.ofNat 64 v) := by
    rw [RecordGone.Registered.sameWrite,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  rw [eq,StreamAdvance.wordNat]
  have r := StreamDropRx.read_write_eq m ⟨off,8,(BitVec.ofNat 64 v).toNat⟩
  refine r.trans ?_
  change (BitVec.ofNat 64 v).toNat % 2^64 = v
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt fit]

theorem Progress.timer {a : Input mem p}
    (h : Progress p.extent a.c a.x (stateBytes mem p) n m) (valid : a.x.space ≤ 2) :
    (readWord m (timerOffset a.c a.x)).toNat = deadline a.x n := by
  have fit := (a.spaceField 56 (by decide) (by decide)).fit
  have room : timerOffset a.c a.x + 8 ≤ p.extent := fit
  induction h with
  | reset effect =>
    rw [View.word (p := p) effect room, written_timer _ _ _ (by decide),deadline,(prefix_zero _).1]
    rfl
  | keep _ _ _ effect _ =>
    rw [View.word (p := p) effect room,written_timer _ _ _ (deadline_fits _ _)]
  | @remove k before slot arg out prev atSlot lost req effect ih =>
    have handler := a.handler valid prev atSlot lost
    have later := a.later valid atSlot
    have old : readWord out (timerOffset a.c a.x) = readWord before (timerOffset a.c a.x) := by
      apply BitVec.eq_of_toNat_eq
      rw [StreamAdvance.wordNat,StreamAdvance.wordNat]
      apply StreamDropRx.readLE_agree
      intro i hi
      have limits := timer_bounds a.c a.x
      exact handler.retained (x := a.x) a.afterHeader a.full.2 a.fits later
        ((Progress.stable (a := a) prev valid).heap valid) req effect (by omega)
        (.inr (.inr (.inr (.inl ⟨by omega,by omega⟩)))) (by omega)
    rw [old,ih]
    cases live : slot.live with
    | none => simp [retireSlot,live] at lost
    | some packet =>
      have removed : clearSlot a.x packet = true := by simpa [retireSlot,live] using lost
      rw [deadline,deadline,(prefix_lost a.x k slot packet atSlot live removed).2.1]

theorem start_scan {a : Input mem p}
    (h : View p m (cleared (stateBytes mem p) a.c a.x)) :
    Progress p.extent a.c a.x (stateBytes mem p) 0 m := by
  rw [cleared_effect] at h
  exact .reset h

end Quic.DetectLoss.Registered
