import Proofs.QuicStreamLostMemory

namespace Quic.StreamLoss.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.CrxTouches.Registered (Obs)
open Quic.RangesAdd (ByteMemory active wellFormed)
open Quic.RangesRemove (count)
open Quic.StreamLost (Request stateAt requestAt lostRange retryFin update insert)
open Quic.StreamLost.Linked
open Quic.SetLossTimer.RFC9002 (First)
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

open Quic.HeapAlloc (Bytes readLE)
open Quic.HistoryReserve.Registered (put putRead putApart readAgree)
open Quic.RangesAdd (readWord)
variable {p : Profile} {d : Data p} {m : Bytes} {saved : Nat → Address} {n : Nat}

def Data.marked (d : Data p) := StreamLost.mark d.m d.b.state.toNat d.s d.q
def Data.start (d : Data p) := (lostRange d.s d.q).incoming.start
def Data.cursor (d : Data p) (i : Nat) := slot d.b p (argumentOffset p+i)
def Data.pack (d : Data p) (m : Bytes) :=
  put (put (put m (d.cursor 0) d.start.toNat) (d.cursor 8) d.q.stop.toNat) (d.cursor 16) 4

theorem Data.skip (no : d.key.needed = false) : d.output = d.marked := by
  have h : insert d.s d.q = false := no
  simp only [Data.output,update,h,Bool.false_eq_true,if_false,marked]

theorem Data.reset (yes : d.key.reset = true) : d.output = d.m := by
  have r : d.s.reset = true := yes
  simp [Data.output,update,StreamLost.insert,r,StreamLost.mark,retryFin]

theorem Data.cursorFits (d : Data p) {i : Nat} (hi : i ≤ 16) : (d.cursor i).toNat+8 ≤ 2^64 := by
  rw [cursor,d.argNat hi]
  have h := d.argBounds.2.1
  omega

theorem Data.packet (d : Data p) (m : Bytes) :
    RangesAdd.requestAt (d.pack m) (d.b.arg p).toNat = lostRange d.s d.q := by
  have lo : (d.cursor 0).toNat = (d.b.arg p).toNat := d.argNat (i := 0) (by decide)
  have mid : (d.cursor 8).toNat = (d.b.arg p).toNat + 8 := d.argNat (by decide)
  have hi : (d.cursor 16).toNat = (d.b.arg p).toNat + 16 := d.argNat (by decide)
  have left : readLE (d.pack m) (d.b.arg p).toNat 8 = d.start.toNat := by
    rw [← lo,pack,putApart (by omega),putApart (by omega),putRead d.start.isLt]
  have right : readLE (d.pack m) ((d.b.arg p).toNat+8) 8 = d.q.stop.toNat := by
    rw [← mid,pack,putApart (by omega),putRead d.q.stop.isLt]
  have cap : readLE (d.pack m) ((d.b.arg p).toNat+16) 8 = 4 := by
    rw [← hi,pack,putRead (by decide : 4 < 2^64)]
  change RangesAdd.Request.mk ⟨BitVec.ofNat 64 (readLE _ _ 8),BitVec.ofNat 64 (readLE _ _ 8)⟩
    (BitVec.ofNat 64 (readLE _ _ 8)).toNat = _
  rw [left,right,cap,BitVec.ofNat_toNat,BitVec.ofNat_toNat]
  rfl

theorem MemoryView.pack (h : MemoryView d saved d.marked n m) :
    MemoryView d saved d.marked n (d.pack m) :=
  ((h.argument (j := 0) (by decide)).argument (j := 8) (by decide)).argument (j := 16) (by decide)

variable {f : RangesAdd.Registered.Model p} {a : f.Entry} {es : List Obs} {t : f.State}

theorem ChildResult.fetches (r : ChildResult d f a es t)
    (layout : f.layout d.childLoad a = d.b.child p)
    (size : f.image.length = calleeSize p)
    (kind : ∀ o ∈ es, o.fetch.kind = .fetch) :
    ∀ o ∈ es, (d.b.callee p).Contains o.fetch.address := by
  intro o ho
  obtain ⟨pos,allowed⟩ := (r.scope o ho).1
  rw [kind o ho,layout] at allowed
  change Quic.CrxTouches.Registered.Fits ⟨d.b.target,f.image.length⟩ o.fetch at allowed
  rw [size] at allowed
  exact ⟨allowed.1,Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) allowed.2⟩

theorem ChildResult.restore (r : ChildResult d f a es t)
    (child : Quic.Baseline.Equal (RangesAdd.Registered.requirements f))
    (layout : f.layout d.childLoad a = d.b.child p)
    (args : RangesAdd.requestAt (f.before a) (d.b.arg p).toNat = lostRange d.s d.q)
    (before : MemoryView d saved d.marked n (f.before a)) :
    MemoryView d saved d.output n (f.after a t) := by
  have same := child.memoryBounds.2 _ _ _ _ r.entered r.run r.done
  dsimp only at same
  rw [layout] at same
  simp only [d.childBytes args] at same
  change ∀ i, i < (d.b.state+128).toNat ∨ (d.b.state+128).toNat+72 ≤ i →
    f.after a t i = f.before a i at same
  rw [d.listBase] at same
  refine ⟨before.bound,r.output,?_,?_⟩
  · intro v out
    change ¬ (d.b.state.toNat ≤ v.toNat ∧ v.toNat < d.b.state.toNat+352) at out
    have h : d.output v.toNat = d.marked v.toNat := by
      unfold Data.output update
      split
      · have sound := RangesAdd.plan_sound d.key.entries d.key.range
        change (match (RangesAdd.plan d.key.entries d.key.range).2 with
          | none => _
          | some op => op.byteAfter _ _ _) _ = _
        generalize RangesAdd.plan d.key.entries d.key.range = plan at sound ⊢
        obtain ⟨_,op⟩ := plan
        cases op with
        | none => rfl
        | some op =>
          obtain ⟨_,_,_,_,fits,small⟩ := sound
          have len : d.key.entries.length = count d.m (d.b.state.toNat+128) := RangesAdd.active_length _ _
          rw [len] at small
          exact RangesAdd.splice_preserves_outside op _ _ _ 4 _ d.small small fits
            (by unfold RangesRemove.listSize;omega)
      · rfl
    exact h.trans (before.clean v out)
  · intro j hj
    rw [← before.stack j hj]
    apply readAgree
    intro i hi
    apply same
    have limit := (saveBound (Nat.lt_of_lt_of_le hj before.bound)).1
    have atSlot := d.stackBase
    have sep := d.separate
    rw [savedAt,slotNat d (by have := (saveBound (Nat.lt_of_lt_of_le hj before.bound)).2;omega)]
    simp only [Buffers.frame] at atSlot sep
    omega

end Quic.StreamLoss.Registered
