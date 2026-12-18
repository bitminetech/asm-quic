import Proofs.QuicOnResetStreamDelivery

namespace Quic.OnResetStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved subvalid submem)
open Quic.HeapFree.Registered (inside)
open Quic.PeerStream.Registered (Agree)
open Quic.RxLimits (address)

set_option maxRecDepth 25000
set_option maxHeartbeats 2500000

variable {p : Profile} {b : Buffers} {m mem : Bytes} {x v : Address}
variable (r : Resources b m)

def totalAddress := address (connection r) 2144
def codeWord := BitVec.ofNat 64 r.errorCode.val
def sizeWord := BitVec.ofNat 64 r.size.val
def deliveredWord := BitVec.ofNat 64 (delivered r)
def priorTotal := BitVec.ofNat 64 (total r)
def newTotal := priorTotal r + (sizeWord r - deliveredWord r)
def notify := resetFlags (flags r)

def withCode (mem : Bytes) := written mem (location r 56) (codeWord r)
def withTotal (mem : Bytes) := written (withCode r mem) (totalAddress r) (newTotal r)
def withSize (mem : Bytes) := written (withTotal r mem) (location r 312) (sizeWord r)
def updated (mem : Bytes) := written (withSize r mem) (location r 48) (notify r)

theorem codeNat : (codeWord r).toNat = r.errorCode.val := by
  rw [codeWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (errorCode_lt r)]

theorem totalNat (o : Owned r) (nz : (resolved r).offset ≠ 0)
    (ok : (creditResult r).decision = .accepted) :
    (newTotal r).toNat = total r + (r.size.val - delivered r) := by
  obtain ⟨le,fit⟩ := deliveryBounds r o nz ok
  have h : (deliveredWord r).toNat = delivered r := readNat _ _
  have ht : (priorTotal r).toNat = total r := readNat _ _
  have hs : (sizeWord r).toNat = r.size.val := sizeNat r
  rw [newTotal,BitVec.toNat_add,BitVec.toNat_sub_of_le (by change (deliveredWord r).toNat ≤ (sizeWord r).toNat; rw [h,hs]; exact le),
    h,hs,ht,Nat.mod_eq_of_lt fit]

theorem readModel {k : Nat} {model : Bytes} (hit : inside b.arena v 8)
    (pos : v.toNat = b.state.toNat + k)
    (same : Agree b.extent (view mem b.state) model) :
    wordAt mem v = BitVec.ofNat 64 (readLE model k 8) := by
  simp only [inside,Buffers.arena,pos] at hit
  unfold wordAt
  rw [pos,← same.read (k := k) (w := 8) (by omega)]
  apply congrArg (BitVec.ofNat 64)
  unfold readLE view
  simp only [Nat.add_assoc]

variable (g : Geometry p b) (nz : (resolved r).offset ≠ 0)
include g nz

theorem deliveredCell : LimitCell b.arena (location r 312) :=
  limitCell g.state (slotIn r g nz) (limitGeometry r g nz).streamAligned
    312 (by decide) (by decide)

theorem totalCell : LimitCell b.arena (totalAddress r) :=
  limitCell g.state (connIn r g nz) (limitGeometry r g nz).connectionAligned
    2144 (by decide) (by decide)

theorem deliveredPos : (location r 312).toNat = b.state.toNat + ((resolved r).offset + 312) :=
  slotPos r g nz _ (by decide)

theorem totalPos : (totalAddress r).toNat = b.state.toNat + (conn r + 2144) :=
  connPos r g nz _ (by decide)

omit g nz in
theorem acceptedArena (ok : (creditResult r).decision = .accepted)
    (checked : CheckedLimits r mem) : Agree b.extent (view mem b.state) (creditArena r) := by
  have h := checked.arena
  rw [afterLimits,if_pos ok] at h
  exact h

theorem deliveryRead (same : Agree b.extent (view mem b.state) (creditArena r)) :
    wordAt (withCode r mem) (location r 312) = deliveredWord r := by
  have h := (field r g nz 56 (by decide) (by decide)).pos
  rw [withCode,wordPreserved _ _ _ _ (.inl (by rw [h,deliveredPos r g nz]; omega))]
  exact readModel (b := b) (deliveredCell r g nz).hit (deliveredPos r g nz) same

theorem totalRead (same : Agree b.extent (view mem b.state) (creditArena r)) :
    wordAt (withCode r mem) (totalAddress r) = priorTotal r := by
  have h := (field r g nz 56 (by decide) (by decide)).pos
  have sep := (connectionBounds r nz).1
  rw [withCode,wordPreserved _ _ _ _ (.inr (by rw [h,totalPos r g nz]; omega))]
  exact readModel (b := b) (totalCell r g nz).hit (totalPos r g nz) same

omit g in
theorem flagValue :
    BitVec.ofNat 64 (readLE (creditArena r) (StreamDrop.flagsField (resolved r).offset) 8) = flags r := by
  have sep := (connectionBounds r nz).1
  unfold StreamDrop.flagsField
  rw [creditPreserves r _ (by omega)]
  rfl

theorem flagsRead (same : Agree b.extent (view mem b.state) (creditArena r)) :
    wordAt (withSize r mem) (location r 48) = flags r := by
  have f := field r g nz 48 (by decide) (by decide)
  have h := (field r g nz 56 (by decide) (by decide)).pos
  have sep := (connectionBounds r nz).1
  rw [withSize,withTotal,withCode,
    wordPreserved _ _ _ _ (.inr (by rw [deliveredPos r g nz,f.pos]; omega)),
    wordPreserved _ _ _ _ (.inl (by rw [totalPos r g nz,f.pos]; omega)),
    wordPreserved _ _ _ _ (.inr (by rw [h,f.pos]; omega))]
  exact (readModel (b := b) f.scope f.pos same).trans (flagValue r nz)

end Quic.OnResetStream.Registered
