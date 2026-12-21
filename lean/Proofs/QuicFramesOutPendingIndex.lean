import Proofs.QuicFramesOutApplication
import Proofs.QuicFramesOutAckPlan
import Proofs.QuicFramesOutNested
import Expected.QuicAppPendingBaseline

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)
open Quic.AppFrames.Registered (Slot SlotWords Updated)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)} {n : Nat}

open Quic.Expected.AppPending.Baseline (Public PublicSlot PublicConnection Arguments publicInputs)
open Quic.Expected.AppPending (read64 slotAddress)
open Quic.AppFrames.Registered (head entry)
variable {w : Word} {r : Address}


set_option maxHeartbeats 3500000

def pendingArgs (p : Profile) (b : Buffers) : Arguments :=
  ⟨b.arena,b.q.arena,scratchAt p b 0,scratchAt p b 8,scratchAt p b 16⟩

def pendingConn (b : Buffers) : PublicConnection :=
  ⟨b.phase.toBitVec,b.appKeys.toBitVec,b.flags.toBitVec,
    if b.pending then b.q.sequence.toBitVec else 0xffffffffffffffff,
    BitVec.ofNat 64 b.sent,BitVec.ofNat 64 b.q.connMax⟩

def pendingIndex (x : Slot) := BitVec.ofNat 64 x.index.toNat

def pendingSlot (b : Buffers) (w : Word) (x : Slot) : PublicSlot :=
  let ptr := b.stream x.index
  ⟨w (ptr+24),w (ptr+32),w (ptr+48),(w (ptr+128)).setWidth 8,
    w (ptr+104),w (ptr+96),w (ptr+120)⟩

def pendingKey (p : Profile) (b : Buffers) (r : Address) (w : Word) : Public :=
  ⟨b.child .pending,r,childSP p b,pendingArgs p b,BitVec.ofNat 64 b.connOffset,0,
    BitVec.ofNat 64 b.table,head b.slots,pendingConn b,b.slots.map pendingIndex,
    b.slots.map (pendingSlot b w)⟩

theorem pendingPtr (b : Buffers) (x : Slot) :
    slotAddress (b.arena + BitVec.ofNat 64 b.table) (pendingIndex x) = b.stream x.index := by
  unfold slotAddress pendingIndex Buffers.stream Buffers.streamOffset
  rw [BitVec.add_assoc,BitVec.ofNat_add,BitVec.ofNat_mul]
  rfl

theorem pendingIndex_nat (x : Slot) : (pendingIndex x).toNat = x.index.toNat := by
  have := UInt32.toNat_lt x.index
  rw [pendingIndex,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem pendingIndex_ne (x : Slot) : pendingIndex x ≠ Reference.AppPending.noSlot := by
  intro eq
  have hi := UInt32.toNat_lt x.index
  have h := pendingIndex_nat x
  rw [eq] at h
  change 18446744073709551615 = _ at h
  omega

end Quic.FramesOut.Registered
