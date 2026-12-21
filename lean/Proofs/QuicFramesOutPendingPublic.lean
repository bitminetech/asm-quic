import Proofs.QuicFramesOutPendingReads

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



set_option maxHeartbeats 500000

private theorem queryLow (m : Byte) (a : Address) :
    (read64 m a).truncate 8 = m a := by
  simp only [read64, show List.range 8 = [0,1,2,3,4,5,6,7] by decide, List.foldl_cons,
    List.foldl_nil, Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  rw [BitVec.truncate]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [BitVec.zeroExtend, BitVec.getLsbD_shiftLeft]


variable {mem : Byte}

def readPendingSlot (mem : Byte) (ptr : Address) : PublicSlot :=
  ⟨read64 mem (ptr+24),read64 mem (ptr+32),read64 mem (ptr+48),mem (ptr+128),
   read64 mem (ptr+104),read64 mem (ptr+96),read64 mem (ptr+120)⟩

theorem PendingReads.slotKey (same : PendingReads b w mem) (g : Geometry p b)
    (x : Slot) (hx : x ∈ b.slots) :
    readPendingSlot mem (b.stream x.index) = pendingSlot b w x := by
  unfold readPendingSlot pendingSlot
  rw [← queryLow mem (b.stream x.index + 128)]
  rw [show read64 mem (b.stream x.index + 24) = w (b.stream x.index + 24) from
    same.slot g hx (d := 24) (by decide)]
  rw [show read64 mem (b.stream x.index + 32) = w (b.stream x.index + 32) from
    same.slot g hx (d := 32) (by decide)]
  rw [show read64 mem (b.stream x.index + 48) = w (b.stream x.index + 48) from
    same.slot g hx (d := 48) (by decide)]
  rw [show read64 mem (b.stream x.index + 96) = w (b.stream x.index + 96) from
    same.slot g hx (d := 96) (by decide)]
  rw [show read64 mem (b.stream x.index + 104) = w (b.stream x.index + 104) from
    same.slot g hx (d := 104) (by decide)]
  rw [show read64 mem (b.stream x.index + 120) = w (b.stream x.index + 120) from
    same.slot g hx (d := 120) (by decide)]
  rw [show read64 mem (b.stream x.index + 128) = w (b.stream x.index + 128) from
    same.slot g hx (d := 128) (by decide)]

def readPendingConn (mem : Byte) (c : Address) : PublicConnection :=
  ⟨read64 mem (c+8),read64 mem (c+1336),read64 mem (c+72),read64 mem (c+224),
   read64 mem (c+2120),read64 mem (c+2112)⟩

theorem PendingReads.connKey (same : PendingReads b w mem) (g : Geometry p b)
    (h : Inputs b w) : readPendingConn mem b.connection = pendingConn b := by
  unfold readPendingConn pendingConn
  rw [show read64 mem (b.connection + 8) = w (b.connection + 8) from
    same.conn g (d := 8) (by decide)]
  rw [show read64 mem (b.connection + 1336) = w (b.connection + 1336) from
    same.conn g (d := 1336) (by decide)]
  rw [show read64 mem (b.connection + 72) = w (b.connection + 72) from
    same.conn g (d := 72) (by decide)]
  rw [show read64 mem (b.connection + 224) = w (b.connection + 224) from
    same.conn g (d := 224) (by decide)]
  rw [show read64 mem (b.connection + 2120) = w (b.connection + 2120) from
    same.conn g (d := 2120) (by decide)]
  rw [show read64 mem (b.connection + 2112) = w (b.connection + 2112) from
    same.conn g (d := 2112) (by decide)]
  rw [h.phase,h.app,h.controls,h.retire,← h.charged,← h.limit,
    BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem PendingReads.key (same : PendingReads b w mem) (g : Geometry p b)
    (h : Inputs b w) (args : read64 mem (scratchAt p b 0) = BitVec.ofNat 64 b.connOffset ∧
      read64 mem (scratchAt p b 8) = 0) (r : Address) :
    publicInputs (b.child .pending) r (childSP p b) (pendingArgs p b) mem
      (b.slots.map pendingIndex) = pendingKey p b r w := by
  let c := b.arena + read64 mem (scratchAt p b 0)
  let table := b.arena + read64 mem (b.arena+928)
  have conn : c = b.connection := congrArg (b.arena + ·) args.1
  change Public.mk _ _ _ _ (read64 mem (scratchAt p b 0)) (read64 mem (scratchAt p b 8))
    (read64 mem (b.arena+928)) (read64 mem (c+2184)) (readPendingConn mem c)
    (b.slots.map pendingIndex) ((b.slots.map pendingIndex).map
      (fun i => readPendingSlot mem (slotAddress table i))) = _
  have first : read64 mem (b.connection+2184) = head b.slots :=
    (same.conn g (d := 2184) (by decide)).trans h.first
  unfold table
  rw [conn,first,same.connKey g h,args.1,args.2,same.table g h,List.map_map]
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [Function.comp_apply,pendingPtr]
  exact same.slotKey g x hx

end Quic.FramesOut.Registered
