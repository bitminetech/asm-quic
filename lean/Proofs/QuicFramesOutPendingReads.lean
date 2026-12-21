import Proofs.QuicFramesOutPendingIndex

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



set_option maxHeartbeats 2000000

structure PendingReads (b : Buffers) (w : Word) (mem : Byte) : Prop where
  same : ∀ v, inside b.state v 8 → read64 mem v = w v

variable {mem : Byte}

theorem Installed.pendingReads (bank : Installed p b m t slots) (g : Geometry p b)
    (old : Views w m) (cur : Views (read64 mem) t) : PendingReads b w mem := by
  refine ⟨fun v hit => ?_⟩
  have fit := subvalid g.state hit
  exact (cur _ fit).trans ((bank.arenaWord g hit).trans (old _ fit).symm)

theorem PendingReads.conn (same : PendingReads b w mem) (g : Geometry p b)
    {d : Nat} (fit : d+8 ≤ 2520) :
    read64 mem (b.connection + BitVec.ofNat 64 d) = w (b.connection + BitVec.ofNat 64 d) :=
  same.same _ (g.connectionRead fit)

theorem PendingReads.slot (same : PendingReads b w mem) (g : Geometry p b)
    {x : Slot} (hx : x ∈ b.slots) {d : Nat} (fit : d+8 ≤ 352) :
    read64 mem (b.stream x.index + BitVec.ofNat 64 d) = w (b.stream x.index + BitVec.ofNat 64 d) :=
  same.same _ (g.streamRead hx fit)

theorem PendingReads.table (same : PendingReads b w mem) (g : Geometry p b) (h : Inputs b w) :
    read64 mem (b.arena + 928) = BitVec.ofNat 64 b.table := by
  have fit : 928 + 8 ≤ b.q.arena := by
    have := g.connStart
    have := g.conn
    have := g.tableEnd
    omega
  have value : read64 mem (b.arena + 928) = w (b.arena + 928) :=
    same.same _ (inside_offset g.state (d := 928) fit (by decide))
  rw [value,
    ← h.table,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem PendingReads.chain (same : PendingReads b w mem) (g : Geometry p b)
    {xs : List Slot} (sub : ∀ x ∈ xs, x ∈ b.slots) (h : Chain b w xs) :
    Expected.AppPending.Slots mem (b.arena + BitVec.ofNat 64 b.table)
      (head xs) (xs.map pendingIndex) := by
  induction xs with
  | nil => exact .end
  | cons x xs ih =>
    refine .next (pendingIndex_ne x) ?_
    have link : read64 mem (b.stream x.index + 24) = w (b.stream x.index + 24) :=
      same.slot g (sub x List.mem_cons_self) (d := 24) (by decide)
    rw [show head (x::xs) = pendingIndex x from rfl,pendingPtr,link,h.1]
    exact ih (fun y hy => sub y (List.mem_cons_of_mem x hy)) h.2.2

def pendingSlots (p : Profile) (b : Buffers) (xs : List (Nat × Address)) :=
  (sharedOffset p + 8,(0 : Address))::(sharedOffset p,BitVec.ofNat 64 b.connOffset)::xs

theorem Installed.pendingArgsRead (bank : Installed p b m t (pendingSlots p b slots))
    (g : Geometry p b) (cur : Views (read64 mem) t) :
    read64 mem (scratchAt p b 0) = BitVec.ofNat 64 b.connOffset ∧
    read64 mem (scratchAt p b 8) = 0 :=
  ⟨(cur _ (bank.drop.cellValid g List.mem_cons_self)).trans
     (bank.drop.value _ _ List.mem_cons_self),
   (cur _ (bank.cellValid g List.mem_cons_self)).trans (bank.value _ _ List.mem_cons_self)⟩

end Quic.FramesOut.Registered
