import Expected.QuicStreamTellMachine
import Proofs.QuicConnTellWalking

namespace Quic.ConnTell.Registered
open Quic.HeapAlloc
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt subvalid submem)
open Quic.StreamTell.Registered (read64At Matches byteRun)
open Quic.StreamDropRx (view_read readLE_bound)

set_option maxHeartbeats 3000000
set_option maxRecDepth 40000

variable {b : Buffers} {p : Profile} {m t : Bytes} {slots : List (Nat × Address)}
    {q : Request} {c : Cursor} {prior : List Nat} {x : Stream} {xs : List Stream}
    {tx : Nat → List Nat} {out : StreamTell.State} {l : Layout}


variable {ret : Address} {child : StreamTell.Registered.Callee → Address}

def outcome (q : Request) (c : Cursor) (x : Stream) :=
  StreamTell.reference (call q x) (prepare c x)

structure StepResult (p : Profile) (b : Buffers) (m t : Bytes) (q : Request) (c : Cursor)
    (prior : List Nat) (x : Stream) (xs : List Stream) (tx : Nat → List Nat)
    (src : Walking b m q c prior (x::xs) tx) where
  next : Walking b t q (advance (outcome q c x)) (survived prior x (outcome q c x)) xs tx
  shape : StreamFree.shape next.heap = StreamFree.update b.extent (StreamFree.shape src.heap)
    (releasedBlocks (tx x.index) (outcome q c x))
  bytes : byteRun t (b.actions.toNat+(24+c.count)) (StreamTell.encoded (call q x) (outcome q c x))
  flag : read64At t (scratchAt p b 40).toNat = if (outcome q c x).freed then 1 else 0

theorem Walking.next (src : Walking b m q c prior (x::xs) tx) (g : Geometry p b)
    (stage : Staged p b m q c x)
    (run : StreamTell.Registered.Delivery p (visitor p b ret child prior x xs) m t x.queue (tx x.index))
    (reserve : readLE t b.reserve.toNat 8 = readLE m b.reserve.toNat 8)
    (size : readLE t b.actions.toNat 8 = b.capacity)
    (start : readLE t (b.actions.toNat+8) 8 = 24) :
    Nonempty (StepResult p b m t q c prior x xs tx src) := by
  obtain ⟨req,st⟩ := stage.args (ret := ret) (child := child) (prior := prior) (xs := xs)
    (src.pending.owned x List.mem_cons_self).fields
  obtain ⟨⟨dst,change,matchEnd⟩,count,records,flag,_⟩ := run
  rw [req,st] at change count records flag
  have at16 : ((visitor p b ret child prior x xs).actions+16).toNat = b.actions.toNat+16 :=
    g.listNat (d := 16) (by decide)
  rw [read64Nat,at16] at count
  obtain ⟨away,live⟩ := src.pending.separated
  obtain ⟨pass⟩ := arenaVisit (current := src.heap) (keep := keepTail tx xs)
    src.pending.focus.directory (creditAt src.cursor x) change away live rfl rfl
  obtain ⟨after⟩ := pass.view matchEnd
  have ok := src.valid.tail
  have eq := after.progress.frozen (l := b.layout) (prior := prior) (x := x) (xs := xs) src.pending.bounds
  exact ⟨⟨⟨after.heap,src.pending.tail after,requestEq src.request src.key eq reserve,
    cursorEq (x := x) (xs := xs) (prior := prior) after.credit count ok,src.key,ok,size,start⟩,
    after.progress.topology,records,flag⟩⟩

end Quic.ConnTell.Registered
