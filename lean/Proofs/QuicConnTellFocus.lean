import Proofs.QuicConnTellValid
import Proofs.QuicStreamFreeDirectory
import Expected.QuicConnTellShared

namespace Quic.ConnTell.Registered

open Quic.HeapAlloc (Heap Bytes readLE)
open Quic.Baseline (Address)
open Quic.Put24.Contract (Profile)

set_option maxHeartbeats 1000000

variable {l : Layout} {m : Bytes} {n : Nat} {h : Heap m n} {tx : Nat → List Nat}
    {prior : List Nat} {x : Stream} {xs : List Stream}

theorem relabel {pos : Nat} {is : List Nat} (links : StreamFree.Links l.base m pos is)
    (i : Nat) (before after : List Nat) :
    StreamFree.Links (l.focus before i after) m pos is := by
  induction links with
  | nil last => exact .nil last
  | cons link valid live owner _ ih => exact .cons link valid live owner ih

theorem Pending.next (src : Pending l h tx prior (x::xs)) :
    x.index < l.streams ∧
    readLE m (l.slot x.index + 24) 8 = StreamFree.front (xs.map Stream.index) := by
  have chain := src.links
  rw [List.map_cons] at chain
  obtain ⟨_,ok,_,_,tail⟩ := chain.locate
  exact ⟨ok,tail.front_eq⟩

theorem splitBlocks (src : Pending l h tx prior (x::xs)) :
    (blocks tx x).Nodup ∧ (xs.flatMap (blocks tx)).Nodup ∧
    ∀ u ∈ blocks tx x, ∀ v ∈ xs.flatMap (blocks tx), u ≠ v := by
  have nd := src.separate
  rw [List.flatMap_cons] at nd
  exact List.pairwise_append.mp nd

theorem Pending.focus (src : Pending l h tx prior (x::xs)) :
    StreamFree.Input (l.focus prior x.index (xs.map Stream.index)) h
      (tx x.index) (x.queue.map StreamTell.Segment.block) := by
  have owns := src.owned x (by simp)
  have b := src.bounds
  have f := src.header
  exact ⟨⟨⟨b.connBound,b.ownerBound,b.streamBound,b.extent⟩,
    ⟨f.connTable,f.connCount,f.streamTable,f.streamCount,f.live⟩,
    src.unique,relabel src.links _ _ _⟩,owns.send,owns.receive,(splitBlocks src).1⟩

def visitor (p : Profile) (b : Buffers) (ret : Address)
    (child : StreamTell.Registered.Callee → Address)
    (prior : List Nat) (x : Stream) (xs : List Stream) : StreamTell.Registered.Buffers :=
  ⟨b.child .streamTell,childSP p b,ret,b.arena,scratchAt p b 16,b.actions,scratchAt p b 40,
    b.extent,b.capacity,b.layout.focus prior x.index (xs.map Stream.index),child⟩

variable {p : Profile} {b : Buffers} {ret : Address} {child : StreamTell.Registered.Callee → Address}
    {q : Request} {c : Cursor}

structure Staged (p : Profile) (b : Buffers) (m : Bytes) (q : Request) (c : Cursor)
    (x : Stream) : Prop where
  request : readRequest b m = q
  cursor : readCursor b m = c
  capacity : readLE m b.actions.toNat 8 = b.capacity
  offset : readLE m (b.actions.toNat + 8) 8 = 24
  conn : readLE m (scratchAt p b 16).toNat 8 = b.layout.conn
  slot : readLE m ((scratchAt p b 16).toNat + 8) 8 = b.layout.slot x.index
  reserve : readLE m ((scratchAt p b 16).toNat + 16) 8 = readLE m b.reserve.toNat 8

private theorem assemble (count done limit : Nat) (conn : StreamCredit.Credit)
    (i : Nat) (handle id tag code acked : Word) (credit : StreamCredit.Credit)
    (finalSize told : Word) (queue : List StreamTell.Segment) :
    prepare ⟨count,conn,done,limit⟩ ⟨i,handle,id,tag,code,acked,credit,finalSize,told,queue⟩ =
      ⟨count,⟨credit,finalSize,conn⟩,told,done,limit,queue,[],[],false⟩ := rfl

theorem Staged.args (stage : Staged p b m q c x)
    (fields : readStream b.layout (localBytes b m) x.index x.queue = x) :
    StreamTell.Registered.readRequest (visitor p b ret child prior x xs) m = call q x ∧
    StreamTell.Registered.readState (visitor p b ret child prior x xs) m x.queue = prepare c x := by
  have view : StreamTell.Registered.localBytes (visitor p b ret child prior x xs) m = localBytes b m := rfl
  have req : StreamTell.Registered.readRequest (visitor p b ret child prior x xs) m =
      call (readRequest b m) (readStream b.layout (localBytes b m) x.index x.queue) := by
    have reserve := stage.reserve
    simp only [StreamTell.Registered.readRequest,StreamTell.Registered.streamHandle,StreamTell.Registered.connHandle,view]
    simp only [visitor,reserve,call,readRequest,readStream,
      Layout.focus,Layout.slot,Layout.table,Layout.conn,
      StreamFree.Layout.stream,StreamFree.Layout.slot,StreamFree.Layout.table,StreamFree.Layout.conn]
  have state : StreamTell.Registered.readState (visitor p b ret child prior x xs) m x.queue =
      prepare (readCursor b m) (readStream b.layout (localBytes b m) x.index x.queue) := by
    rw [readCursor,readStream,assemble]
    have addr : (visitor p b ret child prior x xs).actions = b.actions := rfl
    have conn : (visitor p b ret child prior x xs).layout.conn = b.layout.conn := rfl
    have slot : (visitor p b ret child prior x xs).layout.stream = b.layout.slot x.index := rfl
    unfold StreamTell.Registered.readState
    dsimp only
    rw [view,addr,conn,slot]
    unfold StreamTell.Registered.readCredit
    dsimp only
    rw [conn,slot]
  rw [req,state,fields,stage.request,stage.cursor]
  exact ⟨rfl,rfl⟩

def Staged.input (stage : Staged p b m q c x)
    {heap : Heap (localBytes b m) b.extent}
    (src : Pending b.layout heap tx prior (x::xs)) (ok : Valid q c (x::xs)) :
    StreamTell.Registered.Inputs (visitor p b ret child prior x xs) m x.queue (tx x.index) := by
  have owns := src.owned x (by simp)
  refine ⟨heap,src.focus,stage.conn,stage.slot,stage.capacity,stage.offset,?_,owns.contents,owns.owns⟩
  obtain ⟨req,state⟩ := stage.args (ret := ret) (child := child) (prior := prior) (xs := xs) owns.fields
  rw [req,state]
  exact ok.head

end Quic.ConnTell.Registered
