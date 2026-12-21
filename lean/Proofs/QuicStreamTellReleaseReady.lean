import Proofs.QuicStreamTellCreditFields
import Proofs.QuicStreamTellNotify

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes Heap Block readLE blockBytes headerBytes fixedBytes heapUsedField)
open Quic.HeapFree (allocatedBlock allocatedBlock_spec payloadOffset)
open Quic.StreamFree.Registered (written wordAt)
open Quic.StreamDropRx (readLE_agree view_read heapAfterRelease release_preserves_other_block)

set_option maxHeartbeats 2500000

variable {p : Profile} {b : Buffers} {m t u : Bytes} {q : Request} {s : State}
    {x : Segment} {xs : List Segment} {tx : List Nat} {n off : Nat} {a : Block}
    {h : Heap (localBytes b m) b.extent} {k : Heap (localBytes b t) b.extent}

set_option maxRecDepth 50000

variable {initial : Bytes} {start : Nat} {top : StreamFree.Shape}

structure ReleaseReady (b : Buffers) (initial m : Bytes) (start : Nat) (q : Request) (s : State)
    (tx : List Nat) (top : StreamFree.Shape) : Prop where
  list : PublishedList b initial m start q s
  fields : Snapshot b m q s
  arena : ∃ h : Heap (localBytes b m) b.extent, Owned h tx s.queue ∧ StreamFree.shape h = top

theorem LoopReady.exitReady (ok : LoopReady b initial m start q s tx top) :
    ReleaseReady b initial m start q s tx top := ⟨ok.list,ok.fields,ok.arena⟩

theorem ReleaseReady.word {s' : State} {v : Address} {d : Nat}
    (ok : ReleaseReady b initial m start q s tx top) (g : Geometry p b)
    (addr : v.toNat = b.arena.toNat+d)
    (fit : d+8 ≤ b.extent) (safe : ∀ i, d ≤ i → i < d+8 → Editable b i)
    (offHead : b.layout.stream+304+8 ≤ d ∨ d+8 ≤ b.layout.stream+304)
    (w : Address) (view : Snapshot b (written m v w) q s')
    (count : s'.count = s.count) (actions : s'.actions = s.actions) (queue : s'.queue = s.queue) :
    ReleaseReady b initial (written m v w) start q s' tx top := by
  obtain ⟨h,own,eq⟩ := ok.arena
  have hit : HeapFree.Registered.inside b.state v 8 := by
    simp only [HeapFree.Registered.inside,Buffers.state,addr]
    omega
  have change := (Edits.same b m).store addr safe w
  have head := (localOther m w addr offHead).trans own.input.receive.head
  refine ⟨ok.list.store g hit w count actions,view,change.heap g h own.slot,?_,eq⟩
  rw [queue]
  exact own.edited g change head

def credited (q : Request) (s : State) :=
  {s with credit := StreamCredit.reference q.windows s.credit}

theorem LoopReady.credited (ok : LoopReady b initial m start q s tx top) (g : Geometry p b) :
    ReleaseReady b initial (creditBytes b m (StreamCredit.reference q.windows s.credit))
      start q (Registered.credited q s) tx top := by
  let c := StreamCredit.reference q.windows s.credit
  have := g.conn
  have := g.slot
  have u1 := ok.exitReady.word g (g.streamAddr (d := 336) (by decide))
    (by omega) (by unfold Editable;intros;omega) (by omega) c.stream.advertised
    (ok.fields.storeStreamMax g _) rfl rfl rfl
  have u2 := u1.word g (g.streamAddr (d := 48) (by decide))
    (by omega) (by unfold Editable;intros;omega) (by omega) c.stream.flags
    (u1.fields.storeFlags g _) rfl rfl rfl
  have u3 := u2.word g (g.connAddr (d := 2128) (by decide))
    (by omega) (by unfold Editable;intros;omega) (by omega) c.connection.advertised
    (u2.fields.storeConnMax g _) rfl rfl rfl
  have u4 := u3.word g (g.connAddr (d := 72) (by decide))
    (by omega) (by unfold Editable;intros;omega) (by omega) c.connection.flags
    (u3.fields.storeConnFlags g _) rfl rfl rfl
  have kept : c.stream.consumed = s.credit.stream.consumed ∧
      c.connection.consumed = s.credit.connection.consumed := by
    simp only [c,StreamCredit.reference,StreamCredit.replenish]
    repeat' first | split | exact ⟨rfl,rfl⟩
  have eq : Registered.credited q s =
      {s with credit := {c with stream := {c.stream with consumed := s.credit.stream.consumed}, connection := {c.connection with consumed := s.credit.connection.consumed}}} := by
    rw [← kept.1,← kept.2]
    rfl
  rw [eq]
  exact u4

end Quic.StreamTell.Registered
