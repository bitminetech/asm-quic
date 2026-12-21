import Proofs.QuicStreamTellHandleLayout
import Proofs.QuicStreamTellHandleWindow

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes readLE)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.StreamFree.Registered (subvalid submem wordAt)
open Quic.StreamFree (word)

def generation (m : Bytes) (addr : Address) := BitVec.ofNat 32 (readLE m addr.toNat 4)

structure HandleData (b : Buffers) (m : Bytes) (q : Request) : Prop where
  connTable : wordAt m (b.arena+912) = word ConnAt.tableOffset
  streamTable : wordAt m (b.arena+928) = word b.layout.table
  connValue : ConnHandle.result (word ConnAt.tableOffset) (word b.layout.conn)
    (generation m b.connection) = q.connection
  streamValue : StreamHandle.result (word b.layout.table) (word b.layout.stream)
    (generation m b.stream) = q.stream

variable {p : Profile} {b : Buffers} {m t : Bytes} {q : Request} {xs : List Segment} {tx : List Nat}

theorem Inputs.data (h : Inputs b m xs tx) (g : Geometry p b) :
    HandleData b m (readRequest b m) := by
  have bank := Installed.start p b m
  have c : b.layout.conn+4 ≤ b.extent := by have := g.conn;have := g.tableEnd;omega
  have s : b.layout.stream+4 ≤ b.extent := by have := g.slot;omega
  constructor
  · exact (bank.metadata g (d := 912) (by decide)).trans (congrArg word h.owner.directory.header.connTable)
  · exact (bank.metadata g (d := 928) (by decide)).trans (congrArg word h.owner.directory.header.streamTable)
  · unfold generation Buffers.connection
    rw [bank.generation g c]
    rfl
  · unfold generation Buffers.stream
    rw [bank.generation g s]
    rfl

theorem Geometry.generationInside (g : Geometry p b) :
    inside b.state b.connection 4 ∧ inside b.state b.stream 4 := by
  have := g.conn
  have := g.tableEnd
  have := g.slot
  exact ⟨inside_offset g.state (by change b.layout.conn+4 ≤ b.extent;omega) (by decide),
    inside_offset g.state (by change b.layout.stream+4 ≤ b.extent;omega) (by decide)⟩

theorem HandleData.preserve (h : HandleData b m q) (g : Geometry p b)
    (same : ∀ v, b.state.Contains v → t v.toNat = m v.toNat) : HandleData b t q := by
  have unchanged (v : Address) (hit : inside b.state v 4) : generation t v = generation m v := by
    unfold generation
    apply congrArg (BitVec.ofNat 32)
    apply Quic.StreamDropRx.readLE_agree
    intro i hi
    have eq := same _ (Quic.HeapAlloc.Registered.offset_in g.state hit hi)
    rw [offset_nat (r := ⟨v,4⟩) (subvalid g.state hit) (d := i) (w := 1) hi (by decide)] at eq
    exact eq
  exact ⟨(sameWord g.state (g.metadata (d := 912) (by decide)) same).trans h.connTable,
    (sameWord g.state (g.metadata (d := 928) (by decide)) same).trans h.streamTable,
    by rw [unchanged _ g.generationInside.1];exact h.connValue,
    by rw [unchanged _ g.generationInside.2];exact h.streamValue⟩

theorem Geometry.tableAlignment (g : Geometry p b) {d : Nat} (fit : d+8 ≤ 1480) (al : d%8 = 0) :
    (b.arena + word d).toNat % 8 = 0 := by
  have bound : d+8 ≤ b.extent := by have := g.fixed;have := g.conn;have := g.tableEnd;omega
  have ad : (b.arena + word d).toNat = b.arena.toNat + d := offset_nat g.state bound (by decide)
  rw [ad,Nat.add_mod,g.aligned _ (by simp),al]

theorem Geometry.connectionAligned (g : Geometry p b) : b.connection.toNat % 8 = 0 := by
  rw [g.connection_nat,Nat.add_mod,g.aligned _ (by simp),g.connAlign]

theorem Geometry.streamBaseAligned (g : Geometry p b) : b.stream.toNat % 8 = 0 := by
  rw [g.stream_nat,Nat.add_mod,g.aligned _ (by simp),g.streamAlign]

end Quic.StreamTell.Registered
