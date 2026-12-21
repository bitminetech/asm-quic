import Proofs.QuicStreamTellGate
import Proofs.QuicStreamFreeLookup
import Expected.QuicConnHandleContract
import Expected.QuicHandleContract

namespace Quic.StreamTell.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes readLE)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree (Arena word)
open Quic.StreamFree.Registered (submem subvalid wordAt)

variable {p : Profile} {b : Buffers} {m t : Bytes} {xs : List Segment} {tx : List Nat}
  {out : Address} {slots : List (Nat × Address)}

theorem Inputs.arena (h : Inputs b m xs tx) (g : Geometry p b) :
    Arena b.layout b.arena b.extent h.heap.start :=
  ⟨h.owner.directory.bounds,g.aligned _ (by simp),by have := h.heap.containsHeap;omega,g.state⟩

theorem Geometry.handleSeparate (g : Geometry p b) (dst : inside b.list out 8) :
    (Region.mk out 8).Disjoint b.state := by
  intro x present state
  exact (List.pairwise_cons.mp g.apart).1 _ (by simp) x state (submem dst present)

theorem Inputs.connLayout (h : Inputs b m xs tx) (g : Geometry p b) (dst : inside b.list out 8)
    (gen : BitVec 32) :
    ConnHandle.Registered.StateLayout ⟨word ConnAt.tableOffset,word b.layout.conn,gen⟩ b.arena out := by
  have ar := h.arena g
  exact ⟨⟨word b.layout.owner,ar.connection,ar.connection_result.symm⟩,rfl,g.handleSeparate dst⟩

theorem Inputs.streamLayout (h : Inputs b m xs tx) (g : Geometry p b) (dst : inside b.list out 8)
    (gen : BitVec 32) :
    Handle.Registered.StateLayout ⟨word b.layout.table,352,word b.layout.stream,gen⟩
      b.arena (b.arena+928) out := by
  have ok := (StreamFree.Links.locate h.owner.directory.links).2.1
  exact ⟨.stream ((h.arena g).reverse ok) rfl,rfl,rfl,g.handleSeparate dst⟩

theorem Geometry.connInside (g : Geometry p b) : inside b.state b.connection 2520 :=
  inside_offset g.state (Nat.le_trans g.conn g.tableEnd) (by decide)

theorem Geometry.metadata (g : Geometry p b) {d : Nat} (bound : d + 8 ≤ 1480) :
    inside b.state (b.arena + word d) 8 :=
  inside_offset g.state (by change d+8 ≤ b.extent;have := g.fixed;have := g.conn;have := g.tableEnd;omega) (by decide)

theorem Installed.metadata (bank : Installed p b m t slots) (g : Geometry p b)
    {d : Nat} (bound : d + 8 ≤ 1480) :
    wordAt t (b.arena + word d) = word (readLE (localBytes b m) d 8) := by
  rw [sameWord g.state (g.metadata bound) (bank.state g)]
  have fit : d + 8 ≤ b.extent := by have := g.fixed;have := g.conn;have := g.tableEnd;omega
  have ad : (b.arena + word d).toNat = b.arena.toNat + d := offset_nat g.state fit (by decide)
  simp only [wordAt,ad,readLE,localBytes,Nat.add_assoc,word]

theorem Installed.generation (bank : Installed p b m t slots) (g : Geometry p b)
    {d : Nat} (fit : d + 4 ≤ b.extent) :
    readLE t (b.arena + word d).toNat 4 = readLE (localBytes b m) d 4 := by
  have hit : inside b.state (b.arena + word d) 4 := inside_offset g.state fit (by decide)
  apply Quic.StreamDropRx.readLE_agree
  intro i hi
  have eq := bank.state g _ (offset_in g.state hit hi)
  have ad : (b.arena + word d).toNat = b.arena.toNat + d := offset_nat g.state fit (by decide)
  rw [offset_nat (r := ⟨_,4⟩) (subvalid g.state hit) (d := i) (w := 1) hi (by decide),ad] at eq
  simpa only [localBytes,ad,Nat.add_assoc] using eq

end Quic.StreamTell.Registered
