import Proofs.QuicSegmentAddWords

namespace Quic.SegmentAdd.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written subvalid)

variable {x : Input} {p : Profile} {b : Buffers} {m mem : Bytes}
    {pos anchor node : Nat} {ns : List Nat}

theorem stateCell (geo : Geometry p b) {d : Nat} (align : d % 8 = 0)
    (fit : d + 8 ≤ b.extent) :
    inside b.arena (b.state + BitVec.ofNat 64 d) 8 ∧
    (b.state + BitVec.ofNat 64 d).toNat = b.state.toNat+d ∧
    (b.state + BitVec.ofNat 64 d).toNat % 8 = 0 := by
  have pos : (b.state + BitVec.ofNat 64 d).toNat = b.state.toNat+d :=
    HeapAlloc.Registered.offset_nat geo.state fit (by decide)
  exact ⟨HeapAlloc.Registered.inside_offset geo.state fit (by decide),pos,
    by have := geo.stateAlign;omega⟩

theorem linkCell (geo : Geometry p b) (size : b.extent = x.size)
    (c : Cursor x m pos anchor ns) :
    inside b.arena (b.state + BitVec.ofNat 64 anchor) 8 :=
  (stateCell geo c.slot.bounds.2 (by rw [size];exact c.slot.bounds.1)).1

theorem linkWord (geo : Geometry p b) (size : b.extent = x.size)
    (c : Cursor x m pos anchor ns) (same : Mirror b.extent (view mem b.state) m) :
    Word p b mem (b.state + BitVec.ofNat 64 anchor)
      (BitVec.ofNat 64 (StreamDropRx.first ns)) := by
  rw [← c.linkWord]
  exact arenaWord geo same (by rw [size];exact c.slot.bounds.1) c.slot.bounds.2

theorem nodeCells (geo : Geometry p b) (size : b.extent = x.size)
    (c : Cursor x m pos anchor (node :: ns)) :
    inside b.arena (b.state + BitVec.ofNat 64 node + 8) 8 ∧
    inside b.arena (b.state + BitVec.ofNat 64 node + 16) 8 := by
  have h := c.head
  have l := stateCell geo (d := node+8) (by omega) (by omega)
  have r := stateCell geo (d := node+16) (by omega) (by omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at l r
  exact ⟨l.1,r.1⟩

theorem nodeWords (geo : Geometry p b) (size : b.extent = x.size)
    (c : Cursor x m pos anchor (node :: ns)) (same : Mirror b.extent (view mem b.state) m) :
    Word p b mem (b.state + BitVec.ofNat 64 node + 8) (BitVec.ofNat 64 (left x.arena node)) ∧
    Word p b mem (b.state + BitVec.ofNat 64 node + 16) (BitVec.ofNat 64 (lengthAt x.arena node)) := by
  have h := c.head
  have l := arenaWord geo same (d := node+8) (by omega) (by omega)
  have r := arenaWord geo same (d := node+16) (by omega) (by omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc,h.2.2.2.2.2.1] at l
  rw [BitVec.ofNat_add,← BitVec.add_assoc,h.2.2.2.2.2.2] at r
  exact ⟨l,r⟩

end Quic.SegmentAdd.Registered
