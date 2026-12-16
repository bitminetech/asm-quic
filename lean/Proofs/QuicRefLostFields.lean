import Proofs.QuicRefLostAction
import Proofs.QuicRefLostView

namespace Quic.RefLost.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.HeapFree.Registered (inside)

set_option maxRecDepth 30000
set_option maxHeartbeats 1900000

variable {p : Buffers} {mem : Bytes} {pr : Profile}

theorem Input.conn_fit (a : Input mem p) :
    (request mem p).conn.toNat + 2520 ≤ p.extent := by
  have heap := a.layout.heapInState
  rw [a.extent] at heap
  have table := a.layout.tableExtent
  rw [a.layout.tablePosition] at table
  have endTable := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) table) heap
  have ix := a.index
  rw [a.conn]
  unfold ConnAt.slotOffset ConnAt.tableOffset ConnAt.stride
  unfold StreamAt.tableOffset at endTable
  exact Nat.le_trans (by rw [Nat.add_assoc,← Nat.succ_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ix) _) endTable

theorem Input.conn_align (a : Input mem p) :
    (request mem p).conn.toNat % 8 = 0 := by
  rw [a.conn]
  unfold ConnAt.slotOffset ConnAt.tableOffset ConnAt.stride
  omega

structure Field (p : Buffers) (ptr : Address) (off : Nat) : Prop where
  pos : ptr = p.state + BitVec.ofNat 64 off
  fit : off + 8 ≤ p.extent
  align : off % 8 = 0

variable {v : Address} {d : Nat}

theorem Field.area (f : Field p v d) (g : Geometry pr p) :
    inside p.ram v 8 := by
  rw [f.pos]
  exact inside_offset g.stateValid f.fit (by decide : 0 < 8)

theorem Field.valid (f : Field p v d) (g : Geometry pr p) :
    v.toNat + 8 ≤ 2^64 := Nat.le_trans (f.area g).2 g.stateValid

theorem Field.aligned (f : Field p v d) (g : Geometry pr p) :
    v.toNat % 8 = 0 := by
  have pos : v.toNat = p.state.toNat + d := by
    rw [f.pos]
    exact offset_nat g.stateValid f.fit (by decide : 0 < 8)
  rw [pos,Nat.add_mod,g.aligned.1,f.align]
  <;> rfl

theorem Input.field (a : Input mem p) (i : Nat)
    (fit : i+8 ≤ 2520) (align : i%8 = 0) :
    Field p (p.state + (request mem p).conn + BitVec.ofNat 64 i)
      ((request mem p).conn.toNat+i) := by
  refine ⟨?_,by have := a.conn_fit; omega,by have := a.conn_align; omega⟩
  simp only [BitVec.add_assoc,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]

end Quic.RefLost.Registered
