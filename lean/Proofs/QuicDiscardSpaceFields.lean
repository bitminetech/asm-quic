import Proofs.QuicDiscardSpaceHeap
import Reference.QuicStreamLost
import Proofs.QuicDiscardSpaceView
import Expected.QuicDiscardSpaceInput

namespace Quic.DiscardSpace.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.HeapFree.Registered (inside)

set_option maxRecDepth 30000
set_option maxHeartbeats 1900000

variable {p : Buffers} {mem : Bytes} {pr : Profile}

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

open Quic.RangesAdd (readWord)

def connWord (mem : Bytes) (p : Buffers) := readWord mem p.request.toNat
def spaceWord (mem : Bytes) (p : Buffers) := readWord mem (p.request.toNat+8)
def ptrConn (mem : Bytes) (p : Buffers) := p.state + connWord mem p

theorem input_nat (mem : Bytes) (p : Buffers) (i : Nat) :
    (readWord mem (p.request.toNat+i)).toNat = (readWord (requestBytes mem p) i).toNat := by
  rw [StreamAdvance.wordNat,StreamAdvance.wordNat]
  apply StreamDropRx.readLE_agree
  intro j _
  unfold requestBytes
  rw [Nat.add_assoc]

def connIndex (mem : Bytes) (p : Buffers) := DropSpaceRecords.readWord (requestBytes mem p) 0
def spaceIndex (mem : Bytes) (p : Buffers) := DropSpaceRecords.readWord (requestBytes mem p) 8

theorem conn_nat (mem : Bytes) (p : Buffers) : (connWord mem p).toNat = connIndex mem p :=
  (input_nat mem p 0).trans (StreamAdvance.wordNat _ _)

theorem space_nat (mem : Bytes) (p : Buffers) : (spaceWord mem p).toNat = spaceIndex mem p :=
  (input_nat mem p 8).trans (StreamAdvance.wordNat _ _)

private theorem node_fit {m : Bytes} {n c : Nat}
    (h : Quic.DiscardSpace.Registered.Node m n c) : c % 8 = 0 ∧ c+2520 ≤ n := by
  have loc := h.offset
  have room := h.range.2
  have total := h.heap.containsHeap.2
  unfold ConnAt.tableOffset ConnAt.stride at loc
  omega

private theorem loan_fit {m : Bytes} {n : Nat} {q : DropSpaceRecords.Request}
    (h : Quic.DiscardSpace.Registered.Loan m n q) :
    q.connection % 8 = 0 ∧ q.connection + 2520 ≤ n :=
  node_fit h.toNode

theorem full (a : Input mem p) : connIndex mem p % 8 = 0 ∧ connIndex mem p + 2520 ≤ p.extent := by
  unfold connIndex
  have ok := loan_fit a
  simp only [DropSpaceRecords.decode] at ok
  exact ok

theorem Input.connField (a : Input mem p) (i : Nat) (fit : i+8 ≤ 2520) (align : i%8 = 0) :
    Field p (ptrConn mem p + BitVec.ofNat 64 i) (connIndex mem p + i) := by
  have ⟨al,hi⟩ := (full a)
  refine ⟨?_,by omega,by omega⟩
  rw [ptrConn,← conn_nat mem p,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_assoc]

theorem Input.connArea (a : Input mem p) (g : Geometry pr p) :
    inside p.ram (ptrConn mem p) 2520 := by
  unfold ptrConn
  rw [← BitVec.setWidth_eq (connWord mem p),← BitVec.ofNat_toNat,conn_nat mem p]
  exact inside_offset g.stateValid (full a).2 (by decide : 0 < 2520)

theorem Input.spaceField (a : Input mem p) (i : Nat) (fit : i+8 ≤ 496) (align : i%8 = 0) :
    Field p (ptrConn mem p + BitVec.ofNat 64 (DropSpaceRecords.spaceOffset (spaceIndex mem p)) +
      BitVec.ofNat 64 i) (connIndex mem p + DropSpaceRecords.spaceOffset (spaceIndex mem p)+i) := by
  rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_assoc]
  apply Input.connField a
  · unfold DropSpaceRecords.spaceOffset Quic.Space.offset
    repeat' split
    all_goals simp only [Space.PacketNumberSpace.index] <;> omega
  · unfold DropSpaceRecords.spaceOffset Quic.Space.offset
    omega

end Quic.DiscardSpace.Registered
