import Proofs.QuicDetectLossView
import Expected.QuicDetectLossInput

namespace Quic.DetectLoss.Registered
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

theorem Input.conn_nat (a : Input mem p) : (connWord mem p).toNat = a.c := by
  rw [← a.conn]
  simpa only [connWord,connectionOffset,Nat.add_zero] using input_nat mem p 0

theorem Input.space_nat (a : Input mem p) : (spaceWord mem p).toNat = a.x.space :=
  (input_nat mem p 8).trans a.space

theorem Input.connField (a : Input mem p) (i : Nat) (fit : i+8 ≤ 2520) (align : i%8 = 0) :
    Field p (ptrConn mem p + BitVec.ofNat 64 i) (a.c+i) := by
  have ⟨al,hi⟩ := a.full
  refine ⟨?_,by omega,by omega⟩
  rw [ptrConn,← a.conn_nat,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_assoc]

theorem Input.connArea (a : Input mem p) (g : Geometry pr p) :
    inside p.ram (ptrConn mem p) 2520 := by
  unfold ptrConn
  rw [← BitVec.setWidth_eq (connWord mem p),← BitVec.ofNat_toNat,a.conn_nat]
  exact inside_offset g.stateValid a.full.2 (by decide : 0 < 2520)

theorem Input.spaceField (a : Input mem p) (i : Nat) (fit : i+8 ≤ 496) (align : i%8 = 0) :
    Field p (ptrConn mem p + BitVec.ofNat 64 (RecordGone.spaceOffset a.x.space) +
      BitVec.ofNat 64 i) (a.c+RecordGone.spaceOffset a.x.space+i) := by
  rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_assoc]
  apply a.connField
  · unfold RecordGone.spaceOffset Quic.Space.offset
    repeat' split
    all_goals simp only [Space.PacketNumberSpace.index] <;> omega
  · unfold RecordGone.spaceOffset Quic.Space.offset
    omega

end Quic.DetectLoss.Registered
