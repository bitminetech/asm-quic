import Proofs.QuicRecordGoneView
import Proofs.QuicRecordGoneReference

namespace Quic.RecordGone.Registered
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
def recordWord (mem : Bytes) (p : Buffers) := readWord mem (p.request.toNat+8)
def ackWord (mem : Bytes) (p : Buffers) := readWord mem (p.request.toNat+16)
def ptrConn (mem : Bytes) (p : Buffers) := p.state + connWord mem p
def ptrRecord (mem : Bytes) (p : Buffers) := p.state + recordWord mem p

theorem input_nat (mem : Bytes) (p : Buffers) (i : Nat) :
    (readWord mem (p.request.toNat+i)).toNat = readLE (requestBytes mem p) i 8 := by
  rw [StreamAdvance.wordNat]
  unfold RecordGone.readLE
  change HeapAlloc.readLE mem (p.request.toNat+i) 8 = HeapAlloc.readLE (requestBytes mem p) i 8
  apply StreamDropRx.readLE_agree
  intro j _
  unfold requestBytes
  rw [Nat.add_assoc]

theorem conn_nat (mem : Bytes) (p : Buffers) :
    (connWord mem p).toNat = (request (requestBytes mem p)).connection :=
  by simpa only [connWord,request,Nat.add_zero] using input_nat mem p 0

theorem record_nat (mem : Bytes) (p : Buffers) :
    (recordWord mem p).toNat = (request (requestBytes mem p)).record :=
  by simpa only [recordWord,request] using input_nat mem p 8

theorem Input.recordField (a : Input mem p) (i : Nat) (fit : i+8 ≤ 128) (align : i%8 = 0) :
    Field p (ptrRecord mem p + BitVec.ofNat 64 i)
      ((request (requestBytes mem p)).record+i) := by
  have ⟨al,hi⟩ := a.valid.2.2.2.2.2.2.2.1
  refine ⟨?_,by omega,by omega⟩
  rw [ptrRecord,← record_nat,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_assoc]

theorem Input.connField (a : Input mem p) (i : Nat) (fit : i+8 ≤ 2520) (align : i%8 = 0) :
    Field p (ptrConn mem p + BitVec.ofNat 64 i)
      ((request (requestBytes mem p)).connection+i) := by
  have ⟨al,hi⟩ := a.valid.2.2.2.1
  refine ⟨?_,by omega,by omega⟩
  rw [ptrConn,← conn_nat,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_assoc]

end Quic.RecordGone.Registered