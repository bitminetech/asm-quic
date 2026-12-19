import Proofs.QuicFrameNewCidPadding
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64Clear

namespace Quic.FrameNewCid.ARM64

open Arm64
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)
open Quic.Vget.ARM64 (compareFlags compareCarry)

def padLog (p : Buffers) (off : Nat) : List Event :=
  [⟨p.entry + 476, 4, [(.write, slotBase p + BitVec.ofNat 64 off, 8)]⟩,
   ⟨p.entry + 480, 4, [(.write, slotBase p + BitVec.ofNat 64 off + 8, 8)]⟩,
   ⟨p.entry + 484, 4, [(.write, slotBase p + BitVec.ofNat 64 off + 16, 8)]⟩,
   ⟨p.entry + 488, 4, [(.write, slotBase p + BitVec.ofNat 64 off + 24, 8)]⟩,
   ⟨p.entry + 492, 4, [(.write, slotBase p + BitVec.ofNat 64 off + 32, 8)]⟩]

theorem padRecord (e : Loaded load a) {h : Prefix} {d : Controls} {id off : Nat} {m : Bytes}
    (bound : off + 56 ≤ 2520) (aligned : off % 8 = 0)
    (q : Destination a h d id m off s) (p119 : At a s 476) :
    ∃ t, Runs a (padLog a.b off) s t ∧ Destination a h d id (padded a.b m off h) off t ∧
      At a t 496 := by
  have c := q.plan.base
  have b119 : reg s 8 = slotBase a.b + BitVec.ofNat 64 off := q.dst
  have cell119_0 : LimitCell a.b.arena (slotBase a.b + BitVec.ofNat 64 (off+0)) := by
    exact e.geometry.slot_cell (off+0) (by omega) (by omega)
  have pos119_0 : reg s 8 = (slotBase a.b + BitVec.ofNat 64 (off+0)) := by
    rw [b119]
    all_goals simp [BitVec.ofNat_add,BitVec.add_assoc]
  have permit119_0 : s.mem.canWrite (reg s 8) 8 = true := by
    rw [pos119_0]
    exact p119.frame.arenaWrite e cell119_0.hit
  have val119_0 : reg s 3 = BitVec.ofNat 64 h.size := q.plan.len
  let mid119_0 := storeMem s (reg s 8) (reg s 3)
  have kept119_0 : Epilogue a (written (m) (slotBase a.b + BitVec.ofNat 64 (off+0)) (BitVec.ofNat 64 h.size)) mid119_0 := by
    unfold mid119_0
    rw [pos119_0,val119_0]
    exact c.store e (.inl cell119_0.hit) _
  let u120 := opf9000103 s
  have r119 := site119 e p119 permit119_0
  have c120 : Epilogue a (written (m) (slotBase a.b + BitVec.ofNat 64 (off+0)) (BitVec.ofNat 64 h.size)) u120 := ⟨kept119_0.frame,kept119_0.view,kept119_0.spill,kept119_0.live,kept119_0.vector,kept119_0.thread,kept119_0.fpsr,kept119_0.reserved,kept119_0.x25,kept119_0.x26,kept119_0.x27,kept119_0.x28,kept119_0.sp⟩
  have p120 : At a u120 480 := by
    refine c120.atPC ?_
    change s.pc + 4 = _
    rw [p119.pc,BitVec.add_assoc]
    rfl
  have b120 : reg u120 8 = slotBase a.b + BitVec.ofNat 64 off := q.dst
  have cell120_0 : LimitCell a.b.arena (slotBase a.b + BitVec.ofNat 64 (off+8)) := by
    exact e.geometry.slot_cell (off+8) (by omega) (by omega)
  have pos120_0 : reg u120 8 + 8 = (slotBase a.b + BitVec.ofNat 64 (off+8)) := by
    rw [b120]
    all_goals simp [BitVec.ofNat_add,BitVec.add_assoc]
  have permit120_0 : u120.mem.canWrite (reg u120 8 + 8) 8 = true := by
    rw [pos120_0]
    exact p120.frame.arenaWrite e cell120_0.hit
  have val120_0 : 0#64 = BitVec.ofNat 64 0 := rfl
  let mid120_0 := storeMem u120 (reg u120 8 + 8) (0#64)
  have kept120_0 : Epilogue a (written (saveWord a.b (m) (off+0) h.size) (slotBase a.b + BitVec.ofNat 64 (off+8)) (BitVec.ofNat 64 0)) mid120_0 := by
    unfold mid120_0
    rw [pos120_0,val120_0]
    exact c120.store e (.inl cell120_0.hit) _
  let u121 := opf900051f u120
  have r120 := site120 e p120 permit120_0
  have c121 : Epilogue a (written (saveWord a.b (m) (off+0) h.size) (slotBase a.b + BitVec.ofNat 64 (off+8)) (BitVec.ofNat 64 0)) u121 := ⟨kept120_0.frame,kept120_0.view,kept120_0.spill,kept120_0.live,kept120_0.vector,kept120_0.thread,kept120_0.fpsr,kept120_0.reserved,kept120_0.x25,kept120_0.x26,kept120_0.x27,kept120_0.x28,kept120_0.sp⟩
  have p121 : At a u121 484 := by
    refine c121.atPC ?_
    change u120.pc + 4 = _
    rw [p120.pc,BitVec.add_assoc]
    rfl
  have b121 : reg u121 8 = slotBase a.b + BitVec.ofNat 64 off := q.dst
  have cell121_0 : LimitCell a.b.arena (slotBase a.b + BitVec.ofNat 64 (off+16)) := by
    exact e.geometry.slot_cell (off+16) (by omega) (by omega)
  have pos121_0 : reg u121 8 + 16 = (slotBase a.b + BitVec.ofNat 64 (off+16)) := by
    rw [b121]
    all_goals simp [BitVec.ofNat_add,BitVec.add_assoc]
  have permit121_0 : u121.mem.canWrite (reg u121 8 + 16) 8 = true := by
    rw [pos121_0]
    exact p121.frame.arenaWrite e cell121_0.hit
  have val121_0 : 0#64 = BitVec.ofNat 64 0 := rfl
  let mid121_0 := storeMem u121 (reg u121 8 + 16) (0#64)
  have kept121_0 : Epilogue a (written (saveWord a.b (saveWord a.b (m) (off+0) h.size) (off+8) 0) (slotBase a.b + BitVec.ofNat 64 (off+16)) (BitVec.ofNat 64 0)) mid121_0 := by
    unfold mid121_0
    rw [pos121_0,val121_0]
    exact c121.store e (.inl cell121_0.hit) _
  let u122 := opf900091f u121
  have r121 := site121 e p121 permit121_0
  have c122 : Epilogue a (written (saveWord a.b (saveWord a.b (m) (off+0) h.size) (off+8) 0) (slotBase a.b + BitVec.ofNat 64 (off+16)) (BitVec.ofNat 64 0)) u122 := ⟨kept121_0.frame,kept121_0.view,kept121_0.spill,kept121_0.live,kept121_0.vector,kept121_0.thread,kept121_0.fpsr,kept121_0.reserved,kept121_0.x25,kept121_0.x26,kept121_0.x27,kept121_0.x28,kept121_0.sp⟩
  have p122 : At a u122 488 := by
    refine c122.atPC ?_
    change u121.pc + 4 = _
    rw [p121.pc,BitVec.add_assoc]
    rfl
  have b122 : reg u122 8 = slotBase a.b + BitVec.ofNat 64 off := q.dst
  have cell122_0 : LimitCell a.b.arena (slotBase a.b + BitVec.ofNat 64 (off+24)) := by
    exact e.geometry.slot_cell (off+24) (by omega) (by omega)
  have pos122_0 : reg u122 8 + 24 = (slotBase a.b + BitVec.ofNat 64 (off+24)) := by
    rw [b122]
    all_goals simp [BitVec.ofNat_add,BitVec.add_assoc]
  have permit122_0 : u122.mem.canWrite (reg u122 8 + 24) 8 = true := by
    rw [pos122_0]
    exact p122.frame.arenaWrite e cell122_0.hit
  have val122_0 : 0#64 = BitVec.ofNat 64 0 := rfl
  let mid122_0 := storeMem u122 (reg u122 8 + 24) (0#64)
  have kept122_0 : Epilogue a (written (saveWord a.b (saveWord a.b (saveWord a.b (m) (off+0) h.size) (off+8) 0) (off+16) 0) (slotBase a.b + BitVec.ofNat 64 (off+24)) (BitVec.ofNat 64 0)) mid122_0 := by
    unfold mid122_0
    rw [pos122_0,val122_0]
    exact c122.store e (.inl cell122_0.hit) _
  let u123 := opf9000d1f u122
  have r122 := site122 e p122 permit122_0
  have c123 : Epilogue a (written (saveWord a.b (saveWord a.b (saveWord a.b (m) (off+0) h.size) (off+8) 0) (off+16) 0) (slotBase a.b + BitVec.ofNat 64 (off+24)) (BitVec.ofNat 64 0)) u123 := ⟨kept122_0.frame,kept122_0.view,kept122_0.spill,kept122_0.live,kept122_0.vector,kept122_0.thread,kept122_0.fpsr,kept122_0.reserved,kept122_0.x25,kept122_0.x26,kept122_0.x27,kept122_0.x28,kept122_0.sp⟩
  have p123 : At a u123 492 := by
    refine c123.atPC ?_
    change u122.pc + 4 = _
    rw [p122.pc,BitVec.add_assoc]
    rfl
  have b123 : reg u123 8 = slotBase a.b + BitVec.ofNat 64 off := q.dst
  have cell123_0 : LimitCell a.b.arena (slotBase a.b + BitVec.ofNat 64 (off+32)) := by
    exact e.geometry.slot_cell (off+32) (by omega) (by omega)
  have pos123_0 : reg u123 8 + 32 = (slotBase a.b + BitVec.ofNat 64 (off+32)) := by
    rw [b123]
    all_goals simp [BitVec.ofNat_add,BitVec.add_assoc]
  have permit123_0 : u123.mem.canWrite (reg u123 8 + 32) 8 = true := by
    rw [pos123_0]
    exact p123.frame.arenaWrite e cell123_0.hit
  have val123_0 : reg u123 22 = BitVec.ofNat 64 h.seq := q.plan.seq
  let mid123_0 := storeMem u123 (reg u123 8 + 32) (reg u123 22)
  have kept123_0 : Epilogue a (written (saveWord a.b (saveWord a.b (saveWord a.b (saveWord a.b (m) (off+0) h.size) (off+8) 0) (off+16) 0) (off+24) 0) (slotBase a.b + BitVec.ofNat 64 (off+32)) (BitVec.ofNat 64 h.seq)) mid123_0 := by
    unfold mid123_0
    rw [pos123_0,val123_0]
    exact c123.store e (.inl cell123_0.hit) _
  let u124 := opf9001116 u123
  have r123 := site123 e p123 permit123_0
  have c124 : Epilogue a (written (saveWord a.b (saveWord a.b (saveWord a.b (saveWord a.b (m) (off+0) h.size) (off+8) 0) (off+16) 0) (off+24) 0) (slotBase a.b + BitVec.ofNat 64 (off+32)) (BitVec.ofNat 64 h.seq)) u124 := ⟨kept123_0.frame,kept123_0.view,kept123_0.spill,kept123_0.live,kept123_0.vector,kept123_0.thread,kept123_0.fpsr,kept123_0.reserved,kept123_0.x25,kept123_0.x26,kept123_0.x27,kept123_0.x28,kept123_0.sp⟩
  have p124 : At a u124 496 := by
    refine c124.atPC ?_
    change u123.pc + 4 = _
    rw [p123.pc,BitVec.add_assoc]
    rfl
  have run := r119.append (r120.append (r121.append (r122.append (r123))))
  refine ⟨u124,?_,⟨⟨c124,q.plan.conn,q.plan.src,q.plan.output,q.plan.next,q.plan.seq,q.plan.prior,q.plan.len,q.plan.queued,q.plan.live,q.plan.spare⟩,q.dst⟩,p124⟩
  simpa only [observe,padLog,List.cons_append,List.nil_append,b119,b120,b121,b122,b123] using run

end Quic.FrameNewCid.ARM64
