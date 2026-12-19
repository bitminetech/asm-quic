import Proofs.QuicFrameNewCidPadding
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidX86Clear

namespace Quic.FrameNewCid.X86_64

open X86
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)
open Quic.Vget.X86_64 (carry)

def padLog (p : Buffers) (off : Nat) : List Event :=
  [⟨p.entry + 527, 3, [(.write, slotBase p + BitVec.ofNat 64 off, 8)]⟩,
   ⟨p.entry + 530, 8, [(.write, slotBase p + BitVec.ofNat 64 off + 8, 8)]⟩,
   ⟨p.entry + 538, 8, [(.write, slotBase p + BitVec.ofNat 64 off + 16, 8)]⟩,
   ⟨p.entry + 546, 8, [(.write, slotBase p + BitVec.ofNat 64 off + 24, 8)]⟩,
   ⟨p.entry + 554, 4, [(.write, slotBase p + BitVec.ofNat 64 off + 32, 8)]⟩]

theorem padRecord (e : Loaded load a) {h : Prefix} {d : Controls} {id off : Nat} {m : Bytes}
    (bound : off + 56 ≤ 2520) (aligned : off % 8 = 0)
    (q : Destination a h d id m off s) (p132 : At a s 527) :
    ∃ t, Runs a (padLog a.b off) s t ∧ Destination a h d id (padded a.b m off h) off t ∧
      At a t 558 := by
  have c := q.plan.base
  have b132 : s.regs.rdi = slotBase a.b + BitVec.ofNat 64 off := q.dst
  have cell132_0 : LimitCell a.b.arena (slotBase a.b + BitVec.ofNat 64 (off+0)) := by
    exact e.geometry.slot_cell (off+0) (by omega) (by omega)
  have pos132_0 : s.regs.rdi + 0 = (slotBase a.b + BitVec.ofNat 64 (off+0)) := by
    rw [b132]
    all_goals simp [BitVec.ofNat_add,BitVec.add_assoc]
  have val132_0 : s.regs.rcx = BitVec.ofNat 64 h.size := q.plan.len
  let mid132_0 := storeMem s (s.regs.rdi + 0) (s.regs.rcx)
  have kept132_0 : Epilogue a (written (m) (slotBase a.b + BitVec.ofNat 64 (off+0)) (BitVec.ofNat 64 h.size)) mid132_0 := by
    unfold mid132_0
    rw [pos132_0,val132_0]
    exact c.store e (.inl cell132_0.hit) _
  let u133 := op48890f s
  have r132 := site132 e p132
  have c133 : Epilogue a (written (m) (slotBase a.b + BitVec.ofNat 64 (off+0)) (BitVec.ofNat 64 h.size)) u133 := ⟨kept132_0.frame,kept132_0.view,kept132_0.spill,kept132_0.live,kept132_0.ambient,kept132_0.r14,kept132_0.r15,kept132_0.sp⟩
  have p133 : At a u133 530 := by
    refine c133.atPC ?_
    change s.rip + 3 = _
    rw [p132.pc,BitVec.add_assoc]
    rfl
  have b133 : u133.regs.rdi = slotBase a.b + BitVec.ofNat 64 off := q.dst
  have cell133_0 : LimitCell a.b.arena (slotBase a.b + BitVec.ofNat 64 (off+8)) := by
    exact e.geometry.slot_cell (off+8) (by omega) (by omega)
  have pos133_0 : u133.regs.rdi + 8 = (slotBase a.b + BitVec.ofNat 64 (off+8)) := by
    rw [b133]
    all_goals simp [BitVec.ofNat_add,BitVec.add_assoc]
  have val133_0 : 0#64 = BitVec.ofNat 64 0 := rfl
  let mid133_0 := storeMem u133 (u133.regs.rdi + 8) (0#64)
  have kept133_0 : Epilogue a (written (saveWord a.b (m) (off+0) h.size) (slotBase a.b + BitVec.ofNat 64 (off+8)) (BitVec.ofNat 64 0)) mid133_0 := by
    unfold mid133_0
    rw [pos133_0,val133_0]
    exact c133.store e (.inl cell133_0.hit) _
  let u134 := op48c7470800000000 u133
  have r133 := site133 e p133
  have c134 : Epilogue a (written (saveWord a.b (m) (off+0) h.size) (slotBase a.b + BitVec.ofNat 64 (off+8)) (BitVec.ofNat 64 0)) u134 := ⟨kept133_0.frame,kept133_0.view,kept133_0.spill,kept133_0.live,kept133_0.ambient,kept133_0.r14,kept133_0.r15,kept133_0.sp⟩
  have p134 : At a u134 538 := by
    refine c134.atPC ?_
    change u133.rip + 8 = _
    rw [p133.pc,BitVec.add_assoc]
    rfl
  have b134 : u134.regs.rdi = slotBase a.b + BitVec.ofNat 64 off := q.dst
  have cell134_0 : LimitCell a.b.arena (slotBase a.b + BitVec.ofNat 64 (off+16)) := by
    exact e.geometry.slot_cell (off+16) (by omega) (by omega)
  have pos134_0 : u134.regs.rdi + 16 = (slotBase a.b + BitVec.ofNat 64 (off+16)) := by
    rw [b134]
    all_goals simp [BitVec.ofNat_add,BitVec.add_assoc]
  have val134_0 : 0#64 = BitVec.ofNat 64 0 := rfl
  let mid134_0 := storeMem u134 (u134.regs.rdi + 16) (0#64)
  have kept134_0 : Epilogue a (written (saveWord a.b (saveWord a.b (m) (off+0) h.size) (off+8) 0) (slotBase a.b + BitVec.ofNat 64 (off+16)) (BitVec.ofNat 64 0)) mid134_0 := by
    unfold mid134_0
    rw [pos134_0,val134_0]
    exact c134.store e (.inl cell134_0.hit) _
  let u135 := op48c7471000000000 u134
  have r134 := site134 e p134
  have c135 : Epilogue a (written (saveWord a.b (saveWord a.b (m) (off+0) h.size) (off+8) 0) (slotBase a.b + BitVec.ofNat 64 (off+16)) (BitVec.ofNat 64 0)) u135 := ⟨kept134_0.frame,kept134_0.view,kept134_0.spill,kept134_0.live,kept134_0.ambient,kept134_0.r14,kept134_0.r15,kept134_0.sp⟩
  have p135 : At a u135 546 := by
    refine c135.atPC ?_
    change u134.rip + 8 = _
    rw [p134.pc,BitVec.add_assoc]
    rfl
  have b135 : u135.regs.rdi = slotBase a.b + BitVec.ofNat 64 off := q.dst
  have cell135_0 : LimitCell a.b.arena (slotBase a.b + BitVec.ofNat 64 (off+24)) := by
    exact e.geometry.slot_cell (off+24) (by omega) (by omega)
  have pos135_0 : u135.regs.rdi + 24 = (slotBase a.b + BitVec.ofNat 64 (off+24)) := by
    rw [b135]
    all_goals simp [BitVec.ofNat_add,BitVec.add_assoc]
  have val135_0 : 0#64 = BitVec.ofNat 64 0 := rfl
  let mid135_0 := storeMem u135 (u135.regs.rdi + 24) (0#64)
  have kept135_0 : Epilogue a (written (saveWord a.b (saveWord a.b (saveWord a.b (m) (off+0) h.size) (off+8) 0) (off+16) 0) (slotBase a.b + BitVec.ofNat 64 (off+24)) (BitVec.ofNat 64 0)) mid135_0 := by
    unfold mid135_0
    rw [pos135_0,val135_0]
    exact c135.store e (.inl cell135_0.hit) _
  let u136 := op48c7471800000000 u135
  have r135 := site135 e p135
  have c136 : Epilogue a (written (saveWord a.b (saveWord a.b (saveWord a.b (m) (off+0) h.size) (off+8) 0) (off+16) 0) (slotBase a.b + BitVec.ofNat 64 (off+24)) (BitVec.ofNat 64 0)) u136 := ⟨kept135_0.frame,kept135_0.view,kept135_0.spill,kept135_0.live,kept135_0.ambient,kept135_0.r14,kept135_0.r15,kept135_0.sp⟩
  have p136 : At a u136 554 := by
    refine c136.atPC ?_
    change u135.rip + 8 = _
    rw [p135.pc,BitVec.add_assoc]
    rfl
  have b136 : u136.regs.rdi = slotBase a.b + BitVec.ofNat 64 off := q.dst
  have cell136_0 : LimitCell a.b.arena (slotBase a.b + BitVec.ofNat 64 (off+32)) := by
    exact e.geometry.slot_cell (off+32) (by omega) (by omega)
  have pos136_0 : u136.regs.rdi + 32 = (slotBase a.b + BitVec.ofNat 64 (off+32)) := by
    rw [b136]
    all_goals simp [BitVec.ofNat_add,BitVec.add_assoc]
  have val136_0 : u136.regs.r13 = BitVec.ofNat 64 h.seq := q.plan.seq
  let mid136_0 := storeMem u136 (u136.regs.rdi + 32) (u136.regs.r13)
  have kept136_0 : Epilogue a (written (saveWord a.b (saveWord a.b (saveWord a.b (saveWord a.b (m) (off+0) h.size) (off+8) 0) (off+16) 0) (off+24) 0) (slotBase a.b + BitVec.ofNat 64 (off+32)) (BitVec.ofNat 64 h.seq)) mid136_0 := by
    unfold mid136_0
    rw [pos136_0,val136_0]
    exact c136.store e (.inl cell136_0.hit) _
  let u137 := op4c896f20 u136
  have r136 := site136 e p136
  have c137 : Epilogue a (written (saveWord a.b (saveWord a.b (saveWord a.b (saveWord a.b (m) (off+0) h.size) (off+8) 0) (off+16) 0) (off+24) 0) (slotBase a.b + BitVec.ofNat 64 (off+32)) (BitVec.ofNat 64 h.seq)) u137 := ⟨kept136_0.frame,kept136_0.view,kept136_0.spill,kept136_0.live,kept136_0.ambient,kept136_0.r14,kept136_0.r15,kept136_0.sp⟩
  have p137 : At a u137 558 := by
    refine c137.atPC ?_
    change u136.rip + 4 = _
    rw [p136.pc,BitVec.add_assoc]
    rfl
  have run := r132.append (r133.append (r134.append (r135.append (r136))))
  refine ⟨u137,?_,⟨⟨c137,q.plan.conn,q.plan.src,q.plan.output,q.plan.next,q.plan.seq,q.plan.prior,q.plan.len,q.plan.queued,q.plan.live,q.plan.spare⟩,q.dst⟩,p137⟩
  simpa [observe,padLog,List.cons_append,List.nil_append,p132.pc,p133.pc,p134.pc,p135.pc,p136.pc,b132,b133,b134,b135,b136,Ea.addr,Ea.offset,Regs.get,Size.bytes] using run

end Quic.FrameNewCid.X86_64
