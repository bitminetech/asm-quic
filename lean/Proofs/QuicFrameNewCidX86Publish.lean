import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidX86Writes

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

structure Committing (a : Invocation os) (h : Prefix) (d : Controls) (queued : Nat) (m : Bytes) (s : Cpu) : Prop where
  base : Epilogue a m s
  conn : s.regs.rbx = slotBase a.b
  output : s.regs.r12 = a.b.output
  next : s.regs.rsi = BitVec.ofNat 64 (h.cursor+1+h.size+16)
  prior : s.regs.r9 = BitVec.ofNat 64 (max d.floor h.prior)
  queued : s.regs.rdx = BitVec.ofNat 64 queued

theorem Planned.committing {m : Bytes} {h : Prefix} {d : Controls} {id : Nat}
    (q : Planned a h d id m s) : Committing a h d id m s :=
  ⟨q.base,q.conn,q.output,q.next,q.prior,q.queued⟩

structure Outcome (a : Invocation os) (m : Bytes) (next : Nat) (s : Cpu) : Prop where
  base : Epilogue a m s
  output : s.regs.r12 = a.b.output
  next : s.regs.rsi = BitVec.ofNat 64 next

structure Reply (a : Invocation os) (m : Bytes) (next error : Nat) (s : Cpu) : Prop where
  state : Outcome a m next s
  error : s.regs.rax = BitVec.ofNat 64 error

def saveFloorLog (p : Buffers) : List Event :=
  [⟨p.entry + 626, 7, [(.write, slotBase p + 216, 8)]⟩,
   ⟨p.entry + 633, 7, [(.write, slotBase p + 224, 8)]⟩]

theorem saveFloor (e : Loaded load a) {m : Bytes} {h : Prefix} {d : Controls} {id : Nat}
    (q : Committing a h d id m s) (p153 : At a s 626) :
    ∃ t, Runs a (saveFloorLog a.b) s t ∧ Outcome a (saveDecision a.b m (max d.floor h.prior) id) (h.cursor+1+h.size+16) t ∧ At a t 640 := by
  have c := q.base
  have b153 : s.regs.rbx = slotBase a.b := q.conn
  have cell153_0 : LimitCell a.b.arena (slotBase a.b + 216) := by
    exact e.geometry.slot_cell 216 (by decide) (by decide)
  have pos153_0 : s.regs.rbx + 216 = (slotBase a.b + 216) := by
    rw [b153]
    all_goals simp [BitVec.add_assoc]
  have val153_0 : s.regs.r9 = BitVec.ofNat 64 (max d.floor h.prior) := q.prior
  let mid153_0 := storeMem s (s.regs.rbx + 216) (s.regs.r9)
  have kept153_0 : Epilogue a (written (m) (slotBase a.b + 216) (BitVec.ofNat 64 (max d.floor h.prior))) mid153_0 := by
    unfold mid153_0
    rw [pos153_0,val153_0]
    exact c.store e (.inl cell153_0.hit) _
  let u154 := op4c898bd8000000 s
  have r153 := site153 e p153
  have c154 : Epilogue a (written (m) (slotBase a.b + 216) (BitVec.ofNat 64 (max d.floor h.prior))) u154 := ⟨kept153_0.frame,kept153_0.view,kept153_0.spill,kept153_0.live,kept153_0.ambient,kept153_0.r14,kept153_0.r15,kept153_0.sp⟩
  have p154 : At a u154 633 := by
    refine c154.atPC ?_
    change s.rip + 7 = _
    rw [p153.pc,BitVec.add_assoc]
    rfl
  have b154 : u154.regs.rbx = slotBase a.b := q.conn
  have cell154_0 : LimitCell a.b.arena (slotBase a.b + 224) := by
    exact e.geometry.slot_cell 224 (by decide) (by decide)
  have pos154_0 : u154.regs.rbx + 224 = (slotBase a.b + 224) := by
    rw [b154]
    all_goals simp [BitVec.add_assoc]
  have val154_0 : u154.regs.rdx = BitVec.ofNat 64 id := q.queued
  let mid154_0 := storeMem u154 (u154.regs.rbx + 224) (u154.regs.rdx)
  have kept154_0 : Epilogue a (written (written (m) (slotBase a.b + 216) (BitVec.ofNat 64 (max d.floor h.prior))) (slotBase a.b + 224) (BitVec.ofNat 64 id)) mid154_0 := by
    unfold mid154_0
    rw [pos154_0,val154_0]
    exact c154.store e (.inl cell154_0.hit) _
  let u155 := op488993e0000000 u154
  have r154 := site154 e p154
  have c155 : Epilogue a (written (written (m) (slotBase a.b + 216) (BitVec.ofNat 64 (max d.floor h.prior))) (slotBase a.b + 224) (BitVec.ofNat 64 id)) u155 := ⟨kept154_0.frame,kept154_0.view,kept154_0.spill,kept154_0.live,kept154_0.ambient,kept154_0.r14,kept154_0.r15,kept154_0.sp⟩
  have p155 : At a u155 640 := by
    refine c155.atPC ?_
    change u154.rip + 7 = _
    rw [p154.pc,BitVec.add_assoc]
    rfl
  have run := r153.append (r154)
  refine ⟨u155,?_,⟨c155,q.output,q.next⟩,p155⟩
  simpa [observe,saveFloorLog,List.cons_append,List.nil_append,p153.pc,p154.pc,b153,b154,Ea.addr,Ea.offset,Regs.get,Size.bytes] using run

def publishLog (p : Buffers) : List Event :=
  [⟨p.entry + 665, 4, [(.write, p.output, 8)]⟩,
   ⟨p.entry + 669, 5, [(.write, p.output + 8, 8)]⟩]

theorem publish (e : Loaded load a) {m : Bytes} {next error : Nat}
    (q : Reply a m next error s) (p160 : At a s 665) :
    ∃ t, Runs a (publishLog a.b) s t ∧ Epilogue a (report a.b m error next) t ∧ At a t 674 := by
  have c := q.state.base
  have b160 : s.regs.r12 = a.b.output := q.state.output
  have cell160_0 : LimitCell a.b.answer a.b.output := by
    simpa using outputCell e.geometry 0 (by decide) (by decide)
  have pos160_0 : s.regs.r12 + 0 = a.b.output := by
    rw [b160]
    all_goals simp [BitVec.add_assoc]
  have val160_0 : s.regs.rax = BitVec.ofNat 64 error := q.error
  let mid160_0 := storeMem s (s.regs.r12 + 0) (s.regs.rax)
  have kept160_0 : Epilogue a (written (m) a.b.output (BitVec.ofNat 64 error)) mid160_0 := by
    unfold mid160_0
    rw [pos160_0,val160_0]
    exact c.store e (.inr cell160_0.hit) _
  let u161 := op49890424 s
  have r160 := site160 e p160
  have c161 : Epilogue a (written (m) a.b.output (BitVec.ofNat 64 error)) u161 := ⟨kept160_0.frame,kept160_0.view,kept160_0.spill,kept160_0.live,kept160_0.ambient,kept160_0.r14,kept160_0.r15,kept160_0.sp⟩
  have p161 : At a u161 669 := by
    refine c161.atPC ?_
    change s.rip + 4 = _
    rw [p160.pc,BitVec.add_assoc]
    rfl
  have b161 : u161.regs.r12 = a.b.output := q.state.output
  have cell161_0 : LimitCell a.b.answer (a.b.output + 8) := by
    exact outputCell e.geometry 8 (by decide) (by decide)
  have pos161_0 : u161.regs.r12 + 8 = (a.b.output + 8) := by
    rw [b161]
    all_goals simp [BitVec.add_assoc]
  have val161_0 : u161.regs.rsi = BitVec.ofNat 64 next := q.state.next
  let mid161_0 := storeMem u161 (u161.regs.r12 + 8) (u161.regs.rsi)
  have kept161_0 : Epilogue a (written (written (m) a.b.output (BitVec.ofNat 64 error)) (a.b.output + 8) (BitVec.ofNat 64 next)) mid161_0 := by
    unfold mid161_0
    rw [pos161_0,val161_0]
    exact c161.store e (.inr cell161_0.hit) _
  let u162 := op4989742408 u161
  have r161 := site161 e p161
  have c162 : Epilogue a (written (written (m) a.b.output (BitVec.ofNat 64 error)) (a.b.output + 8) (BitVec.ofNat 64 next)) u162 := ⟨kept161_0.frame,kept161_0.view,kept161_0.spill,kept161_0.live,kept161_0.ambient,kept161_0.r14,kept161_0.r15,kept161_0.sp⟩
  have p162 : At a u162 674 := by
    refine c162.atPC ?_
    change u161.rip + 5 = _
    rw [p161.pc,BitVec.add_assoc]
    rfl
  have run := r160.append (r161)
  refine ⟨u162,?_,c162,p162⟩
  simpa [observe,publishLog,List.cons_append,List.nil_append,p160.pc,p161.pc,b160,b161,Ea.addr,Ea.offset,Regs.get,Size.bytes] using run

end Quic.FrameNewCid.X86_64
