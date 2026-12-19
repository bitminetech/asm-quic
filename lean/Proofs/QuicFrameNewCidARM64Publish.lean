import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64Writes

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

structure Committing (a : Invocation os) (h : Prefix) (d : Controls) (queued : Nat) (m : Bytes) (s : State) : Prop where
  base : Epilogue a m s
  conn : reg s 19 = slotBase a.b
  output : reg s 21 = a.b.output
  next : reg s 1 = BitVec.ofNat 64 (h.cursor+1+h.size+16)
  prior : reg s 6 = BitVec.ofNat 64 (max d.floor h.prior)
  queued : reg s 2 = BitVec.ofNat 64 queued

theorem Planned.committing {m : Bytes} {h : Prefix} {d : Controls} {id : Nat}
    (q : Planned a h d id m s) : Committing a h d id m s :=
  ⟨q.base,q.conn,q.output,q.next,q.prior,q.queued⟩

structure Outcome (a : Invocation os) (m : Bytes) (next : Nat) (s : State) : Prop where
  base : Epilogue a m s
  output : reg s 21 = a.b.output
  next : reg s 1 = BitVec.ofNat 64 next

structure Reply (a : Invocation os) (m : Bytes) (next error : Nat) (s : State) : Prop where
  state : Outcome a m next s
  error : reg s 7 = BitVec.ofNat 64 error

def saveFloorLog (p : Buffers) : List Event :=
  [⟨p.entry + 560, 4, [(.write, slotBase p + 216, 16)]⟩]

theorem saveFloor (e : Loaded load a) {m : Bytes} {h : Prefix} {d : Controls} {id : Nat}
    (q : Committing a h d id m s) (p140 : At a s 560) :
    ∃ t, Runs a (saveFloorLog a.b) s t ∧ Outcome a (saveDecision a.b m (max d.floor h.prior) id) (h.cursor+1+h.size+16) t ∧ At a t 564 := by
  have c := q.base
  have b140 : reg s 19 = slotBase a.b := q.conn
  have cell140_0 : LimitCell a.b.arena (slotBase a.b + 216) := by
    exact e.geometry.slot_cell 216 (by decide) (by decide)
  have pos140_0 : reg s 19 + 216 = (slotBase a.b + 216) := by
    rw [b140]
    all_goals simp [BitVec.add_assoc]
  have permit140_0 : s.mem.canWrite (reg s 19 + 216) 8 = true := by
    rw [pos140_0]
    exact p140.frame.arenaWrite e cell140_0.hit
  have val140_0 : reg s 6 = BitVec.ofNat 64 (max d.floor h.prior) := q.prior
  let mid140_0 := storeMem s (reg s 19 + 216) (reg s 6)
  have kept140_0 : Epilogue a (written (m) (slotBase a.b + 216) (BitVec.ofNat 64 (max d.floor h.prior))) mid140_0 := by
    unfold mid140_0
    rw [pos140_0,val140_0]
    exact c.store e (.inl cell140_0.hit) _
  have cell140_1 : LimitCell a.b.arena (slotBase a.b + 224) := by
    exact e.geometry.slot_cell 224 (by decide) (by decide)
  have pos140_1 : reg s 19 + 216 + 8 = (slotBase a.b + 224) := by
    rw [b140]
    all_goals simp [BitVec.add_assoc]
  have permit140_1 : s.mem.canWrite (reg s 19 + 216 + 8) 8 = true := by
    rw [pos140_1]
    exact p140.frame.arenaWrite e cell140_1.hit
  have val140_1 : reg s 2 = BitVec.ofNat 64 id := q.queued
  let mid140_1 := storeMem mid140_0 (reg s 19 + 216 + 8) (reg s 2)
  have kept140_1 : Epilogue a (written (written (m) (slotBase a.b + 216) (BitVec.ofNat 64 (max d.floor h.prior))) (slotBase a.b + 224) (BitVec.ofNat 64 id)) mid140_1 := by
    unfold mid140_1
    rw [pos140_1,val140_1]
    exact kept140_0.store e (.inl cell140_1.hit) _
  let u141 := opa90d8a66 s
  have r140 := site140 e p140 permit140_0 permit140_1
  have c141 : Epilogue a (written (written (m) (slotBase a.b + 216) (BitVec.ofNat 64 (max d.floor h.prior))) (slotBase a.b + 224) (BitVec.ofNat 64 id)) u141 := ⟨kept140_1.frame,kept140_1.view,kept140_1.spill,kept140_1.live,kept140_1.vector,kept140_1.thread,kept140_1.fpsr,kept140_1.reserved,kept140_1.x25,kept140_1.x26,kept140_1.x27,kept140_1.x28,kept140_1.sp⟩
  have p141 : At a u141 564 := by
    refine c141.atPC ?_
    change s.pc + 4 = _
    rw [p140.pc,BitVec.add_assoc]
    rfl
  have run := r140
  refine ⟨u141,?_,⟨c141,q.output,q.next⟩,p141⟩
  simpa only [observe,saveFloorLog,List.cons_append,List.nil_append,b140] using run

def publishLog (p : Buffers) : List Event :=
  [⟨p.entry + 584, 4, [(.write, p.output, 16)]⟩]

theorem publish (e : Loaded load a) {m : Bytes} {next error : Nat}
    (q : Reply a m next error s) (p146 : At a s 584) :
    ∃ t, Runs a (publishLog a.b) s t ∧ Epilogue a (report a.b m error next) t ∧ At a t 588 := by
  have c := q.state.base
  have b146 : reg s 21 = a.b.output := q.state.output
  have cell146_0 : LimitCell a.b.answer a.b.output := by
    simpa using outputCell e.geometry 0 (by decide) (by decide)
  have pos146_0 : reg s 21 = a.b.output := by
    rw [b146]
    all_goals simp [BitVec.add_assoc]
  have permit146_0 : s.mem.canWrite (reg s 21) 8 = true := by
    rw [pos146_0]
    exact p146.frame.write e _ _ (.inl cell146_0.hit)
  have val146_0 : reg s 7 = BitVec.ofNat 64 error := q.error
  let mid146_0 := storeMem s (reg s 21) (reg s 7)
  have kept146_0 : Epilogue a (written (m) a.b.output (BitVec.ofNat 64 error)) mid146_0 := by
    unfold mid146_0
    rw [pos146_0,val146_0]
    exact c.store e (.inr cell146_0.hit) _
  have cell146_1 : LimitCell a.b.answer (a.b.output + 8) := by
    exact outputCell e.geometry 8 (by decide) (by decide)
  have pos146_1 : reg s 21 + 8 = (a.b.output + 8) := by
    rw [b146]
    all_goals simp [BitVec.add_assoc]
  have permit146_1 : s.mem.canWrite (reg s 21 + 8) 8 = true := by
    rw [pos146_1]
    exact p146.frame.write e _ _ (.inl cell146_1.hit)
  have val146_1 : reg s 1 = BitVec.ofNat 64 next := q.state.next
  let mid146_1 := storeMem mid146_0 (reg s 21 + 8) (reg s 1)
  have kept146_1 : Epilogue a (written (written (m) a.b.output (BitVec.ofNat 64 error)) (a.b.output + 8) (BitVec.ofNat 64 next)) mid146_1 := by
    unfold mid146_1
    rw [pos146_1,val146_1]
    exact kept146_0.store e (.inr cell146_1.hit) _
  let u147 := opa90006a7 s
  have r146 := site146 e p146 permit146_0 permit146_1
  have c147 : Epilogue a (written (written (m) a.b.output (BitVec.ofNat 64 error)) (a.b.output + 8) (BitVec.ofNat 64 next)) u147 := ⟨kept146_1.frame,kept146_1.view,kept146_1.spill,kept146_1.live,kept146_1.vector,kept146_1.thread,kept146_1.fpsr,kept146_1.reserved,kept146_1.x25,kept146_1.x26,kept146_1.x27,kept146_1.x28,kept146_1.sp⟩
  have p147 : At a u147 588 := by
    refine c147.atPC ?_
    change s.pc + 4 = _
    rw [p146.pc,BitVec.add_assoc]
    rfl
  have run := r146
  refine ⟨u147,?_,c147,p147⟩
  simpa only [observe,publishLog,List.cons_append,List.nil_append,b146] using run

end Quic.FrameNewCid.ARM64
