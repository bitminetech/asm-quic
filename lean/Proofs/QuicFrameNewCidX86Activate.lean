import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidX86Commit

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

def activateLog (p : Buffers) : List Event :=
  [⟨p.entry + 344, 4, [(.read, slotBase p + 72, 8)]⟩,
   ⟨p.entry + 348, 6, []⟩,
   ⟨p.entry + 354, 4, [(.write, slotBase p + 72, 8)]⟩]

theorem activateToken (e : Loaded load a) {h : Prefix} {d : Controls} {id flag : Nat} {m : Bytes}
    (hf : slotWord a.b m 72 = flag)
    (q : Planned a h d id m s) (p89 : At a s 344) :
    ∃ t, Runs a (activateLog a.b) s t ∧
      Planned a h d id (saveWord a.b m 72 (flag ||| 65536)) t ∧ At a t 358 := by
  have c := q.base
  have src89 : s.regs.rbx = slotBase a.b := q.conn
  have input89_0 : LimitCell a.b.arena (slotBase a.b + 72) := e.geometry.slot_cell 72 (by decide) (by decide)
  have word89_0 : wordAt (bytes s.mem) (slotBase a.b + 72) = BitVec.ofNat 64 flag := by
    have eq := c.view.slot_read e.geometry 72 (by decide)
    rw [hf] at eq
    exact eq
  have readPtr89_0 : s.regs.rbx + 72 = (slotBase a.b + 72) := by
    rw [src89]
    all_goals simp [BitVec.add_assoc]
  have got89_0 : s.mem.readSize .q (s.regs.rbx + 72) = BitVec.ofNat 64 flag := by
    rw [readPtr89_0]
    exact (read_word _ _ input89_0.fit).trans word89_0
  let u90 := op488b4348 s
  have r89 := site89 e p89
  have p90 : At a u90 348 := by
    refine ⟨?_,p89.live,p89.frame⟩
    change s.rip + 4 = _
    rw [p89.pc,BitVec.add_assoc]
    rfl
  let u91 := op480d00000100 u90
  have r90 := site90 e p90
  have p91 : At a u91 354 := by
    refine ⟨?_,p90.live,p90.frame⟩
    change u90.rip + 6 = _
    rw [p90.pc,BitVec.add_assoc]
    rfl
  have marked : u91.regs.rax = BitVec.ofNat 64 (flag ||| 65536) := by
    change s.mem.readSize .q (s.regs.rbx + 72) ||| 65536#64 = _
    rw [got89_0,BitVec.ofNat_or]
  have before : Epilogue a m u91 := ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩
  have b91 : u91.regs.rbx = slotBase a.b := q.conn
  have cell91_0 : LimitCell a.b.arena (slotBase a.b + 72) := by
    exact e.geometry.slot_cell 72 (by decide) (by decide)
  have pos91_0 : u91.regs.rbx + 72 = (slotBase a.b + 72) := by
    rw [b91]
    all_goals simp [BitVec.add_assoc]
  have val91_0 : u91.regs.rax = BitVec.ofNat 64 (flag ||| 65536) := marked
  let mid91_0 := storeMem u91 (u91.regs.rbx + 72) (u91.regs.rax)
  have kept91_0 : Epilogue a (written (m) (slotBase a.b + 72) (BitVec.ofNat 64 (flag ||| 65536))) mid91_0 := by
    unfold mid91_0
    rw [pos91_0,val91_0]
    exact before.store e (.inl cell91_0.hit) _
  let u92 := op48894348 u91
  have r91 := site91 e p91
  have c92 : Epilogue a (written (m) (slotBase a.b + 72) (BitVec.ofNat 64 (flag ||| 65536))) u92 := ⟨kept91_0.frame,kept91_0.view,kept91_0.spill,kept91_0.live,kept91_0.ambient,kept91_0.r14,kept91_0.r15,kept91_0.sp⟩
  have p92 : At a u92 358 := by
    refine c92.atPC ?_
    change u91.rip + 4 = _
    rw [p91.pc,BitVec.add_assoc]
    rfl
  have run := r89.append (r90.append (r91))
  refine ⟨u92,?_,⟨c92,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,p92⟩
  simpa [observe,activateLog,List.cons_append,List.nil_append,p89.pc,p90.pc,p91.pc,src89,b91,Ea.addr,Ea.offset,Regs.get,Size.bytes] using run

end Quic.FrameNewCid.X86_64
