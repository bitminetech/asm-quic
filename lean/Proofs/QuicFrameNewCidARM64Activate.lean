import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64Commit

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

def activateLog (p : Buffers) : List Event :=
  [⟨p.entry + 328, 4, [(.read, slotBase p + 72, 8)]⟩,
   ⟨p.entry + 332, 4, []⟩,
   ⟨p.entry + 336, 4, [(.write, slotBase p + 72, 8)]⟩]

theorem activateToken (e : Loaded load a) {h : Prefix} {d : Controls} {id flag : Nat} {m : Bytes}
    (hf : slotWord a.b m 72 = flag)
    (q : Planned a h d id m s) (p82 : At a s 328) :
    ∃ t, Runs a (activateLog a.b) s t ∧
      Planned a h d id (saveWord a.b m 72 (flag ||| 65536)) t ∧ At a t 340 := by
  have c := q.base
  have src82 : reg s 19 = slotBase a.b := q.conn
  have input82_0 : LimitCell a.b.arena (slotBase a.b + 72) := e.geometry.slot_cell 72 (by decide) (by decide)
  have word82_0 : wordAt (bytes s.mem) (slotBase a.b + 72) = BitVec.ofNat 64 flag := by
    have eq := c.view.slot_read e.geometry 72 (by decide)
    rw [hf] at eq
    exact eq
  have readPtr82_0 : reg s 19 + 72 = (slotBase a.b + 72) := by
    rw [src82]
    all_goals simp [BitVec.add_assoc]
  have permitRead82_0 : s.mem.canRead (reg s 19 + 72) 8 = true := by
    rw [readPtr82_0]
    exact MemoryFrame.readable p82.frame _ _ (e.arenaRead _ _ input82_0.hit)
  have got82_0 : s.mem.read64 (reg s 19 + 72) = BitVec.ofNat 64 flag := by
    rw [readPtr82_0]
    exact (read_word _ _ input82_0.fit).trans word82_0
  let u83 := opf9402667 s
  have r82 := site82 e p82 permitRead82_0
  have p83 : At a u83 332 := by
    refine ⟨?_,p82.live,p82.frame⟩
    change s.pc + 4 = _
    rw [p82.pc,BitVec.add_assoc]
    rfl
  let u84 := opb27000e7 u83
  have r83 := site83 e p83
  have p84 : At a u84 336 := by
    refine ⟨?_,p83.live,p83.frame⟩
    change u83.pc + 4 = _
    rw [p83.pc,BitVec.add_assoc]
    rfl
  have marked : reg u84 7 = BitVec.ofNat 64 (flag ||| 65536) := by
    change s.mem.read64 (reg s 19 + 72) ||| 65536#64 = _
    rw [got82_0,BitVec.ofNat_or]
  have before : Epilogue a m u84 := ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩
  have b84 : reg u84 19 = slotBase a.b := q.conn
  have cell84_0 : LimitCell a.b.arena (slotBase a.b + 72) := by
    exact e.geometry.slot_cell 72 (by decide) (by decide)
  have pos84_0 : reg u84 19 + 72 = (slotBase a.b + 72) := by
    rw [b84]
    all_goals simp [BitVec.add_assoc]
  have permit84_0 : u84.mem.canWrite (reg u84 19 + 72) 8 = true := by
    rw [pos84_0]
    exact p84.frame.arenaWrite e cell84_0.hit
  have val84_0 : reg u84 7 = BitVec.ofNat 64 (flag ||| 65536) := marked
  let mid84_0 := storeMem u84 (reg u84 19 + 72) (reg u84 7)
  have kept84_0 : Epilogue a (written (m) (slotBase a.b + 72) (BitVec.ofNat 64 (flag ||| 65536))) mid84_0 := by
    unfold mid84_0
    rw [pos84_0,val84_0]
    exact before.store e (.inl cell84_0.hit) _
  let u85 := opf9002667 u84
  have r84 := site84 e p84 permit84_0
  have c85 : Epilogue a (written (m) (slotBase a.b + 72) (BitVec.ofNat 64 (flag ||| 65536))) u85 := ⟨kept84_0.frame,kept84_0.view,kept84_0.spill,kept84_0.live,kept84_0.vector,kept84_0.thread,kept84_0.fpsr,kept84_0.reserved,kept84_0.x25,kept84_0.x26,kept84_0.x27,kept84_0.x28,kept84_0.sp⟩
  have p85 : At a u85 340 := by
    refine c85.atPC ?_
    change u84.pc + 4 = _
    rw [p84.pc,BitVec.add_assoc]
    rfl
  have run := r82.append (r83.append (r84))
  refine ⟨u85,?_,⟨c85,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,p85⟩
  simpa only [observe,activateLog,List.cons_append,List.nil_append,src82,b84] using run

end Quic.FrameNewCid.ARM64
