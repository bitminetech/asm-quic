import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64CopyRun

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

variable {h : Prefix} {d : Controls} {id off : Nat} {m : Bytes}

def idStartLog (p : Buffers) : List Event :=
  [⟨p.entry + 496, 4, []⟩,
   ⟨p.entry + 500, 4, []⟩]

theorem idStart (e : Loaded load a)
    (q : Destination a h d id m off s) (p124 : At a s 496) :
    ∃ t, Runs a (idStartLog a.b) s t ∧
      Moving a h d id m (h.cursor+1) (off+8) h.size 0 t ∧ At a t 504 := by
  have z := q.plan
  have c := z.base
  let u125 := op91002108 s
  have r124 := site124 e p124
  have p125 : At a u125 500 := by
    refine ⟨?_,p124.live,p124.frame⟩
    change s.pc + 4 = _
    rw [p124.pc,BitVec.add_assoc]
    rfl
  let u126 := opd2800009 u125
  have r125 := site125 e p125
  have p126 : At a u126 504 := by
    refine ⟨?_,p125.live,p125.frame⟩
    change u125.pc + 4 = _
    rw [p125.pc,BitVec.add_assoc]
    rfl
  have run := r124.append (r125)
  refine ⟨u126,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,z.conn,z.output,z.next,z.prior,z.queued,z.src,?_,z.len,rfl⟩,p126⟩
  · simpa only [observe,idStartLog,List.cons_append,List.nil_append] using run
  · change reg s 8 + 8 = _
    simp only [q.dst,slotByte,BitVec.ofNat_add,BitVec.add_assoc]
    all_goals rfl

def tokenStartLog (p : Buffers) : List Event :=
  [⟨p.entry + 524, 4, []⟩,
   ⟨p.entry + 528, 4, []⟩,
   ⟨p.entry + 532, 4, []⟩,
   ⟨p.entry + 536, 4, []⟩]

theorem tokenStart (e : Loaded load a)
    (q : Moving a h d id m (h.cursor+1) (off+8) h.size h.size s) (p131 : At a s 524) :
    ∃ t, Runs a (tokenStartLog a.b) s t ∧
      Moving a h d id m (h.cursor+1+h.size) (off+40) 16 0 t ∧ At a t 540 := by
  have z := q
  have c := z.base
  let u132 := op8b030294 s
  have r131 := site131 e p131
  have p132 : At a u132 528 := by
    refine ⟨?_,p131.live,p131.frame⟩
    change s.pc + 4 = _
    rw [p131.pc,BitVec.add_assoc]
    rfl
  let u133 := op91008108 u132
  have r132 := site132 e p132
  have p133 : At a u133 532 := by
    refine ⟨?_,p132.live,p132.frame⟩
    change u132.pc + 4 = _
    rw [p132.pc,BitVec.add_assoc]
    rfl
  let u134 := opd2800009 u133
  have r133 := site133 e p133
  have p134 : At a u134 536 := by
    refine ⟨?_,p133.live,p133.frame⟩
    change u133.pc + 4 = _
    rw [p133.pc,BitVec.add_assoc]
    rfl
  let u135 := opd2800203 u134
  have r134 := site134 e p134
  have p135 : At a u135 540 := by
    refine ⟨?_,p134.live,p134.frame⟩
    change u134.pc + 4 = _
    rw [p134.pc,BitVec.add_assoc]
    rfl
  have run := r131.append (r132.append (r133.append (r134)))
  refine ⟨u135,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,z.conn,z.output,z.next,z.prior,z.queued,?_,?_,rfl,rfl⟩,p135⟩
  · simpa only [observe,tokenStartLog,List.cons_append,List.nil_append] using run
  · change reg s 20 + reg s 3 = _
    simp only [q.src,q.len,relativeAddress,BitVec.ofNat_add,BitVec.add_assoc]
  · change reg s 8 + 32 = _
    simp only [q.dst,slotByte,BitVec.ofNat_add,BitVec.add_assoc]
    all_goals rfl

end Quic.FrameNewCid.ARM64
