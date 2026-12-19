import Proofs.QuicFrameNewCidIntent
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64Plan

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

def Endpoint (a : Invocation os) (h : Prefix) (d : Controls) (s : State) : Intent → Prop
  | .protocol => CheckLength a h d s ∧ At a s 572
  | .limit => Planned a h d d.queued (original a) s ∧ At a s 580
  | .keep id => Planned a h d id (original a) s ∧ At a s 560
  | .removeCurrent => Planned a h d d.inUse (original a) s ∧ At a s 328
  | .removeSpare => Planned a h d d.extra (original a) s ∧ At a s 424
  | .fillSpare => Planned a h d d.queued (original a) s ∧ At a s 472

def skipToKeepLog (p : Buffers) : List Event :=
  [⟨p.entry + 288, 4, []⟩]

theorem skipToKeep (e : Loaded load a) {h : Prefix} {d : Controls} {m : Bytes} {id : Nat}
    (q : Planned a h d id m s) (p72 : At a s 288) :
    ∃ t, Runs a (skipToKeepLog a.b) s t ∧ Planned a h d id m t ∧ At a t 560 := by
  have c := q.base
  have run := site72 e p72
  refine ⟨op14000044 s,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,?_,c.live,c.frame⟩
  · simpa only [observe,skipToKeepLog,List.cons_append,List.nil_append] using run
  · change s.pc + 272 = _
    rw [p72.pc,BitVec.add_assoc]
    rfl

def skipToLimitLog (p : Buffers) : List Event :=
  [⟨p.entry + 468, 4, []⟩]

theorem skipToLimit (e : Loaded load a) {h : Prefix} {d : Controls} {m : Bytes} {id : Nat}
    (q : Planned a h d id m s) (p117 : At a s 468) :
    ∃ t, Runs a (skipToLimitLog a.b) s t ∧ Planned a h d id m t ∧ At a t 580 := by
  have c := q.base
  have run := site117 e p117
  refine ⟨op1400001c s,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,?_,c.live,c.frame⟩
  · simpa only [observe,skipToLimitLog,List.cons_append,List.nil_append] using run
  · change s.pc + 112 = _
    rw [p117.pc,BitVec.add_assoc]
    rfl

def skipToFillLog (p : Buffers) : List Event :=
  [⟨p.entry + 392, 4, []⟩]

theorem skipToFill (e : Loaded load a) {h : Prefix} {d : Controls} {m : Bytes} {id : Nat}
    (q : Planned a h d id m s) (p98 : At a s 392) :
    ∃ t, Runs a (skipToFillLog a.b) s t ∧ Planned a h d id m t ∧ At a t 472 := by
  have c := q.base
  have run := site98 e p98
  refine ⟨op14000014 s,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,?_,c.live,c.frame⟩
  · simpa only [observe,skipToFillLog,List.cons_append,List.nil_append] using run
  · change s.pc + 80 = _
    rw [p98.pc,BitVec.add_assoc]
    rfl

def afterClearLog (p : Buffers) : List Event :=
  [⟨p.entry + 440, 4, []⟩]

theorem afterClear (e : Loaded load a) {h : Prefix} {d : Controls} {m : Bytes} {id : Nat}
    (q : Planned a h d id m s) (p110 : At a s 440) :
    ∃ t, Runs a (afterClearLog a.b) s t ∧ Planned a h d id m t ∧ At a t 560 := by
  have c := q.base
  have run := site110 e p110
  refine ⟨op1400001e s,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,?_,c.live,c.frame⟩
  · simpa only [observe,afterClearLog,List.cons_append,List.nil_append] using run
  · change s.pc + 120 = _
    rw [p110.pc,BitVec.add_assoc]
    rfl

end Quic.FrameNewCid.ARM64
