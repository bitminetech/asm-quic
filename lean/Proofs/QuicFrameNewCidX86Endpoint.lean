import Proofs.QuicFrameNewCidIntent
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidX86Plan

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

def Endpoint (a : Invocation os) (h : Prefix) (d : Controls) (s : Cpu) : Intent → Prop
  | .protocol => CheckLength a h d s ∧ At a s 649
  | .limit => Planned a h d d.queued (original a) s ∧ At a s 658
  | .keep id => Planned a h d id (original a) s ∧ At a s 626
  | .removeCurrent => Planned a h d d.inUse (original a) s ∧ At a s 344
  | .removeSpare => Planned a h d d.extra (original a) s ∧ At a s 478
  | .fillSpare => Planned a h d d.queued (original a) s ∧ At a s 520

def skipToKeepLog (p : Buffers) : List Event :=
  [⟨p.entry + 303, 5, []⟩]

theorem skipToKeep (e : Loaded load a) {h : Prefix} {d : Controls} {m : Bytes} {id : Nat}
    (q : Planned a h d id m s) (p79 : At a s 303) :
    ∃ t, Runs a (skipToKeepLog a.b) s t ∧ Planned a h d id m t ∧ At a t 626 := by
  have c := q.base
  have ok : canonical (s.rip+5+318) = true := by
    rw [p79.pc,BitVec.add_assoc,BitVec.add_assoc]
    exact canonicalAt e (i := 626) (by decide)
  have run := site79 e p79 ok
  refine ⟨ope93e010000 s,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,?_,c.live,c.frame⟩
  · simpa only [observe,skipToKeepLog,List.cons_append,List.nil_append,p79.pc] using run
  · change s.rip+5+318 = _
    rw [p79.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl

def skipToLimitLog (p : Buffers) : List Event :=
  [⟨p.entry + 515, 5, []⟩]

theorem skipToLimit (e : Loaded load a) {h : Prefix} {d : Controls} {m : Bytes} {id : Nat}
    (q : Planned a h d id m s) (p130 : At a s 515) :
    ∃ t, Runs a (skipToLimitLog a.b) s t ∧ Planned a h d id m t ∧ At a t 658 := by
  have c := q.base
  have ok : canonical (s.rip+5+138) = true := by
    rw [p130.pc,BitVec.add_assoc,BitVec.add_assoc]
    exact canonicalAt e (i := 658) (by decide)
  have run := site130 e p130 ok
  refine ⟨ope98a000000 s,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,?_,c.live,c.frame⟩
  · simpa only [observe,skipToLimitLog,List.cons_append,List.nil_append,p130.pc] using run
  · change s.rip+5+138 = _
    rw [p130.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl

def skipToFillLog (p : Buffers) : List Event :=
  [⟨p.entry + 453, 2, []⟩]

theorem skipToFill (e : Loaded load a) {h : Prefix} {d : Controls} {m : Bytes} {id : Nat}
    (q : Planned a h d id m s) (p111 : At a s 453) :
    ∃ t, Runs a (skipToFillLog a.b) s t ∧ Planned a h d id m t ∧ At a t 520 := by
  have c := q.base
  have ok : canonical (s.rip+2+65) = true := by
    rw [p111.pc,BitVec.add_assoc,BitVec.add_assoc]
    exact canonicalAt e (i := 520) (by decide)
  have run := site111 e p111 ok
  refine ⟨opeb41 s,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,?_,c.live,c.frame⟩
  · simpa only [observe,skipToFillLog,List.cons_append,List.nil_append,p111.pc] using run
  · change s.rip+2+65 = _
    rw [p111.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl

def afterClearLog (p : Buffers) : List Event :=
  [⟨p.entry + 497, 2, []⟩]

theorem afterClear (e : Loaded load a) {h : Prefix} {d : Controls} {m : Bytes} {id : Nat}
    (q : Planned a h d id m s) (p123 : At a s 497) :
    ∃ t, Runs a (afterClearLog a.b) s t ∧ Planned a h d id m t ∧ At a t 626 := by
  have c := q.base
  have ok : canonical (s.rip+2+127) = true := by
    rw [p123.pc,BitVec.add_assoc,BitVec.add_assoc]
    exact canonicalAt e (i := 626) (by decide)
  have run := site123 e p123 ok
  refine ⟨opeb7f s,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,?_,c.live,c.frame⟩
  · simpa only [observe,afterClearLog,List.cons_append,List.nil_append,p123.pc] using run
  · change s.rip+2+127 = _
    rw [p123.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl

end Quic.FrameNewCid.X86_64
