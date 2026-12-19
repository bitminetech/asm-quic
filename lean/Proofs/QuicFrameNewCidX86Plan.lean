import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidX86Duplicate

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

structure Planned (a : Invocation os) (h : Prefix) (d : Controls) (queued : Nat) (m : Bytes) (s : Cpu) : Prop where
  base : Epilogue a m s
  conn : s.regs.rbx = slotBase a.b
  src : s.regs.rbp = relativeAddress a.b.packet (h.cursor+1)
  output : s.regs.r12 = a.b.output
  next : s.regs.rsi = BitVec.ofNat 64 (h.cursor+1+h.size+16)
  seq : s.regs.r13 = BitVec.ofNat 64 h.seq
  prior : s.regs.r9 = BitVec.ofNat 64 (max d.floor h.prior)
  len : s.regs.rcx = BitVec.ofNat 64 h.size
  queued : s.regs.rdx = BitVec.ofNat 64 queued
  live : s.regs.r8 = BitVec.ofNat 64 d.inUse
  spare : s.regs.r11 = BitVec.ofNat 64 d.extra

theorem Choices.plan {h : Prefix} {d : Controls} (q : Choices a h d s) :
    Planned a h d d.queued (original a) s :=
  ⟨q.base,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩

theorem Retirement.floorReady {h : Prefix} {d : Controls} (q : Retirement a h d s)
    (le : d.floor ≤ h.prior) : Floored a h d s := by
  refine ⟨q.base,q.conn,q.src,q.output,q.next,q.seq,?_,q.len,q.queued⟩
  rw [Nat.max_eq_right le]
  exact q.prior

def raiseFloorLog (p : Buffers) : List Event :=
  [⟨p.entry + 263, 3, []⟩]

theorem raiseFloor (e : Loaded load a) {h : Prefix} {d : Controls}
    (lt : ¬ d.floor ≤ h.prior) (q : Retirement a h d s) (p69 : At a s 263) :
    ∃ t, Runs a (raiseFloorLog a.b) s t ∧ Floored a h d t ∧
      At a t 266 := by
  have c := q.base
  let u70 := op4989c1 s
  have r69 := site69 e p69
  have p70 : At a u70 266 := by
    refine ⟨?_,p69.live,p69.frame⟩
    change s.rip + 3 = _
    rw [p69.pc,BitVec.add_assoc]
    rfl
  have run := r69
  refine ⟨u70,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,?_,q.len,q.queued⟩,p70⟩
  · simpa only [observe,raiseFloorLog,List.cons_append,List.nil_append,p69.pc] using run
  · rw [Nat.max_eq_left (Nat.le_of_not_ge lt)]
    exact q.floor

def retireSeqLog (p : Buffers) : List Event :=
  [⟨p.entry + 300, 3, []⟩]

theorem retireSeq (e : Loaded load a) {h : Prefix} {d : Controls}
    (q : Choices a h d s) (p78 : At a s 300) :
    ∃ t, Runs a (retireSeqLog a.b) s t ∧ Planned a h d (h.seq) (original a) t ∧
      At a t 303 := by
  have c := q.base
  let u79 := op4c89ea s
  have r78 := site78 e p78
  have p79 : At a u79 303 := by
    refine ⟨?_,p78.live,p78.frame⟩
    change s.rip + 3 = _
    rw [p78.pc,BitVec.add_assoc]
    rfl
  have run := r78
  refine ⟨u79,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.seq,q.live,q.spare⟩,p79⟩
  · simpa only [observe,retireSeqLog,List.cons_append,List.nil_append,p78.pc] using run

def retireLiveLog (p : Buffers) : List Event :=
  [⟨p.entry + 341, 3, []⟩]

theorem retireLive (e : Loaded load a) {h : Prefix} {d : Controls}
    (q : Choices a h d s) (p88 : At a s 341) :
    ∃ t, Runs a (retireLiveLog a.b) s t ∧ Planned a h d (d.inUse) (original a) t ∧
      At a t 344 := by
  have c := q.base
  let u89 := op4c89c2 s
  have r88 := site88 e p88
  have p89 : At a u89 344 := by
    refine ⟨?_,p88.live,p88.frame⟩
    change s.rip + 3 = _
    rw [p88.pc,BitVec.add_assoc]
    rfl
  have run := r88
  refine ⟨u89,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.live,q.live,q.spare⟩,p89⟩
  · simpa only [observe,retireLiveLog,List.cons_append,List.nil_append,p88.pc] using run

def retireSpareLog (p : Buffers) : List Event :=
  [⟨p.entry + 475, 3, []⟩]

theorem retireSpare (e : Loaded load a) {h : Prefix} {d : Controls}
    (q : Choices a h d s) (p118 : At a s 475) :
    ∃ t, Runs a (retireSpareLog a.b) s t ∧ Planned a h d (d.extra) (original a) t ∧
      At a t 478 := by
  have c := q.base
  let u119 := op4c89da s
  have r118 := site118 e p118
  have p119 : At a u119 478 := by
    refine ⟨?_,p118.live,p118.frame⟩
    change s.rip + 3 = _
    rw [p118.pc,BitVec.add_assoc]
    rfl
  have run := r118
  refine ⟨u119,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.spare,q.live,q.spare⟩,p119⟩
  · simpa only [observe,retireSpareLog,List.cons_append,List.nil_append,p118.pc] using run

end Quic.FrameNewCid.X86_64
