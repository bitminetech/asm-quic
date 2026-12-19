import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64Duplicate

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

structure Planned (a : Invocation os) (h : Prefix) (d : Controls) (queued : Nat) (m : Bytes) (s : State) : Prop where
  base : Epilogue a m s
  conn : reg s 19 = slotBase a.b
  src : reg s 20 = relativeAddress a.b.packet (h.cursor+1)
  output : reg s 21 = a.b.output
  next : reg s 1 = BitVec.ofNat 64 (h.cursor+1+h.size+16)
  seq : reg s 22 = BitVec.ofNat 64 h.seq
  prior : reg s 6 = BitVec.ofNat 64 (max d.floor h.prior)
  len : reg s 3 = BitVec.ofNat 64 h.size
  queued : reg s 2 = BitVec.ofNat 64 queued
  live : reg s 4 = BitVec.ofNat 64 d.inUse
  spare : reg s 5 = BitVec.ofNat 64 d.extra

theorem Choices.plan {h : Prefix} {d : Controls} (q : Choices a h d s) :
    Planned a h d d.queued (original a) s :=
  ⟨q.base,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩

theorem Retirement.floorReady {h : Prefix} {d : Controls} (q : Retirement a h d s)
    (le : d.floor ≤ h.prior) : Floored a h d s := by
  refine ⟨q.base,q.conn,q.src,q.output,q.next,q.seq,?_,q.len,q.queued⟩
  rw [Nat.max_eq_right le]
  exact q.prior

def raiseFloorLog (p : Buffers) : List Event :=
  [⟨p.entry + 248, 4, []⟩]

theorem raiseFloor (e : Loaded load a) {h : Prefix} {d : Controls}
    (lt : ¬ d.floor ≤ h.prior) (q : Retirement a h d s) (p62 : At a s 248) :
    ∃ t, Runs a (raiseFloorLog a.b) s t ∧ Floored a h d t ∧
      At a t 252 := by
  have c := q.base
  let u63 := opaa0703e6 s
  have r62 := site62 e p62
  have p63 : At a u63 252 := by
    refine ⟨?_,p62.live,p62.frame⟩
    change s.pc + 4 = _
    rw [p62.pc,BitVec.add_assoc]
    rfl
  have run := r62
  refine ⟨u63,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,?_,q.len,q.queued⟩,p63⟩
  · simpa only [observe,raiseFloorLog,List.cons_append,List.nil_append] using run
  · rw [Nat.max_eq_left (Nat.le_of_not_ge lt)]
    exact q.floor

def retireSeqLog (p : Buffers) : List Event :=
  [⟨p.entry + 284, 4, []⟩]

theorem retireSeq (e : Loaded load a) {h : Prefix} {d : Controls}
    (q : Choices a h d s) (p71 : At a s 284) :
    ∃ t, Runs a (retireSeqLog a.b) s t ∧ Planned a h d (h.seq) (original a) t ∧
      At a t 288 := by
  have c := q.base
  let u72 := opaa1603e2 s
  have r71 := site71 e p71
  have p72 : At a u72 288 := by
    refine ⟨?_,p71.live,p71.frame⟩
    change s.pc + 4 = _
    rw [p71.pc,BitVec.add_assoc]
    rfl
  have run := r71
  refine ⟨u72,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.seq,q.live,q.spare⟩,p72⟩
  · simpa only [observe,retireSeqLog,List.cons_append,List.nil_append] using run

def retireLiveLog (p : Buffers) : List Event :=
  [⟨p.entry + 324, 4, []⟩]

theorem retireLive (e : Loaded load a) {h : Prefix} {d : Controls}
    (q : Choices a h d s) (p81 : At a s 324) :
    ∃ t, Runs a (retireLiveLog a.b) s t ∧ Planned a h d (d.inUse) (original a) t ∧
      At a t 328 := by
  have c := q.base
  let u82 := opaa0403e2 s
  have r81 := site81 e p81
  have p82 : At a u82 328 := by
    refine ⟨?_,p81.live,p81.frame⟩
    change s.pc + 4 = _
    rw [p81.pc,BitVec.add_assoc]
    rfl
  have run := r81
  refine ⟨u82,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.live,q.live,q.spare⟩,p82⟩
  · simpa only [observe,retireLiveLog,List.cons_append,List.nil_append] using run

def retireSpareLog (p : Buffers) : List Event :=
  [⟨p.entry + 420, 4, []⟩]

theorem retireSpare (e : Loaded load a) {h : Prefix} {d : Controls}
    (q : Choices a h d s) (p105 : At a s 420) :
    ∃ t, Runs a (retireSpareLog a.b) s t ∧ Planned a h d (d.extra) (original a) t ∧
      At a t 424 := by
  have c := q.base
  let u106 := opaa0503e2 s
  have r105 := site105 e p105
  have p106 : At a u106 424 := by
    refine ⟨?_,p105.live,p105.frame⟩
    change s.pc + 4 = _
    rw [p105.pc,BitVec.add_assoc]
    rfl
  have run := r105
  refine ⟨u106,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.spare,q.live,q.spare⟩,p106⟩
  · simpa only [observe,retireSpareLog,List.cons_append,List.nil_append] using run

end Quic.FrameNewCid.ARM64
