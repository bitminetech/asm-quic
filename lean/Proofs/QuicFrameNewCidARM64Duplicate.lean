import Proofs.QuicOnCRARM64Events
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64Queue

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
open Quic.DerTime.ARM64 (different)
open Quic.OnCR.ARM64 (eqCompare)

set_option maxHeartbeats 450000

def duplicateLiveLog (p : Buffers) : List Event :=
  [⟨p.entry + 444, 4, []⟩,
   ⟨p.entry + 448, 4, []⟩]

theorem duplicateLive (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p111 : At a s 444) :
    ∃ t, Runs a (duplicateLiveLog a.b) s t ∧ Choices a h d t ∧
      At a t (if h.seq = d.inUse then 560 else 452) := by
  have c := q.base
  have same : BitVec.ofNat 64 (h.seq) = BitVec.ofNat 64 (d.inUse) ↔ h.seq = d.inUse :=
    same64 (Nat.lt_trans z.seqBound (by decide)) ((hd ▸ entryLiveBound a : d.inUse < 2^64))
  let u112 := opeb0402df s
  have r111 := site111 e p111
  have p112 : At a u112 448 := by
    refine ⟨?_,p111.live,p111.frame⟩
    change s.pc + 4 = _
    rw [p111.pc,BitVec.add_assoc]
    rfl
  have bit : ConditionHolds .EQ u112.pstate = decide (h.seq = d.inUse) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 22) (~~~(reg s 4)) true).2 = _
    rw [eqCompare,q.seq,q.live]
    exact decide_eq_decide.mpr same
  have r112 := site112 e p112
  have run := r111.append (r112)
  let t := {u112 with pc := (buffers a).entry + BitVec.ofNat 64 (if h.seq = d.inUse then 560 else 452)}
  have eq : op54000380 u112 = t := by
    unfold op54000380 t
    rw [bit,p112.pc]
    by_cases b : h.seq = d.inUse <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,duplicateLiveLog,List.cons_append,List.nil_append] using run

def duplicateSpareLog (p : Buffers) : List Event :=
  [⟨p.entry + 452, 4, []⟩,
   ⟨p.entry + 456, 4, []⟩]

theorem duplicateSpare (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p113 : At a s 452) :
    ∃ t, Runs a (duplicateSpareLog a.b) s t ∧ Choices a h d t ∧
      At a t (if h.seq = d.extra then 560 else 460) := by
  have c := q.base
  have same : BitVec.ofNat 64 (h.seq) = BitVec.ofNat 64 (d.extra) ↔ h.seq = d.extra :=
    same64 (Nat.lt_trans z.seqBound (by decide)) ((hd ▸ entrySpareBound a : d.extra < 2^64))
  let u114 := opeb0502df s
  have r113 := site113 e p113
  have p114 : At a u114 456 := by
    refine ⟨?_,p113.live,p113.frame⟩
    change s.pc + 4 = _
    rw [p113.pc,BitVec.add_assoc]
    rfl
  have bit : ConditionHolds .EQ u114.pstate = decide (h.seq = d.extra) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 22) (~~~(reg s 5)) true).2 = _
    rw [eqCompare,q.seq,q.spare]
    exact decide_eq_decide.mpr same
  have r114 := site114 e p114
  have run := r113.append (r114)
  let t := {u114 with pc := (buffers a).entry + BitVec.ofNat 64 (if h.seq = d.extra then 560 else 460)}
  have eq : op54000340 u114 = t := by
    unfold op54000340 t
    rw [bit,p114.pc]
    by_cases b : h.seq = d.extra <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,duplicateSpareLog,List.cons_append,List.nil_append] using run

def emptySpareLog (p : Buffers) : List Event :=
  [⟨p.entry + 460, 4, []⟩,
   ⟨p.entry + 464, 4, []⟩]

theorem emptySpare (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p115 : At a s 460) :
    ∃ t, Runs a (emptySpareLog a.b) s t ∧ Choices a h d t ∧
      At a t (if d.extra = absent then 472 else 468) := by
  have c := q.base
  have same : BitVec.ofNat 64 (d.extra) = BitVec.ofNat 64 (absent) ↔ d.extra = absent :=
    same64 ((hd ▸ entrySpareBound a : d.extra < 2^64)) (by decide)
  let u116 := opb10004bf s
  have r115 := site115 e p115
  have p116 : At a u116 464 := by
    refine ⟨?_,p115.live,p115.frame⟩
    change s.pc + 4 = _
    rw [p115.pc,BitVec.add_assoc]
    rfl
  have bit : ConditionHolds .EQ u116.pstate = decide (d.extra = absent) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 5) 1 false).2 = _
    rw [cmnAbsent,q.spare]
    exact decide_eq_decide.mpr same
  have r116 := site116 e p116
  have run := r115.append (r116)
  let t := {u116 with pc := (buffers a).entry + BitVec.ofNat 64 (if d.extra = absent then 472 else 468)}
  have eq : op54000040 u116 = t := by
    unfold op54000040 t
    rw [bit,p116.pc]
    by_cases b : d.extra = absent <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,emptySpareLog,List.cons_append,List.nil_append] using run

end Quic.FrameNewCid.ARM64
