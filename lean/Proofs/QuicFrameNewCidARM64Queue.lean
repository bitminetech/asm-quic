import Proofs.QuicOnCRARM64Events
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64Compare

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

theorem cmnAbsent (x : Address) :
    ConditionHolds .EQ (AddWithCarry64 x 1 false).2 = decide (x = BitVec.ofNat 64 absent) := by
  have h : (AddWithCarry64 x 1 false).2.z = (x + 1#64 == 0#64) := by
    change (((0#65 + (1#65 + x.setWidth 65)).setWidth 64) == 0#64) = _
    simp [BitVec.setWidth_add, BitVec.add_comm]
  change (AddWithCarry64 x 1 false).2.z = _
  rw [h]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro a
    have k := congrArg (fun t => t - 1#64) a
    simp only [BitVec.add_sub_cancel] at k
    exact k
  · intro a; rw [a]; rfl

def emptyForSeqLog (p : Buffers) : List Event :=
  [⟨p.entry + 268, 4, []⟩,
   ⟨p.entry + 272, 4, []⟩]

theorem emptyForSeq (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p67 : At a s 268) :
    ∃ t, Runs a (emptyForSeqLog a.b) s t ∧ Choices a h d t ∧
      At a t (if d.queued = absent then 284 else 276) := by
  have c := q.base
  have same : BitVec.ofNat 64 (d.queued) = BitVec.ofNat 64 (absent) ↔ d.queued = absent :=
    same64 ((hd ▸ entryQueuedBound a : d.queued < 2^64)) (by decide)
  let u68 := opb100045f s
  have r67 := site67 e p67
  have p68 : At a u68 272 := by
    refine ⟨?_,p67.live,p67.frame⟩
    change s.pc + 4 = _
    rw [p67.pc,BitVec.add_assoc]
    rfl
  have bit : ConditionHolds .EQ u68.pstate = decide (d.queued = absent) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 2) 1 false).2 = _
    rw [cmnAbsent,q.queued]
    exact decide_eq_decide.mpr same
  have r68 := site68 e p68
  have run := r67.append (r68)
  let t := {u68 with pc := (buffers a).entry + BitVec.ofNat 64 (if d.queued = absent then 284 else 276)}
  have eq : op54000060 u68 = t := by
    unfold op54000060 t
    rw [bit,p68.pc]
    by_cases b : d.queued = absent <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,emptyForSeqLog,List.cons_append,List.nil_append] using run

def conflictSeqLog (p : Buffers) : List Event :=
  [⟨p.entry + 276, 4, []⟩,
   ⟨p.entry + 280, 4, []⟩]

theorem conflictSeq (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p69 : At a s 276) :
    ∃ t, Runs a (conflictSeqLog a.b) s t ∧ Choices a h d t ∧
      At a t (if d.queued ≠ h.seq then 580 else 284) := by
  have c := q.base
  have same : BitVec.ofNat 64 (d.queued) = BitVec.ofNat 64 (h.seq) ↔ d.queued = h.seq :=
    same64 ((hd ▸ entryQueuedBound a : d.queued < 2^64)) (Nat.lt_trans z.seqBound (by decide))
  let u70 := opeb16005f s
  have r69 := site69 e p69
  have p70 : At a u70 280 := by
    refine ⟨?_,p69.live,p69.frame⟩
    change s.pc + 4 = _
    rw [p69.pc,BitVec.add_assoc]
    rfl
  have bit : ConditionHolds .NE u70.pstate = decide (d.queued ≠ h.seq) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 2) (~~~(reg s 22)) true).2 = _
    rw [different,q.queued,q.seq]
    exact decide_eq_decide.mpr (not_congr same)
  have r70 := site70 e p70
  have run := r69.append (r70)
  let t := {u70 with pc := (buffers a).entry + BitVec.ofNat 64 (if d.queued ≠ h.seq then 580 else 284)}
  have eq : op54000961 u70 = t := by
    unfold op54000961 t
    rw [bit,p70.pc]
    by_cases b : d.queued ≠ h.seq <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,conflictSeqLog,List.cons_append,List.nil_append] using run

def emptyForLiveLog (p : Buffers) : List Event :=
  [⟨p.entry + 308, 4, []⟩,
   ⟨p.entry + 312, 4, []⟩]

theorem emptyForLive (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p77 : At a s 308) :
    ∃ t, Runs a (emptyForLiveLog a.b) s t ∧ Choices a h d t ∧
      At a t (if d.queued = absent then 324 else 316) := by
  have c := q.base
  have same : BitVec.ofNat 64 (d.queued) = BitVec.ofNat 64 (absent) ↔ d.queued = absent :=
    same64 ((hd ▸ entryQueuedBound a : d.queued < 2^64)) (by decide)
  let u78 := opb100045f s
  have r77 := site77 e p77
  have p78 : At a u78 312 := by
    refine ⟨?_,p77.live,p77.frame⟩
    change s.pc + 4 = _
    rw [p77.pc,BitVec.add_assoc]
    rfl
  have bit : ConditionHolds .EQ u78.pstate = decide (d.queued = absent) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 2) 1 false).2 = _
    rw [cmnAbsent,q.queued]
    exact decide_eq_decide.mpr same
  have r78 := site78 e p78
  have run := r77.append (r78)
  let t := {u78 with pc := (buffers a).entry + BitVec.ofNat 64 (if d.queued = absent then 324 else 316)}
  have eq : op54000060 u78 = t := by
    unfold op54000060 t
    rw [bit,p78.pc]
    by_cases b : d.queued = absent <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,emptyForLiveLog,List.cons_append,List.nil_append] using run

def conflictLiveLog (p : Buffers) : List Event :=
  [⟨p.entry + 316, 4, []⟩,
   ⟨p.entry + 320, 4, []⟩]

theorem conflictLive (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p79 : At a s 316) :
    ∃ t, Runs a (conflictLiveLog a.b) s t ∧ Choices a h d t ∧
      At a t (if d.queued ≠ d.inUse then 580 else 324) := by
  have c := q.base
  have same : BitVec.ofNat 64 (d.queued) = BitVec.ofNat 64 (d.inUse) ↔ d.queued = d.inUse :=
    same64 ((hd ▸ entryQueuedBound a : d.queued < 2^64)) ((hd ▸ entryLiveBound a : d.inUse < 2^64))
  let u80 := opeb04005f s
  have r79 := site79 e p79
  have p80 : At a u80 320 := by
    refine ⟨?_,p79.live,p79.frame⟩
    change s.pc + 4 = _
    rw [p79.pc,BitVec.add_assoc]
    rfl
  have bit : ConditionHolds .NE u80.pstate = decide (d.queued ≠ d.inUse) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 2) (~~~(reg s 4)) true).2 = _
    rw [different,q.queued,q.live]
    exact decide_eq_decide.mpr (not_congr same)
  have r80 := site80 e p80
  have run := r79.append (r80)
  let t := {u80 with pc := (buffers a).entry + BitVec.ofNat 64 (if d.queued ≠ d.inUse then 580 else 324)}
  have eq : op54000821 u80 = t := by
    unfold op54000821 t
    rw [bit,p80.pc]
    by_cases b : d.queued ≠ d.inUse <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,conflictLiveLog,List.cons_append,List.nil_append] using run

def emptyForSpareLog (p : Buffers) : List Event :=
  [⟨p.entry + 404, 4, []⟩,
   ⟨p.entry + 408, 4, []⟩]

theorem emptyForSpare (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p101 : At a s 404) :
    ∃ t, Runs a (emptyForSpareLog a.b) s t ∧ Choices a h d t ∧
      At a t (if d.queued = absent then 420 else 412) := by
  have c := q.base
  have same : BitVec.ofNat 64 (d.queued) = BitVec.ofNat 64 (absent) ↔ d.queued = absent :=
    same64 ((hd ▸ entryQueuedBound a : d.queued < 2^64)) (by decide)
  let u102 := opb100045f s
  have r101 := site101 e p101
  have p102 : At a u102 408 := by
    refine ⟨?_,p101.live,p101.frame⟩
    change s.pc + 4 = _
    rw [p101.pc,BitVec.add_assoc]
    rfl
  have bit : ConditionHolds .EQ u102.pstate = decide (d.queued = absent) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 2) 1 false).2 = _
    rw [cmnAbsent,q.queued]
    exact decide_eq_decide.mpr same
  have r102 := site102 e p102
  have run := r101.append (r102)
  let t := {u102 with pc := (buffers a).entry + BitVec.ofNat 64 (if d.queued = absent then 420 else 412)}
  have eq : op54000060 u102 = t := by
    unfold op54000060 t
    rw [bit,p102.pc]
    by_cases b : d.queued = absent <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,emptyForSpareLog,List.cons_append,List.nil_append] using run

def conflictSpareLog (p : Buffers) : List Event :=
  [⟨p.entry + 412, 4, []⟩,
   ⟨p.entry + 416, 4, []⟩]

theorem conflictSpare (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p103 : At a s 412) :
    ∃ t, Runs a (conflictSpareLog a.b) s t ∧ Choices a h d t ∧
      At a t (if d.queued ≠ d.extra then 580 else 420) := by
  have c := q.base
  have same : BitVec.ofNat 64 (d.queued) = BitVec.ofNat 64 (d.extra) ↔ d.queued = d.extra :=
    same64 ((hd ▸ entryQueuedBound a : d.queued < 2^64)) ((hd ▸ entrySpareBound a : d.extra < 2^64))
  let u104 := opeb05005f s
  have r103 := site103 e p103
  have p104 : At a u104 416 := by
    refine ⟨?_,p103.live,p103.frame⟩
    change s.pc + 4 = _
    rw [p103.pc,BitVec.add_assoc]
    rfl
  have bit : ConditionHolds .NE u104.pstate = decide (d.queued ≠ d.extra) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 2) (~~~(reg s 5)) true).2 = _
    rw [different,q.queued,q.spare]
    exact decide_eq_decide.mpr (not_congr same)
  have r104 := site104 e p104
  have run := r103.append (r104)
  let t := {u104 with pc := (buffers a).entry + BitVec.ofNat 64 (if d.queued ≠ d.extra then 580 else 420)}
  have eq : op54000521 u104 = t := by
    unfold op54000521 t
    rw [bit,p104.pc]
    by_cases b : d.queued ≠ d.extra <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,conflictSpareLog,List.cons_append,List.nil_append] using run

end Quic.FrameNewCid.ARM64
