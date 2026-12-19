import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64Directory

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

set_option maxHeartbeats 250000

structure Complete (h : Prefix) (stop : Nat) : Prop where
  seqBound : h.seq < 2^62
  fits : Fits h.seq h.prior h.cursor h.size stop

theorem Complete.priorBound {h : Prefix} {stop : Nat} (z : Complete h stop) :
    h.prior < 2^64 :=
  Nat.lt_of_le_of_lt z.fits.1 (Nat.lt_trans z.seqBound (by decide))

theorem entryLengthBound (a : Invocation os) : (entries a).length < 2^64 := by
  have small := slot_bound a.b (original a) 104
  rw [lengthWord] at small
  exact small

theorem entryQueuedBound (a : Invocation os) : (entries a).queued < 2^64 := by
  have small := slot_bound a.b (original a) 224
  rw [queuedWord] at small
  exact small

theorem entryFloorBound (a : Invocation os) : (entries a).floor < 2^64 := by
  have small := slot_bound a.b (original a) 216
  rw [floorWord] at small
  exact small

theorem entryLiveBound (a : Invocation os) : (entries a).inUse < 2^64 := by
  have small := slot_bound a.b (original a) 136
  rw [liveWord] at small
  exact small

theorem entrySpareBound (a : Invocation os) : (entries a).extra < 2^64 := by
  have small := slot_bound a.b (original a) 192
  rw [spareWord] at small
  exact small

theorem Complete.floorBound {h : Prefix} {stop : Nat} (z : Complete h stop)
    (a : Invocation os) : newFloor a h < 2^64 := by
  have h₁ := entryFloorBound a
  have h₂ := z.priorBound
  unfold newFloor
  omega

def zeroCIDLog (p : Buffers) : List Event :=
  [⟨p.entry + 228, 4, []⟩]

theorem zeroCID (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : CheckLength a h d s) (p57 : At a s 228) :
    ∃ t, Runs a (zeroCIDLog a.b) s t ∧ CheckLength a h d t ∧
      At a t (if d.length = 0 then 572 else 232) := by
  have c := q.base
  have zero : BitVec.ofNat 64 d.length = 0#64 ↔ d.length = 0 :=
    same64 ((hd ▸ entryLengthBound a : d.length < 2^64)) (y := 0) (by decide)
  have bit : (reg s 7 == 0#64) = decide (d.length = 0) := by
    apply Bool.eq_iff_iff.mpr; simp only [q.length,beq_iff_eq,zero,decide_eq_true_eq]
  have r57 := site57 e p57
  have run := r57
  let t := {s with pc := (buffers a).entry + BitVec.ofNat 64 (if d.length = 0 then 572 else 232)}
  have eq : opb4000ac7 s = t := by
    unfold opb4000ac7 t
    rw [bit,p57.pc]
    by_cases b : d.length = 0 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.length⟩,rfl,c.live,c.frame⟩
  simpa only [observe,zeroCIDLog,List.cons_append,List.nil_append] using run

def testFloorLog (p : Buffers) : List Event :=
  [⟨p.entry + 240, 4, []⟩,
   ⟨p.entry + 244, 4, []⟩]

theorem testFloor (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Retirement a h d s) (p60 : At a s 240) :
    ∃ t, Runs a (testFloorLog a.b) s t ∧ Retirement a h d t ∧
      At a t (if d.floor ≤ h.prior then 252 else 248) := by
  have c := q.base
  have left : (BitVec.ofNat 64 (h.prior)).toNat = h.prior := nat64 z.priorBound
  have right : (BitVec.ofNat 64 (d.floor)).toNat = d.floor := nat64 ((hd ▸ entryFloorBound a : d.floor < 2^64))
  let u61 := opeb0700df s
  have r60 := site60 e p60
  have p61 : At a u61 244 := by
    refine ⟨?_,p60.live,p60.frame⟩
    change s.pc + 4 = _
    rw [p60.pc,BitVec.add_assoc]
    rfl
  have bit : ConditionHolds .CS u61.pstate = decide (d.floor ≤ h.prior) := by
    change (compareFlags (reg s 6) (reg s 7)).c = _
    rw [compareCarry,q.prior,q.floor,left,right]
  have r61 := site61 e p61
  have run := r60.append (r61)
  let t := {u61 with pc := (buffers a).entry + BitVec.ofNat 64 (if d.floor ≤ h.prior then 252 else 248)}
  have eq : op54000042 u61 = t := by
    unfold op54000042 t
    rw [bit,p61.pc]
    by_cases b : d.floor ≤ h.prior <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.floor⟩,rfl,c.live,c.frame⟩
  simpa only [observe,testFloorLog,List.cons_append,List.nil_append] using run

def testSeqLog (p : Buffers) : List Event :=
  [⟨p.entry + 260, 4, []⟩,
   ⟨p.entry + 264, 4, []⟩]

theorem testSeq (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p65 : At a s 260) :
    ∃ t, Runs a (testSeqLog a.b) s t ∧ Choices a h d t ∧
      At a t (if max d.floor h.prior ≤ h.seq then 292 else 268) := by
  have c := q.base
  have left : (BitVec.ofNat 64 (h.seq)).toNat = h.seq := nat64 (Nat.lt_trans z.seqBound (by decide))
  have right : (BitVec.ofNat 64 (max d.floor h.prior)).toNat = max d.floor h.prior := nat64 ((by have v := z.floorBound a; unfold newFloor at v; rw [hd] at v; exact v : max d.floor h.prior < 2^64))
  let u66 := opeb0602df s
  have r65 := site65 e p65
  have p66 : At a u66 264 := by
    refine ⟨?_,p65.live,p65.frame⟩
    change s.pc + 4 = _
    rw [p65.pc,BitVec.add_assoc]
    rfl
  have bit : ConditionHolds .CS u66.pstate = decide (max d.floor h.prior ≤ h.seq) := by
    change (compareFlags (reg s 22) (reg s 6)).c = _
    rw [compareCarry,q.seq,q.prior,left,right]
  have r66 := site66 e p66
  have run := r65.append (r66)
  let t := {u66 with pc := (buffers a).entry + BitVec.ofNat 64 (if max d.floor h.prior ≤ h.seq then 292 else 268)}
  have eq : op540000e2 u66 = t := by
    unfold op540000e2 t
    rw [bit,p66.pc]
    by_cases b : max d.floor h.prior ≤ h.seq <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,testSeqLog,List.cons_append,List.nil_append] using run

def testLiveLog (p : Buffers) : List Event :=
  [⟨p.entry + 292, 4, []⟩,
   ⟨p.entry + 296, 4, []⟩]

theorem testLive (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p73 : At a s 292) :
    ∃ t, Runs a (testLiveLog a.b) s t ∧ Choices a h d t ∧
      At a t (if max d.floor h.prior ≤ d.inUse then 396 else 300) := by
  have c := q.base
  have left : (BitVec.ofNat 64 (d.inUse)).toNat = d.inUse := nat64 ((hd ▸ entryLiveBound a : d.inUse < 2^64))
  have right : (BitVec.ofNat 64 (max d.floor h.prior)).toNat = max d.floor h.prior := nat64 ((by have v := z.floorBound a; unfold newFloor at v; rw [hd] at v; exact v : max d.floor h.prior < 2^64))
  let u74 := opeb06009f s
  have r73 := site73 e p73
  have p74 : At a u74 296 := by
    refine ⟨?_,p73.live,p73.frame⟩
    change s.pc + 4 = _
    rw [p73.pc,BitVec.add_assoc]
    rfl
  have bit : ConditionHolds .CS u74.pstate = decide (max d.floor h.prior ≤ d.inUse) := by
    change (compareFlags (reg s 4) (reg s 6)).c = _
    rw [compareCarry,q.live,q.prior,left,right]
  have r74 := site74 e p74
  have run := r73.append (r74)
  let t := {u74 with pc := (buffers a).entry + BitVec.ofNat 64 (if max d.floor h.prior ≤ d.inUse then 396 else 300)}
  have eq : op54000322 u74 = t := by
    unfold op54000322 t
    rw [bit,p74.pc]
    by_cases b : max d.floor h.prior ≤ d.inUse <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,testLiveLog,List.cons_append,List.nil_append] using run

def testBothLog (p : Buffers) : List Event :=
  [⟨p.entry + 300, 4, []⟩,
   ⟨p.entry + 304, 4, []⟩]

theorem testBoth (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p75 : At a s 300) :
    ∃ t, Runs a (testBothLog a.b) s t ∧ Choices a h d t ∧
      At a t (if d.extra < max d.floor h.prior then 580 else 308) := by
  have c := q.base
  have left : (BitVec.ofNat 64 (d.extra)).toNat = d.extra := nat64 ((hd ▸ entrySpareBound a : d.extra < 2^64))
  have right : (BitVec.ofNat 64 (max d.floor h.prior)).toNat = max d.floor h.prior := nat64 ((by have v := z.floorBound a; unfold newFloor at v; rw [hd] at v; exact v : max d.floor h.prior < 2^64))
  let u76 := opeb0600bf s
  have r75 := site75 e p75
  have p76 : At a u76 304 := by
    refine ⟨?_,p75.live,p75.frame⟩
    change s.pc + 4 = _
    rw [p75.pc,BitVec.add_assoc]
    rfl
  have bit : ConditionHolds .CC u76.pstate = decide (d.extra < max d.floor h.prior) := by
    change (!(compareFlags (reg s 5) (reg s 6)).c) = _
    rw [compareCarry,q.spare,q.prior,left,right]
    apply Bool.eq_iff_iff.mpr
    simp
  have r76 := site76 e p76
  have run := r75.append (r76)
  let t := {u76 with pc := (buffers a).entry + BitVec.ofNat 64 (if d.extra < max d.floor h.prior then 580 else 308)}
  have eq : op540008a3 u76 = t := by
    unfold op540008a3 t
    rw [bit,p76.pc]
    by_cases b : d.extra < max d.floor h.prior <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,testBothLog,List.cons_append,List.nil_append] using run

def testSpareLog (p : Buffers) : List Event :=
  [⟨p.entry + 396, 4, []⟩,
   ⟨p.entry + 400, 4, []⟩]

theorem testSpare (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p99 : At a s 396) :
    ∃ t, Runs a (testSpareLog a.b) s t ∧ Choices a h d t ∧
      At a t (if max d.floor h.prior ≤ d.extra then 444 else 404) := by
  have c := q.base
  have left : (BitVec.ofNat 64 (d.extra)).toNat = d.extra := nat64 ((hd ▸ entrySpareBound a : d.extra < 2^64))
  have right : (BitVec.ofNat 64 (max d.floor h.prior)).toNat = max d.floor h.prior := nat64 ((by have v := z.floorBound a; unfold newFloor at v; rw [hd] at v; exact v : max d.floor h.prior < 2^64))
  let u100 := opeb0600bf s
  have r99 := site99 e p99
  have p100 : At a u100 400 := by
    refine ⟨?_,p99.live,p99.frame⟩
    change s.pc + 4 = _
    rw [p99.pc,BitVec.add_assoc]
    rfl
  have bit : ConditionHolds .CS u100.pstate = decide (max d.floor h.prior ≤ d.extra) := by
    change (compareFlags (reg s 5) (reg s 6)).c = _
    rw [compareCarry,q.spare,q.prior,left,right]
  have r100 := site100 e p100
  have run := r99.append (r100)
  let t := {u100 with pc := (buffers a).entry + BitVec.ofNat 64 (if max d.floor h.prior ≤ d.extra then 444 else 404)}
  have eq : op54000162 u100 = t := by
    unfold op54000162 t
    rw [bit,p100.pc]
    by_cases b : max d.floor h.prior ≤ d.extra <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,testSpareLog,List.cons_append,List.nil_append] using run

end Quic.FrameNewCid.ARM64
