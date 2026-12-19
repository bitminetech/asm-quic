import Proofs.QuicOnCRARM64Events
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64Promote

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

def freshSlotLog (p : Buffers) : List Event :=
  [⟨p.entry + 344, 4, []⟩,
   ⟨p.entry + 348, 4, []⟩]

theorem freshSlot (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d) {m : Bytes} {id : Nat}
    (z : Complete h a.b.stop)
    (q : Destination a h d id m 104 s) (p86 : At a s 344) :
    ∃ t, Runs a (freshSlotLog a.b) s t ∧ Destination a h d id m 104 t ∧
      At a t (if d.extra = absent then 476 else 352) := by
  obtain ⟨q,addr⟩ := q
  have c := q.base
  have same : BitVec.ofNat 64 (d.extra) = BitVec.ofNat 64 (absent) ↔ d.extra = absent :=
    same64 ((hd ▸ entrySpareBound a : d.extra < 2^64)) (by decide)
  let u87 := opb10004bf s
  have r86 := site86 e p86
  have p87 : At a u87 348 := by
    refine ⟨?_,p86.live,p86.frame⟩
    change s.pc + 4 = _
    rw [p86.pc,BitVec.add_assoc]
    rfl
  have bit : ConditionHolds .EQ u87.pstate = decide (d.extra = absent) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 5) 1 false).2 = _
    rw [cmnAbsent,q.spare]
    exact decide_eq_decide.mpr same
  have r87 := site87 e p87
  have run := r86.append (r87)
  let t := {u87 with pc := (buffers a).entry + BitVec.ofNat 64 (if d.extra = absent then 476 else 352)}
  have eq : op54000400 u87 = t := by
    unfold op54000400 t
    rw [bit,p87.pc]
    by_cases b : d.extra = absent <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,addr⟩,rfl,c.live,c.frame⟩
  simpa only [observe,freshSlotLog,List.cons_append,List.nil_append] using run

def samePromotedLog (p : Buffers) : List Event :=
  [⟨p.entry + 384, 4, []⟩,
   ⟨p.entry + 388, 4, []⟩]

theorem samePromoted (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d) {m : Bytes} {id : Nat}
    (z : Complete h a.b.stop)
    (q : Planned a h d id m s) (p96 : At a s 384) :
    ∃ t, Runs a (samePromotedLog a.b) s t ∧ Planned a h d id m t ∧
      At a t (if h.seq = d.extra then 432 else 392) := by
  have c := q.base
  have same : BitVec.ofNat 64 (h.seq) = BitVec.ofNat 64 (d.extra) ↔ h.seq = d.extra :=
    same64 (Nat.lt_trans z.seqBound (by decide)) ((hd ▸ entrySpareBound a : d.extra < 2^64))
  let u97 := opeb0502df s
  have r96 := site96 e p96
  have p97 : At a u97 388 := by
    refine ⟨?_,p96.live,p96.frame⟩
    change s.pc + 4 = _
    rw [p96.pc,BitVec.add_assoc]
    rfl
  have bit : ConditionHolds .EQ u97.pstate = decide (h.seq = d.extra) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 22) (~~~(reg s 5)) true).2 = _
    rw [eqCompare,q.seq,q.spare]
    exact decide_eq_decide.mpr same
  have r97 := site97 e p97
  have run := r96.append (r97)
  let t := {u97 with pc := (buffers a).entry + BitVec.ofNat 64 (if h.seq = d.extra then 432 else 392)}
  have eq : op54000160 u97 = t := by
    unfold op54000160 t
    rw [bit,p97.pc]
    by_cases b : h.seq = d.extra <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,samePromotedLog,List.cons_append,List.nil_append] using run

def replaceSpareLog (p : Buffers) : List Event :=
  [⟨p.entry + 424, 4, []⟩,
   ⟨p.entry + 428, 4, []⟩]

theorem replaceSpare (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d) {m : Bytes} {id : Nat}
    (z : Complete h a.b.stop)
    (q : Planned a h d id m s) (p106 : At a s 424) :
    ∃ t, Runs a (replaceSpareLog a.b) s t ∧ Planned a h d id m t ∧
      At a t (if h.seq ≠ d.inUse then 472 else 432) := by
  have c := q.base
  have same : BitVec.ofNat 64 (h.seq) = BitVec.ofNat 64 (d.inUse) ↔ h.seq = d.inUse :=
    same64 (Nat.lt_trans z.seqBound (by decide)) ((hd ▸ entryLiveBound a : d.inUse < 2^64))
  let u107 := opeb0402df s
  have r106 := site106 e p106
  have p107 : At a u107 428 := by
    refine ⟨?_,p106.live,p106.frame⟩
    change s.pc + 4 = _
    rw [p106.pc,BitVec.add_assoc]
    rfl
  have bit : ConditionHolds .NE u107.pstate = decide (h.seq ≠ d.inUse) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 22) (~~~(reg s 4)) true).2 = _
    rw [different,q.seq,q.live]
    exact decide_eq_decide.mpr (not_congr same)
  have r107 := site107 e p107
  have run := r106.append (r107)
  let t := {u107 with pc := (buffers a).entry + BitVec.ofNat 64 (if h.seq ≠ d.inUse then 472 else 432)}
  have eq : op54000161 u107 = t := by
    unfold op54000161 t
    rw [bit,p107.pc]
    by_cases b : h.seq ≠ d.inUse <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,replaceSpareLog,List.cons_append,List.nil_append] using run

def clearLog (p : Buffers) : List Event :=
  [⟨p.entry + 432, 4, []⟩,
   ⟨p.entry + 436, 4, [(.write, slotBase p + 192, 8)]⟩]

theorem clearSlot (e : Loaded load a) {m : Bytes} {h : Prefix} {d : Controls} {id : Nat}
    (q : Planned a h d id m s) (p108 : At a s 432) :
    ∃ t, Runs a (clearLog a.b) s t ∧ Planned a h d id (cleared a.b m) t ∧
      At a t 440 := by
  have c := q.base
  let u109 := op92800007 s
  have r108 := site108 e p108
  have p109 : At a u109 436 := by
    refine ⟨?_,p108.live,p108.frame⟩
    change s.pc + 4 = _
    rw [p108.pc,BitVec.add_assoc]
    rfl
  have c109 : Epilogue a m u109 := ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩
  have b109 : reg u109 19 = slotBase a.b := q.conn
  have cell109_0 : LimitCell a.b.arena (slotBase a.b + 192) := by
    exact e.geometry.slot_cell 192 (by decide) (by decide)
  have pos109_0 : reg u109 19 + 192 = (slotBase a.b + 192) := by
    rw [b109]
    all_goals simp [BitVec.add_assoc]
  have permit109_0 : u109.mem.canWrite (reg u109 19 + 192) 8 = true := by
    rw [pos109_0]
    exact p109.frame.arenaWrite e cell109_0.hit
  have val109_0 : reg u109 7 = BitVec.ofNat 64 absent := rfl
  let mid109_0 := storeMem u109 (reg u109 19 + 192) (reg u109 7)
  have kept109_0 : Epilogue a (written (m) (slotBase a.b + 192) (BitVec.ofNat 64 absent)) mid109_0 := by
    unfold mid109_0
    rw [pos109_0,val109_0]
    exact c109.store e (.inl cell109_0.hit) _
  let u110 := opf9006267 u109
  have r109 := site109 e p109 permit109_0
  have c110 : Epilogue a (written (m) (slotBase a.b + 192) (BitVec.ofNat 64 absent)) u110 := ⟨kept109_0.frame,kept109_0.view,kept109_0.spill,kept109_0.live,kept109_0.vector,kept109_0.thread,kept109_0.fpsr,kept109_0.reserved,kept109_0.x25,kept109_0.x26,kept109_0.x27,kept109_0.x28,kept109_0.sp⟩
  have p110 : At a u110 440 := by
    refine c110.atPC ?_
    change u109.pc + 4 = _
    rw [p109.pc,BitVec.add_assoc]
    rfl
  have run := r108.append (r109)
  refine ⟨u110,?_,⟨c110,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,p110⟩
  simpa only [observe,clearLog,List.cons_append,List.nil_append,b109] using run

def clearReturnLog (p : Buffers) := clearLog p ++ afterClearLog p ++ commitLog p

theorem clearReturn (e : Loaded load a) {m : Bytes} {h : Prefix} {d : Controls} {id : Nat}
    (q : Planned a h d id m s) (pc : At a s 432) :
    ∃ t, Runs a (clearReturnLog a.b) s t ∧ Done 0 a
      (report a.b (saveDecision a.b (cleared a.b m) (max d.floor h.prior) id) 0
        (h.cursor+1+h.size+16)) t := by
  obtain ⟨u,r,qu,pu⟩ := clearSlot e q pc
  obtain ⟨v,b,qv,pv⟩ := afterClear e qu pu
  obtain ⟨t,c,out⟩ := commitReturn e qv.committing pv
  exact ⟨t,(r.append b).append c,out⟩

end Quic.FrameNewCid.ARM64
