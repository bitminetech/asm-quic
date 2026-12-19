import Proofs.QuicOnCRX86Events
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidX86Compare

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
open Quic.DerTime.X86_64 (different)
open Quic.OnCR.X86_64 (eqCompare)

set_option maxHeartbeats 450000

def emptyForSeqLog (p : Buffers) : List Event :=
  [⟨p.entry + 285, 4, []⟩,
   ⟨p.entry + 289, 2, []⟩]

theorem emptyForSeq (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p74 : At a s 285) :
    ∃ t, Runs a (emptyForSeqLog a.b) s t ∧ Choices a h d t ∧
      At a t (if d.queued = absent then 300 else 291) := by
  have c := q.base
  have same : BitVec.ofNat 64 (d.queued) = BitVec.ofNat 64 (absent) ↔ d.queued = absent :=
    same64 ((hd ▸ entryQueuedBound a : d.queued < 2^64)) (by decide)
  let u75 := op4883faff s
  have r74 := site74 e p74
  have p75 : At a u75 289 := by
    refine ⟨?_,p74.live,p74.frame⟩
    change s.rip + 4 = _
    rw [p74.pc,BitVec.add_assoc]
    rfl
  have bit : Cc.e.eval u75.flags = decide (d.queued = absent) := by
    change Cc.e.eval (Flags.sub .q s.regs.rdx (BitVec.ofNat 64 absent) s.flags) = _
    rw [eqCompare,q.queued]
    exact decide_eq_decide.mpr same
  have r75 := site75 e p75
  have run := r74.append (r75)
  let t := {u75 with rip := (buffers a).entry + BitVec.ofNat 64 (if d.queued = absent then 300 else 291)}
  have eq : op7409 u75 = t := by
    unfold op7409 t
    rw [bit,p75.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 289 + 2+9 =
        a.b.entry + BitVec.ofNat 64 300 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 300) (by decide),if_true]
    by_cases b : d.queued = absent <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,emptyForSeqLog,List.cons_append,List.nil_append,p74.pc,p75.pc] using run

def conflictSeqLog (p : Buffers) : List Event :=
  [⟨p.entry + 291, 3, []⟩,
   ⟨p.entry + 294, 6, []⟩]

theorem conflictSeq (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p76 : At a s 291) :
    ∃ t, Runs a (conflictSeqLog a.b) s t ∧ Choices a h d t ∧
      At a t (if d.queued ≠ h.seq then 658 else 300) := by
  have c := q.base
  have same : BitVec.ofNat 64 (d.queued) = BitVec.ofNat 64 (h.seq) ↔ d.queued = h.seq :=
    same64 ((hd ▸ entryQueuedBound a : d.queued < 2^64)) (Nat.lt_trans z.seqBound (by decide))
  let u77 := op4c39ea s
  have r76 := site76 e p76
  have p77 : At a u77 294 := by
    refine ⟨?_,p76.live,p76.frame⟩
    change s.rip + 3 = _
    rw [p76.pc,BitVec.add_assoc]
    rfl
  have bit : Cc.ne.eval u77.flags = decide (d.queued ≠ h.seq) := by
    change Cc.ne.eval (Flags.sub .q s.regs.rdx s.regs.r13 s.flags) = _
    rw [different,q.queued,q.seq]
    exact decide_eq_decide.mpr (not_congr same)
  have r77 := site77 e p77
  have run := r76.append (r77)
  let t := {u77 with rip := (buffers a).entry + BitVec.ofNat 64 (if d.queued ≠ h.seq then 658 else 300)}
  have eq : op0f8566010000 u77 = t := by
    unfold op0f8566010000 t
    rw [bit,p77.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 294 + 6+358 =
        a.b.entry + BitVec.ofNat 64 658 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 658) (by decide),if_true]
    by_cases b : d.queued ≠ h.seq <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,conflictSeqLog,List.cons_append,List.nil_append,p76.pc,p77.pc] using run

def emptyForLiveLog (p : Buffers) : List Event :=
  [⟨p.entry + 326, 4, []⟩,
   ⟨p.entry + 330, 2, []⟩]

theorem emptyForLive (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p84 : At a s 326) :
    ∃ t, Runs a (emptyForLiveLog a.b) s t ∧ Choices a h d t ∧
      At a t (if d.queued = absent then 341 else 332) := by
  have c := q.base
  have same : BitVec.ofNat 64 (d.queued) = BitVec.ofNat 64 (absent) ↔ d.queued = absent :=
    same64 ((hd ▸ entryQueuedBound a : d.queued < 2^64)) (by decide)
  let u85 := op4883faff s
  have r84 := site84 e p84
  have p85 : At a u85 330 := by
    refine ⟨?_,p84.live,p84.frame⟩
    change s.rip + 4 = _
    rw [p84.pc,BitVec.add_assoc]
    rfl
  have bit : Cc.e.eval u85.flags = decide (d.queued = absent) := by
    change Cc.e.eval (Flags.sub .q s.regs.rdx (BitVec.ofNat 64 absent) s.flags) = _
    rw [eqCompare,q.queued]
    exact decide_eq_decide.mpr same
  have r85 := site85 e p85
  have run := r84.append (r85)
  let t := {u85 with rip := (buffers a).entry + BitVec.ofNat 64 (if d.queued = absent then 341 else 332)}
  have eq : op7409 u85 = t := by
    unfold op7409 t
    rw [bit,p85.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 330 + 2+9 =
        a.b.entry + BitVec.ofNat 64 341 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 341) (by decide),if_true]
    by_cases b : d.queued = absent <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,emptyForLiveLog,List.cons_append,List.nil_append,p84.pc,p85.pc] using run

def conflictLiveLog (p : Buffers) : List Event :=
  [⟨p.entry + 332, 3, []⟩,
   ⟨p.entry + 335, 6, []⟩]

theorem conflictLive (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p86 : At a s 332) :
    ∃ t, Runs a (conflictLiveLog a.b) s t ∧ Choices a h d t ∧
      At a t (if d.queued ≠ d.inUse then 658 else 341) := by
  have c := q.base
  have same : BitVec.ofNat 64 (d.queued) = BitVec.ofNat 64 (d.inUse) ↔ d.queued = d.inUse :=
    same64 ((hd ▸ entryQueuedBound a : d.queued < 2^64)) ((hd ▸ entryLiveBound a : d.inUse < 2^64))
  let u87 := op4c39c2 s
  have r86 := site86 e p86
  have p87 : At a u87 335 := by
    refine ⟨?_,p86.live,p86.frame⟩
    change s.rip + 3 = _
    rw [p86.pc,BitVec.add_assoc]
    rfl
  have bit : Cc.ne.eval u87.flags = decide (d.queued ≠ d.inUse) := by
    change Cc.ne.eval (Flags.sub .q s.regs.rdx s.regs.r8 s.flags) = _
    rw [different,q.queued,q.live]
    exact decide_eq_decide.mpr (not_congr same)
  have r87 := site87 e p87
  have run := r86.append (r87)
  let t := {u87 with rip := (buffers a).entry + BitVec.ofNat 64 (if d.queued ≠ d.inUse then 658 else 341)}
  have eq : op0f853d010000 u87 = t := by
    unfold op0f853d010000 t
    rw [bit,p87.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 335 + 6+317 =
        a.b.entry + BitVec.ofNat 64 658 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 658) (by decide),if_true]
    by_cases b : d.queued ≠ d.inUse <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,conflictLiveLog,List.cons_append,List.nil_append,p86.pc,p87.pc] using run

def emptyForSpareLog (p : Buffers) : List Event :=
  [⟨p.entry + 460, 4, []⟩,
   ⟨p.entry + 464, 2, []⟩]

theorem emptyForSpare (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p114 : At a s 460) :
    ∃ t, Runs a (emptyForSpareLog a.b) s t ∧ Choices a h d t ∧
      At a t (if d.queued = absent then 475 else 466) := by
  have c := q.base
  have same : BitVec.ofNat 64 (d.queued) = BitVec.ofNat 64 (absent) ↔ d.queued = absent :=
    same64 ((hd ▸ entryQueuedBound a : d.queued < 2^64)) (by decide)
  let u115 := op4883faff s
  have r114 := site114 e p114
  have p115 : At a u115 464 := by
    refine ⟨?_,p114.live,p114.frame⟩
    change s.rip + 4 = _
    rw [p114.pc,BitVec.add_assoc]
    rfl
  have bit : Cc.e.eval u115.flags = decide (d.queued = absent) := by
    change Cc.e.eval (Flags.sub .q s.regs.rdx (BitVec.ofNat 64 absent) s.flags) = _
    rw [eqCompare,q.queued]
    exact decide_eq_decide.mpr same
  have r115 := site115 e p115
  have run := r114.append (r115)
  let t := {u115 with rip := (buffers a).entry + BitVec.ofNat 64 (if d.queued = absent then 475 else 466)}
  have eq : op7409 u115 = t := by
    unfold op7409 t
    rw [bit,p115.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 464 + 2+9 =
        a.b.entry + BitVec.ofNat 64 475 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 475) (by decide),if_true]
    by_cases b : d.queued = absent <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,emptyForSpareLog,List.cons_append,List.nil_append,p114.pc,p115.pc] using run

def conflictSpareLog (p : Buffers) : List Event :=
  [⟨p.entry + 466, 3, []⟩,
   ⟨p.entry + 469, 6, []⟩]

theorem conflictSpare (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p116 : At a s 466) :
    ∃ t, Runs a (conflictSpareLog a.b) s t ∧ Choices a h d t ∧
      At a t (if d.queued ≠ d.extra then 658 else 475) := by
  have c := q.base
  have same : BitVec.ofNat 64 (d.queued) = BitVec.ofNat 64 (d.extra) ↔ d.queued = d.extra :=
    same64 ((hd ▸ entryQueuedBound a : d.queued < 2^64)) ((hd ▸ entrySpareBound a : d.extra < 2^64))
  let u117 := op4c39da s
  have r116 := site116 e p116
  have p117 : At a u117 469 := by
    refine ⟨?_,p116.live,p116.frame⟩
    change s.rip + 3 = _
    rw [p116.pc,BitVec.add_assoc]
    rfl
  have bit : Cc.ne.eval u117.flags = decide (d.queued ≠ d.extra) := by
    change Cc.ne.eval (Flags.sub .q s.regs.rdx s.regs.r11 s.flags) = _
    rw [different,q.queued,q.spare]
    exact decide_eq_decide.mpr (not_congr same)
  have r117 := site117 e p117
  have run := r116.append (r117)
  let t := {u117 with rip := (buffers a).entry + BitVec.ofNat 64 (if d.queued ≠ d.extra then 658 else 475)}
  have eq : op0f85b7000000 u117 = t := by
    unfold op0f85b7000000 t
    rw [bit,p117.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 469 + 6+183 =
        a.b.entry + BitVec.ofNat 64 658 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 658) (by decide),if_true]
    by_cases b : d.queued ≠ d.extra <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,conflictSpareLog,List.cons_append,List.nil_append,p116.pc,p117.pc] using run

end Quic.FrameNewCid.X86_64
