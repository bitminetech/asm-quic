import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Compare

noncomputable section
namespace Quic.FrameNewCid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)

set_option maxHeartbeats 450000

def emptyForSeqLog (p : Buffers) : List Event :=
  [⟨p.entry + 200, 4, []⟩,
   ⟨p.entry + 202, 4, []⟩]

theorem emptyForSeq (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p69 : At (a := a) load s 200) :
    ∃ t, Runs a (emptyForSeqLog a.b) s t ∧ Choices a h d t ∧
      At (a := a) load t (if d.queued = absent then 210 else 206) := by
  have c := q.base
  have same : BitVec.ofNat 64 (d.queued) = BitVec.ofNat 64 (absent) ↔ d.queued = absent :=
    same64 ((hd ▸ entryQueuedBound a : d.queued < 2^64)) (by decide)
  obtain ⟨r69,p70⟩ := one_addi e p69 (by decide) (src := 0) (dst := 7)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (-1) rfl
  let u70 := regStep load.actualEntry 200 s 7 (BitVec.ofNat 64 absent)
  change At (a := a) load u70 202 at p70
  have w69 : HasWord u70 7 (BitVec.ofNat 64 absent) := word_set (validReg _ (by decide)) _
  have path := one_branch e p70 (by decide) (lhs := 12) (rhs := 7) (target := 210)
    .eq 8 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (q.queued.regKeep (by decide)) w69 rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,same] at path
  by_cases b : d.queued = absent
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r70,next⟩ := path
    have run := r69.append (r70)
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide)).jump⟩,(q.conn.regKeep (by decide)).jump,(q.src.regKeep (by decide)).jump,(q.output.regKeep (by decide)).jump,(q.next.regKeep (by decide)).jump,(q.seq.regKeep (by decide)).jump,(q.prior.regKeep (by decide)).jump,(q.len.regKeep (by decide)).jump,(q.queued.regKeep (by decide)).jump,(q.live.regKeep (by decide)).jump,(q.spare.regKeep (by decide)).jump,q.init.write.jump⟩,next⟩
    simpa only [observe,emptyForSeqLog,List.cons_append,List.nil_append,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r70,next⟩ := path
    have run := r69.append (r70)
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide)).skip⟩,(q.conn.regKeep (by decide)).skip,(q.src.regKeep (by decide)).skip,(q.output.regKeep (by decide)).skip,(q.next.regKeep (by decide)).skip,(q.seq.regKeep (by decide)).skip,(q.prior.regKeep (by decide)).skip,(q.len.regKeep (by decide)).skip,(q.queued.regKeep (by decide)).skip,(q.live.regKeep (by decide)).skip,(q.spare.regKeep (by decide)).skip,q.init.write.skip⟩,next⟩
    simpa only [observe,emptyForSeqLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def conflictSeqLog (p : Buffers) : List Event :=
  [⟨p.entry + 206, 4, []⟩]

theorem conflictSeq (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p71 : At (a := a) load s 206) :
    ∃ t, Runs a (conflictSeqLog a.b) s t ∧ Choices a h d t ∧
      At (a := a) load t (if d.queued ≠ h.seq then 456 else 210) := by
  have c := q.base
  have same : BitVec.ofNat 64 (d.queued) = BitVec.ofNat 64 (h.seq) ↔ d.queued = h.seq :=
    same64 ((hd ▸ entryQueuedBound a : d.queued < 2^64)) (Nat.lt_trans z.seqBound (by decide))
  have path := one_branch e p71 (by decide) (lhs := 12) (rhs := 20) (target := 456)
    .ne 250 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (q.queued) q.seq rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,ne_eq,same] at path
  by_cases b : d.queued ≠ h.seq
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r71,next⟩ := path
    have run := r71
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).jump⟩,(q.conn).jump,(q.src).jump,(q.output).jump,(q.next).jump,(q.seq).jump,(q.prior).jump,(q.len).jump,(q.queued).jump,(q.live).jump,(q.spare).jump,q.init.jump⟩,next⟩
    simpa only [observe,conflictSeqLog,List.cons_append,List.nil_append,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r71,next⟩ := path
    have run := r71
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).skip⟩,(q.conn).skip,(q.src).skip,(q.output).skip,(q.next).skip,(q.seq).skip,(q.prior).skip,(q.len).skip,(q.queued).skip,(q.live).skip,(q.spare).skip,q.init.skip⟩,next⟩
    simpa only [observe,conflictSeqLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def emptyForLiveLog (p : Buffers) : List Event :=
  [⟨p.entry + 222, 2, []⟩,
   ⟨p.entry + 224, 4, []⟩]

theorem emptyForLive (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p76 : At (a := a) load s 222) :
    ∃ t, Runs a (emptyForLiveLog a.b) s t ∧ Choices a h d t ∧
      At (a := a) load t (if d.queued = absent then 232 else 228) := by
  have c := q.base
  have same : BitVec.ofNat 64 (d.queued) = BitVec.ofNat 64 (absent) ↔ d.queued = absent :=
    same64 ((hd ▸ entryQueuedBound a : d.queued < 2^64)) (by decide)
  obtain ⟨r76,p77⟩ := one_addi e p76 (by decide) (src := 0) (dst := 7)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (-1) rfl
  let u77 := regStep load.actualEntry 222 s 7 (BitVec.ofNat 64 absent)
  change At (a := a) load u77 224 at p77
  have w76 : HasWord u77 7 (BitVec.ofNat 64 absent) := word_set (validReg _ (by decide)) _
  have path := one_branch e p77 (by decide) (lhs := 12) (rhs := 7) (target := 232)
    .eq 8 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (q.queued.regKeep (by decide)) w76 rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,same] at path
  by_cases b : d.queued = absent
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r77,next⟩ := path
    have run := r76.append (r77)
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide)).jump⟩,(q.conn.regKeep (by decide)).jump,(q.src.regKeep (by decide)).jump,(q.output.regKeep (by decide)).jump,(q.next.regKeep (by decide)).jump,(q.seq.regKeep (by decide)).jump,(q.prior.regKeep (by decide)).jump,(q.len.regKeep (by decide)).jump,(q.queued.regKeep (by decide)).jump,(q.live.regKeep (by decide)).jump,(q.spare.regKeep (by decide)).jump,q.init.write.jump⟩,next⟩
    simpa only [observe,emptyForLiveLog,List.cons_append,List.nil_append,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r77,next⟩ := path
    have run := r76.append (r77)
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide)).skip⟩,(q.conn.regKeep (by decide)).skip,(q.src.regKeep (by decide)).skip,(q.output.regKeep (by decide)).skip,(q.next.regKeep (by decide)).skip,(q.seq.regKeep (by decide)).skip,(q.prior.regKeep (by decide)).skip,(q.len.regKeep (by decide)).skip,(q.queued.regKeep (by decide)).skip,(q.live.regKeep (by decide)).skip,(q.spare.regKeep (by decide)).skip,q.init.write.skip⟩,next⟩
    simpa only [observe,emptyForLiveLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def conflictLiveLog (p : Buffers) : List Event :=
  [⟨p.entry + 228, 4, []⟩]

theorem conflictLive (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p78 : At (a := a) load s 228) :
    ∃ t, Runs a (conflictLiveLog a.b) s t ∧ Choices a h d t ∧
      At (a := a) load t (if d.queued ≠ d.inUse then 456 else 232) := by
  have c := q.base
  have same : BitVec.ofNat 64 (d.queued) = BitVec.ofNat 64 (d.inUse) ↔ d.queued = d.inUse :=
    same64 ((hd ▸ entryQueuedBound a : d.queued < 2^64)) ((hd ▸ entryLiveBound a : d.inUse < 2^64))
  have path := one_branch e p78 (by decide) (lhs := 12) (rhs := 14) (target := 456)
    .ne 228 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (q.queued) q.live rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,ne_eq,same] at path
  by_cases b : d.queued ≠ d.inUse
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r78,next⟩ := path
    have run := r78
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).jump⟩,(q.conn).jump,(q.src).jump,(q.output).jump,(q.next).jump,(q.seq).jump,(q.prior).jump,(q.len).jump,(q.queued).jump,(q.live).jump,(q.spare).jump,q.init.jump⟩,next⟩
    simpa only [observe,conflictLiveLog,List.cons_append,List.nil_append,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r78,next⟩ := path
    have run := r78
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).skip⟩,(q.conn).skip,(q.src).skip,(q.output).skip,(q.next).skip,(q.seq).skip,(q.prior).skip,(q.len).skip,(q.queued).skip,(q.live).skip,(q.spare).skip,q.init.skip⟩,next⟩
    simpa only [observe,conflictLiveLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def emptyForSpareLog (p : Buffers) : List Event :=
  [⟨p.entry + 324, 4, []⟩,
   ⟨p.entry + 326, 4, []⟩]

theorem emptyForSpare (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p104 : At (a := a) load s 324) :
    ∃ t, Runs a (emptyForSpareLog a.b) s t ∧ Choices a h d t ∧
      At (a := a) load t (if d.queued = absent then 334 else 330) := by
  have c := q.base
  have same : BitVec.ofNat 64 (d.queued) = BitVec.ofNat 64 (absent) ↔ d.queued = absent :=
    same64 ((hd ▸ entryQueuedBound a : d.queued < 2^64)) (by decide)
  obtain ⟨r104,p105⟩ := one_addi e p104 (by decide) (src := 0) (dst := 7)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (-1) rfl
  let u105 := regStep load.actualEntry 324 s 7 (BitVec.ofNat 64 absent)
  change At (a := a) load u105 326 at p105
  have w104 : HasWord u105 7 (BitVec.ofNat 64 absent) := word_set (validReg _ (by decide)) _
  have path := one_branch e p105 (by decide) (lhs := 12) (rhs := 7) (target := 334)
    .eq 8 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (q.queued.regKeep (by decide)) w104 rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,same] at path
  by_cases b : d.queued = absent
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r105,next⟩ := path
    have run := r104.append (r105)
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide)).jump⟩,(q.conn.regKeep (by decide)).jump,(q.src.regKeep (by decide)).jump,(q.output.regKeep (by decide)).jump,(q.next.regKeep (by decide)).jump,(q.seq.regKeep (by decide)).jump,(q.prior.regKeep (by decide)).jump,(q.len.regKeep (by decide)).jump,(q.queued.regKeep (by decide)).jump,(q.live.regKeep (by decide)).jump,(q.spare.regKeep (by decide)).jump,q.init.write.jump⟩,next⟩
    simpa only [observe,emptyForSpareLog,List.cons_append,List.nil_append,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r105,next⟩ := path
    have run := r104.append (r105)
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide)).skip⟩,(q.conn.regKeep (by decide)).skip,(q.src.regKeep (by decide)).skip,(q.output.regKeep (by decide)).skip,(q.next.regKeep (by decide)).skip,(q.seq.regKeep (by decide)).skip,(q.prior.regKeep (by decide)).skip,(q.len.regKeep (by decide)).skip,(q.queued.regKeep (by decide)).skip,(q.live.regKeep (by decide)).skip,(q.spare.regKeep (by decide)).skip,q.init.write.skip⟩,next⟩
    simpa only [observe,emptyForSpareLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def conflictSpareLog (p : Buffers) : List Event :=
  [⟨p.entry + 330, 4, []⟩]

theorem conflictSpare (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p106 : At (a := a) load s 330) :
    ∃ t, Runs a (conflictSpareLog a.b) s t ∧ Choices a h d t ∧
      At (a := a) load t (if d.queued ≠ d.extra then 456 else 334) := by
  have c := q.base
  have same : BitVec.ofNat 64 (d.queued) = BitVec.ofNat 64 (d.extra) ↔ d.queued = d.extra :=
    same64 ((hd ▸ entryQueuedBound a : d.queued < 2^64)) ((hd ▸ entrySpareBound a : d.extra < 2^64))
  have path := one_branch e p106 (by decide) (lhs := 12) (rhs := 16) (target := 456)
    .ne 126 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (q.queued) q.spare rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,ne_eq,same] at path
  by_cases b : d.queued ≠ d.extra
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r106,next⟩ := path
    have run := r106
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).jump⟩,(q.conn).jump,(q.src).jump,(q.output).jump,(q.next).jump,(q.seq).jump,(q.prior).jump,(q.len).jump,(q.queued).jump,(q.live).jump,(q.spare).jump,q.init.jump⟩,next⟩
    simpa only [observe,conflictSpareLog,List.cons_append,List.nil_append,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r106,next⟩ := path
    have run := r106
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).skip⟩,(q.conn).skip,(q.src).skip,(q.output).skip,(q.next).skip,(q.seq).skip,(q.prior).skip,(q.len).skip,(q.queued).skip,(q.live).skip,(q.spare).skip,q.init.skip⟩,next⟩
    simpa only [observe,conflictSpareLog,List.cons_append,List.nil_append,e.entry,e.width] using run

end Quic.FrameNewCid.RISCV64
