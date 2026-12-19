import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Queue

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

def duplicateLiveLog (p : Buffers) : List Event :=
  [⟨p.entry + 348, 4, []⟩]

theorem duplicateLive (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p112 : At (a := a) load s 348) :
    ∃ t, Runs a (duplicateLiveLog a.b) s t ∧ Choices a h d t ∧
      At (a := a) load t (if h.seq = d.inUse then 444 else 352) := by
  have c := q.base
  have same : BitVec.ofNat 64 (h.seq) = BitVec.ofNat 64 (d.inUse) ↔ h.seq = d.inUse :=
    same64 (Nat.lt_trans z.seqBound (by decide)) ((hd ▸ entryLiveBound a : d.inUse < 2^64))
  have path := one_branch e p112 (by decide) (lhs := 20) (rhs := 14) (target := 444)
    .eq 96 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (q.seq) q.live rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,same] at path
  by_cases b : h.seq = d.inUse
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r112,next⟩ := path
    have run := r112
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).jump⟩,(q.conn).jump,(q.src).jump,(q.output).jump,(q.next).jump,(q.seq).jump,(q.prior).jump,(q.len).jump,(q.queued).jump,(q.live).jump,(q.spare).jump,q.init.jump⟩,next⟩
    simpa only [observe,duplicateLiveLog,List.cons_append,List.nil_append,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r112,next⟩ := path
    have run := r112
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).skip⟩,(q.conn).skip,(q.src).skip,(q.output).skip,(q.next).skip,(q.seq).skip,(q.prior).skip,(q.len).skip,(q.queued).skip,(q.live).skip,(q.spare).skip,q.init.skip⟩,next⟩
    simpa only [observe,duplicateLiveLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def duplicateSpareLog (p : Buffers) : List Event :=
  [⟨p.entry + 352, 4, []⟩]

theorem duplicateSpare (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p113 : At (a := a) load s 352) :
    ∃ t, Runs a (duplicateSpareLog a.b) s t ∧ Choices a h d t ∧
      At (a := a) load t (if h.seq = d.extra then 444 else 356) := by
  have c := q.base
  have same : BitVec.ofNat 64 (h.seq) = BitVec.ofNat 64 (d.extra) ↔ h.seq = d.extra :=
    same64 (Nat.lt_trans z.seqBound (by decide)) ((hd ▸ entrySpareBound a : d.extra < 2^64))
  have path := one_branch e p113 (by decide) (lhs := 20) (rhs := 16) (target := 444)
    .eq 92 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (q.seq) q.spare rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,same] at path
  by_cases b : h.seq = d.extra
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r113,next⟩ := path
    have run := r113
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).jump⟩,(q.conn).jump,(q.src).jump,(q.output).jump,(q.next).jump,(q.seq).jump,(q.prior).jump,(q.len).jump,(q.queued).jump,(q.live).jump,(q.spare).jump,q.init.jump⟩,next⟩
    simpa only [observe,duplicateSpareLog,List.cons_append,List.nil_append,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r113,next⟩ := path
    have run := r113
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).skip⟩,(q.conn).skip,(q.src).skip,(q.output).skip,(q.next).skip,(q.seq).skip,(q.prior).skip,(q.len).skip,(q.queued).skip,(q.live).skip,(q.spare).skip,q.init.skip⟩,next⟩
    simpa only [observe,duplicateSpareLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def emptySpareLog (p : Buffers) : List Event :=
  [⟨p.entry + 356, 4, []⟩,
   ⟨p.entry + 358, 4, []⟩]

theorem emptySpare (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p114 : At (a := a) load s 356) :
    ∃ t, Runs a (emptySpareLog a.b) s t ∧ Choices a h d t ∧
      At (a := a) load t (if d.extra = absent then 364 else 362) := by
  have c := q.base
  have same : BitVec.ofNat 64 (d.extra) = BitVec.ofNat 64 (absent) ↔ d.extra = absent :=
    same64 ((hd ▸ entrySpareBound a : d.extra < 2^64)) (by decide)
  obtain ⟨r114,p115⟩ := one_addi e p114 (by decide) (src := 0) (dst := 7)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (-1) rfl
  let u115 := regStep load.actualEntry 356 s 7 (BitVec.ofNat 64 absent)
  change At (a := a) load u115 358 at p115
  have w114 : HasWord u115 7 (BitVec.ofNat 64 absent) := word_set (validReg _ (by decide)) _
  have path := one_branch e p115 (by decide) (lhs := 16) (rhs := 7) (target := 364)
    .eq 6 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (q.spare.regKeep (by decide)) w114 rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,same] at path
  by_cases b : d.extra = absent
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r115,next⟩ := path
    have run := r114.append (r115)
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide)).jump⟩,(q.conn.regKeep (by decide)).jump,(q.src.regKeep (by decide)).jump,(q.output.regKeep (by decide)).jump,(q.next.regKeep (by decide)).jump,(q.seq.regKeep (by decide)).jump,(q.prior.regKeep (by decide)).jump,(q.len.regKeep (by decide)).jump,(q.queued.regKeep (by decide)).jump,(q.live.regKeep (by decide)).jump,(q.spare.regKeep (by decide)).jump,q.init.write.jump⟩,next⟩
    simpa only [observe,emptySpareLog,List.cons_append,List.nil_append,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r115,next⟩ := path
    have run := r114.append (r115)
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide)).skip⟩,(q.conn.regKeep (by decide)).skip,(q.src.regKeep (by decide)).skip,(q.output.regKeep (by decide)).skip,(q.next.regKeep (by decide)).skip,(q.seq.regKeep (by decide)).skip,(q.prior.regKeep (by decide)).skip,(q.len.regKeep (by decide)).skip,(q.queued.regKeep (by decide)).skip,(q.live.regKeep (by decide)).skip,(q.spare.regKeep (by decide)).skip,q.init.write.skip⟩,next⟩
    simpa only [observe,emptySpareLog,List.cons_append,List.nil_append,e.entry,e.width] using run

end Quic.FrameNewCid.RISCV64
