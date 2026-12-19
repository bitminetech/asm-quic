import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Directory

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

set_option maxHeartbeats 250000

structure Complete (h : Prefix) (stop : Nat) : Prop where
  seqBound : h.seq < 2^62
  fits : Fits h.seq h.prior h.cursor h.size stop

theorem Complete.priorBound {h : Prefix} {stop : Nat} (z : Complete h stop) :
    h.prior < 2^64 :=
  Nat.lt_of_le_of_lt z.fits.1 (Nat.lt_trans z.seqBound (by decide))

theorem entryLengthBound (a : Invocation) : (entries a).length < 2^64 := by
  have small := slot_bound a.b (original a) 104
  rw [lengthWord] at small
  exact small

theorem entryQueuedBound (a : Invocation) : (entries a).queued < 2^64 := by
  have small := slot_bound a.b (original a) 224
  rw [queuedWord] at small
  exact small

theorem entryFloorBound (a : Invocation) : (entries a).floor < 2^64 := by
  have small := slot_bound a.b (original a) 216
  rw [floorWord] at small
  exact small

theorem entryLiveBound (a : Invocation) : (entries a).inUse < 2^64 := by
  have small := slot_bound a.b (original a) 136
  rw [liveWord] at small
  exact small

theorem entrySpareBound (a : Invocation) : (entries a).extra < 2^64 := by
  have small := slot_bound a.b (original a) 192
  rw [spareWord] at small
  exact small

theorem Complete.floorBound {h : Prefix} {stop : Nat} (z : Complete h stop)
    (a : Invocation) : newFloor a h < 2^64 := by
  have h₁ := entryFloorBound a
  have h₂ := z.priorBound
  unfold newFloor
  omega

def zeroCIDLog (p : Buffers) : List Event :=
  [⟨p.entry + 174, 4, []⟩]

theorem zeroCID (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : CheckLength a h d s) (p61 : At (a := a) load s 174) :
    ∃ t, Runs a (zeroCIDLog a.b) s t ∧ CheckLength a h d t ∧
      At (a := a) load t (if d.length = 0 then 452 else 178) := by
  have c := q.base
  have zero : BitVec.ofNat 64 d.length = 0#64 ↔ d.length = 0 :=
    same64 ((hd ▸ entryLengthBound a : d.length < 2^64)) (y := 0) (by decide)
  have path := one_branch e p61 (by decide) (lhs := 17) (rhs := 0) (target := 452)
    .eq 278 _ 0#64 (.inr (validReg _ (by decide))) (.inl rfl) q.length rfl rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,zero] at path
  by_cases b : d.length = 0
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r61,next⟩ := path
    have run := r61
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).jump⟩,(q.conn).jump,(q.src).jump,(q.output).jump,(q.next).jump,(q.seq).jump,(q.prior).jump,(q.len).jump,(q.length).jump,q.init.jump⟩,next⟩
    simpa only [observe,zeroCIDLog,List.cons_append,List.nil_append,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r61,next⟩ := path
    have run := r61
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).skip⟩,(q.conn).skip,(q.src).skip,(q.output).skip,(q.next).skip,(q.seq).skip,(q.prior).skip,(q.len).skip,(q.length).skip,q.init.skip⟩,next⟩
    simpa only [observe,zeroCIDLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def testFloorLog (p : Buffers) : List Event :=
  [⟨p.entry + 184, 4, []⟩]

theorem testFloor (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Retirement a h d s) (p64 : At (a := a) load s 184) :
    ∃ t, Runs a (testFloorLog a.b) s t ∧ Retirement a h d t ∧
      At (a := a) load t (if d.floor ≤ h.prior then 190 else 188) := by
  have c := q.base
  have left : (BitVec.ofNat 64 (h.prior)).toNat = h.prior := nat64 z.priorBound
  have right : (BitVec.ofNat 64 (d.floor)).toNat = d.floor := nat64 ((hd ▸ entryFloorBound a : d.floor < 2^64))
  have path := one_branch e p64 (by decide) (lhs := 15) (rhs := 17) (target := 190)
    .ge 6 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (q.prior) (q.floor) rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,left,right,decide_eq_true_eq] at path
  by_cases b : d.floor ≤ h.prior
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r64,next⟩ := path
    have run := r64
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).jump⟩,(q.conn).jump,(q.src).jump,(q.output).jump,(q.next).jump,(q.seq).jump,(q.prior).jump,(q.len).jump,(q.queued).jump,(q.floor).jump,q.init.jump⟩,next⟩
    simpa only [observe,testFloorLog,List.cons_append,List.nil_append,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r64,next⟩ := path
    have run := r64
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).skip⟩,(q.conn).skip,(q.src).skip,(q.output).skip,(q.next).skip,(q.seq).skip,(q.prior).skip,(q.len).skip,(q.queued).skip,(q.floor).skip,q.init.skip⟩,next⟩
    simpa only [observe,testFloorLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def testSeqLog (p : Buffers) : List Event :=
  [⟨p.entry + 196, 4, []⟩]

theorem testSeq (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p68 : At (a := a) load s 196) :
    ∃ t, Runs a (testSeqLog a.b) s t ∧ Choices a h d t ∧
      At (a := a) load t (if max d.floor h.prior ≤ h.seq then 214 else 200) := by
  have c := q.base
  have left : (BitVec.ofNat 64 (h.seq)).toNat = h.seq := nat64 (Nat.lt_trans z.seqBound (by decide))
  have right : (BitVec.ofNat 64 (max d.floor h.prior)).toNat = max d.floor h.prior := nat64 ((by have v := z.floorBound a; unfold newFloor at v; rw [hd] at v; exact v : max d.floor h.prior < 2^64))
  have path := one_branch e p68 (by decide) (lhs := 20) (rhs := 15) (target := 214)
    .ge 18 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (q.seq) (q.prior) rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,left,right,decide_eq_true_eq] at path
  by_cases b : max d.floor h.prior ≤ h.seq
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r68,next⟩ := path
    have run := r68
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).jump⟩,(q.conn).jump,(q.src).jump,(q.output).jump,(q.next).jump,(q.seq).jump,(q.prior).jump,(q.len).jump,(q.queued).jump,(q.live).jump,(q.spare).jump,q.init.jump⟩,next⟩
    simpa only [observe,testSeqLog,List.cons_append,List.nil_append,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r68,next⟩ := path
    have run := r68
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).skip⟩,(q.conn).skip,(q.src).skip,(q.output).skip,(q.next).skip,(q.seq).skip,(q.prior).skip,(q.len).skip,(q.queued).skip,(q.live).skip,(q.spare).skip,q.init.skip⟩,next⟩
    simpa only [observe,testSeqLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def testLiveLog (p : Buffers) : List Event :=
  [⟨p.entry + 214, 4, []⟩]

theorem testLive (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p74 : At (a := a) load s 214) :
    ∃ t, Runs a (testLiveLog a.b) s t ∧ Choices a h d t ∧
      At (a := a) load t (if max d.floor h.prior ≤ d.inUse then 320 else 218) := by
  have c := q.base
  have left : (BitVec.ofNat 64 (d.inUse)).toNat = d.inUse := nat64 ((hd ▸ entryLiveBound a : d.inUse < 2^64))
  have right : (BitVec.ofNat 64 (max d.floor h.prior)).toNat = max d.floor h.prior := nat64 ((by have v := z.floorBound a; unfold newFloor at v; rw [hd] at v; exact v : max d.floor h.prior < 2^64))
  have path := one_branch e p74 (by decide) (lhs := 14) (rhs := 15) (target := 320)
    .ge 106 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (q.live) (q.prior) rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,left,right,decide_eq_true_eq] at path
  by_cases b : max d.floor h.prior ≤ d.inUse
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r74,next⟩ := path
    have run := r74
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).jump⟩,(q.conn).jump,(q.src).jump,(q.output).jump,(q.next).jump,(q.seq).jump,(q.prior).jump,(q.len).jump,(q.queued).jump,(q.live).jump,(q.spare).jump,q.init.jump⟩,next⟩
    simpa only [observe,testLiveLog,List.cons_append,List.nil_append,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r74,next⟩ := path
    have run := r74
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).skip⟩,(q.conn).skip,(q.src).skip,(q.output).skip,(q.next).skip,(q.seq).skip,(q.prior).skip,(q.len).skip,(q.queued).skip,(q.live).skip,(q.spare).skip,q.init.skip⟩,next⟩
    simpa only [observe,testLiveLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def testBothLog (p : Buffers) : List Event :=
  [⟨p.entry + 218, 4, []⟩]

theorem testBoth (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p75 : At (a := a) load s 218) :
    ∃ t, Runs a (testBothLog a.b) s t ∧ Choices a h d t ∧
      At (a := a) load t (if d.extra < max d.floor h.prior then 456 else 222) := by
  have c := q.base
  have left : (BitVec.ofNat 64 (d.extra)).toNat = d.extra := nat64 ((hd ▸ entrySpareBound a : d.extra < 2^64))
  have right : (BitVec.ofNat 64 (max d.floor h.prior)).toNat = max d.floor h.prior := nat64 ((by have v := z.floorBound a; unfold newFloor at v; rw [hd] at v; exact v : max d.floor h.prior < 2^64))
  have path := one_bltu e p75 (by decide) (lhs := 16) (rhs := 15) (target := 456)
    238 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (q.spare) (q.prior) rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,left,right,decide_eq_true_eq] at path
  by_cases b : d.extra < max d.floor h.prior
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r75,next⟩ := path
    have run := r75
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).jump⟩,(q.conn).jump,(q.src).jump,(q.output).jump,(q.next).jump,(q.seq).jump,(q.prior).jump,(q.len).jump,(q.queued).jump,(q.live).jump,(q.spare).jump,q.init.jump⟩,next⟩
    simpa only [observe,testBothLog,List.cons_append,List.nil_append,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r75,next⟩ := path
    have run := r75
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).skip⟩,(q.conn).skip,(q.src).skip,(q.output).skip,(q.next).skip,(q.seq).skip,(q.prior).skip,(q.len).skip,(q.queued).skip,(q.live).skip,(q.spare).skip,q.init.skip⟩,next⟩
    simpa only [observe,testBothLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def testSpareLog (p : Buffers) : List Event :=
  [⟨p.entry + 320, 4, []⟩]

theorem testSpare (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p103 : At (a := a) load s 320) :
    ∃ t, Runs a (testSpareLog a.b) s t ∧ Choices a h d t ∧
      At (a := a) load t (if max d.floor h.prior ≤ d.extra then 348 else 324) := by
  have c := q.base
  have left : (BitVec.ofNat 64 (d.extra)).toNat = d.extra := nat64 ((hd ▸ entrySpareBound a : d.extra < 2^64))
  have right : (BitVec.ofNat 64 (max d.floor h.prior)).toNat = max d.floor h.prior := nat64 ((by have v := z.floorBound a; unfold newFloor at v; rw [hd] at v; exact v : max d.floor h.prior < 2^64))
  have path := one_branch e p103 (by decide) (lhs := 16) (rhs := 15) (target := 348)
    .ge 28 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (q.spare) (q.prior) rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,left,right,decide_eq_true_eq] at path
  by_cases b : max d.floor h.prior ≤ d.extra
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r103,next⟩ := path
    have run := r103
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).jump⟩,(q.conn).jump,(q.src).jump,(q.output).jump,(q.next).jump,(q.seq).jump,(q.prior).jump,(q.len).jump,(q.queued).jump,(q.live).jump,(q.spare).jump,q.init.jump⟩,next⟩
    simpa only [observe,testSpareLog,List.cons_append,List.nil_append,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r103,next⟩ := path
    have run := r103
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).skip⟩,(q.conn).skip,(q.src).skip,(q.output).skip,(q.next).skip,(q.seq).skip,(q.prior).skip,(q.len).skip,(q.queued).skip,(q.live).skip,(q.spare).skip,q.init.skip⟩,next⟩
    simpa only [observe,testSpareLog,List.cons_append,List.nil_append,e.entry,e.width] using run

end Quic.FrameNewCid.RISCV64
