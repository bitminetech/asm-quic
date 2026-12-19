import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidX86Directory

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
  [⟨p.entry + 235, 3, []⟩,
   ⟨p.entry + 238, 6, []⟩]

theorem zeroCID (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : CheckLength a h d s) (p63 : At a s 235) :
    ∃ t, Runs a (zeroCIDLog a.b) s t ∧ CheckLength a h d t ∧
      At a t (if d.length = 0 then 649 else 244) := by
  have c := q.base
  have zero : BitVec.ofNat 64 d.length = 0#64 ↔ d.length = 0 :=
    same64 ((hd ▸ entryLengthBound a : d.length < 2^64)) (y := 0) (by decide)
  let u64 := op4885c0 s
  have r63 := site63 e p63
  have p64 : At a u64 238 := by
    refine ⟨?_,p63.live,p63.frame⟩
    change s.rip + 3 = _
    rw [p63.pc,BitVec.add_assoc]
    rfl
  have bit : Cc.e.eval u64.flags = decide (d.length = 0) := by
    change Cc.e.eval (Flags.logic .q s.regs.rax _ s.flags) = _
    rw [isZero,q.length]; exact decide_eq_decide.mpr zero
  have r64 := site64 e p64
  have run := r63.append (r64)
  let t := {u64 with rip := (buffers a).entry + BitVec.ofNat 64 (if d.length = 0 then 649 else 244)}
  have eq : op0f8495010000 u64 = t := by
    unfold op0f8495010000 t
    rw [bit,p64.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 238 + 6+405 =
        a.b.entry + BitVec.ofNat 64 649 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 649) (by decide),if_true]
    by_cases b : d.length = 0 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.length⟩,rfl,c.live,c.frame⟩
  simpa only [observe,zeroCIDLog,List.cons_append,List.nil_append,p63.pc,p64.pc] using run

def testFloorLog (p : Buffers) : List Event :=
  [⟨p.entry + 258, 3, []⟩,
   ⟨p.entry + 261, 2, []⟩]

theorem testFloor (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Retirement a h d s) (p67 : At a s 258) :
    ∃ t, Runs a (testFloorLog a.b) s t ∧ Retirement a h d t ∧
      At a t (if d.floor ≤ h.prior then 266 else 263) := by
  have c := q.base
  have left : (BitVec.ofNat 64 (h.prior)).toNat = h.prior := nat64 z.priorBound
  have right : (BitVec.ofNat 64 (d.floor)).toNat = d.floor := nat64 ((hd ▸ entryFloorBound a : d.floor < 2^64))
  let u68 := op4939c1 s
  have r67 := site67 e p67
  have p68 : At a u68 261 := by
    refine ⟨?_,p67.live,p67.frame⟩
    change s.rip + 3 = _
    rw [p67.pc,BitVec.add_assoc]
    rfl
  have bit : Cc.ae.eval u68.flags = decide (d.floor ≤ h.prior) := by
    change Cc.ae.eval (Flags.sub .q s.regs.r9 s.regs.rax s.flags) = _
    by_cases b : d.floor ≤ h.prior
    · simp [Cc.eval,carry,q.prior,q.floor,left,right,b,Nat.not_lt.mpr b]
    · simp [Cc.eval,carry,q.prior,q.floor,left,right,b,Nat.lt_of_not_ge b]
  have r68 := site68 e p68
  have run := r67.append (r68)
  let t := {u68 with rip := (buffers a).entry + BitVec.ofNat 64 (if d.floor ≤ h.prior then 266 else 263)}
  have eq : op7303 u68 = t := by
    unfold op7303 t
    rw [bit,p68.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 261 + 2+3 =
        a.b.entry + BitVec.ofNat 64 266 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 266) (by decide),if_true]
    by_cases b : d.floor ≤ h.prior <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.floor⟩,rfl,c.live,c.frame⟩
  simpa only [observe,testFloorLog,List.cons_append,List.nil_append,p67.pc,p68.pc] using run

def testSeqLog (p : Buffers) : List Event :=
  [⟨p.entry + 280, 3, []⟩,
   ⟨p.entry + 283, 2, []⟩]

theorem testSeq (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p72 : At a s 280) :
    ∃ t, Runs a (testSeqLog a.b) s t ∧ Choices a h d t ∧
      At a t (if max d.floor h.prior ≤ h.seq then 308 else 285) := by
  have c := q.base
  have left : (BitVec.ofNat 64 (h.seq)).toNat = h.seq := nat64 (Nat.lt_trans z.seqBound (by decide))
  have right : (BitVec.ofNat 64 (max d.floor h.prior)).toNat = max d.floor h.prior := nat64 ((by have v := z.floorBound a; unfold newFloor at v; rw [hd] at v; exact v : max d.floor h.prior < 2^64))
  let u73 := op4d39cd s
  have r72 := site72 e p72
  have p73 : At a u73 283 := by
    refine ⟨?_,p72.live,p72.frame⟩
    change s.rip + 3 = _
    rw [p72.pc,BitVec.add_assoc]
    rfl
  have bit : Cc.ae.eval u73.flags = decide (max d.floor h.prior ≤ h.seq) := by
    change Cc.ae.eval (Flags.sub .q s.regs.r13 s.regs.r9 s.flags) = _
    by_cases b : max d.floor h.prior ≤ h.seq
    · simp [Cc.eval,carry,q.seq,q.prior,left,right,b,Nat.not_lt.mpr b]
    · simp [Cc.eval,carry,q.seq,q.prior,left,right,b,Nat.lt_of_not_ge b]
  have r73 := site73 e p73
  have run := r72.append (r73)
  let t := {u73 with rip := (buffers a).entry + BitVec.ofNat 64 (if max d.floor h.prior ≤ h.seq then 308 else 285)}
  have eq : op7317 u73 = t := by
    unfold op7317 t
    rw [bit,p73.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 283 + 2+23 =
        a.b.entry + BitVec.ofNat 64 308 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 308) (by decide),if_true]
    by_cases b : max d.floor h.prior ≤ h.seq <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,testSeqLog,List.cons_append,List.nil_append,p72.pc,p73.pc] using run

def testLiveLog (p : Buffers) : List Event :=
  [⟨p.entry + 308, 3, []⟩,
   ⟨p.entry + 311, 6, []⟩]

theorem testLive (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p80 : At a s 308) :
    ∃ t, Runs a (testLiveLog a.b) s t ∧ Choices a h d t ∧
      At a t (if max d.floor h.prior ≤ d.inUse then 455 else 317) := by
  have c := q.base
  have left : (BitVec.ofNat 64 (d.inUse)).toNat = d.inUse := nat64 ((hd ▸ entryLiveBound a : d.inUse < 2^64))
  have right : (BitVec.ofNat 64 (max d.floor h.prior)).toNat = max d.floor h.prior := nat64 ((by have v := z.floorBound a; unfold newFloor at v; rw [hd] at v; exact v : max d.floor h.prior < 2^64))
  let u81 := op4d39c8 s
  have r80 := site80 e p80
  have p81 : At a u81 311 := by
    refine ⟨?_,p80.live,p80.frame⟩
    change s.rip + 3 = _
    rw [p80.pc,BitVec.add_assoc]
    rfl
  have bit : Cc.ae.eval u81.flags = decide (max d.floor h.prior ≤ d.inUse) := by
    change Cc.ae.eval (Flags.sub .q s.regs.r8 s.regs.r9 s.flags) = _
    by_cases b : max d.floor h.prior ≤ d.inUse
    · simp [Cc.eval,carry,q.live,q.prior,left,right,b,Nat.not_lt.mpr b]
    · simp [Cc.eval,carry,q.live,q.prior,left,right,b,Nat.lt_of_not_ge b]
  have r81 := site81 e p81
  have run := r80.append (r81)
  let t := {u81 with rip := (buffers a).entry + BitVec.ofNat 64 (if max d.floor h.prior ≤ d.inUse then 455 else 317)}
  have eq : op0f838a000000 u81 = t := by
    unfold op0f838a000000 t
    rw [bit,p81.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 311 + 6+138 =
        a.b.entry + BitVec.ofNat 64 455 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 455) (by decide),if_true]
    by_cases b : max d.floor h.prior ≤ d.inUse <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,testLiveLog,List.cons_append,List.nil_append,p80.pc,p81.pc] using run

def testBothLog (p : Buffers) : List Event :=
  [⟨p.entry + 317, 3, []⟩,
   ⟨p.entry + 320, 6, []⟩]

theorem testBoth (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p82 : At a s 317) :
    ∃ t, Runs a (testBothLog a.b) s t ∧ Choices a h d t ∧
      At a t (if d.extra < max d.floor h.prior then 658 else 326) := by
  have c := q.base
  have left : (BitVec.ofNat 64 (d.extra)).toNat = d.extra := nat64 ((hd ▸ entrySpareBound a : d.extra < 2^64))
  have right : (BitVec.ofNat 64 (max d.floor h.prior)).toNat = max d.floor h.prior := nat64 ((by have v := z.floorBound a; unfold newFloor at v; rw [hd] at v; exact v : max d.floor h.prior < 2^64))
  let u83 := op4d39cb s
  have r82 := site82 e p82
  have p83 : At a u83 320 := by
    refine ⟨?_,p82.live,p82.frame⟩
    change s.rip + 3 = _
    rw [p82.pc,BitVec.add_assoc]
    rfl
  have bit : Cc.b.eval u83.flags = decide (d.extra < max d.floor h.prior) := by
    change (Flags.sub .q s.regs.r11 s.regs.r9 s.flags).cf = _
    rw [carry,q.spare,q.prior,left,right]
  have r83 := site83 e p83
  have run := r82.append (r83)
  let t := {u83 with rip := (buffers a).entry + BitVec.ofNat 64 (if d.extra < max d.floor h.prior then 658 else 326)}
  have eq : op0f824c010000 u83 = t := by
    unfold op0f824c010000 t
    rw [bit,p83.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 320 + 6+332 =
        a.b.entry + BitVec.ofNat 64 658 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 658) (by decide),if_true]
    by_cases b : d.extra < max d.floor h.prior <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,testBothLog,List.cons_append,List.nil_append,p82.pc,p83.pc] using run

def testSpareLog (p : Buffers) : List Event :=
  [⟨p.entry + 455, 3, []⟩,
   ⟨p.entry + 458, 2, []⟩]

theorem testSpare (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p112 : At a s 455) :
    ∃ t, Runs a (testSpareLog a.b) s t ∧ Choices a h d t ∧
      At a t (if max d.floor h.prior ≤ d.extra then 499 else 460) := by
  have c := q.base
  have left : (BitVec.ofNat 64 (d.extra)).toNat = d.extra := nat64 ((hd ▸ entrySpareBound a : d.extra < 2^64))
  have right : (BitVec.ofNat 64 (max d.floor h.prior)).toNat = max d.floor h.prior := nat64 ((by have v := z.floorBound a; unfold newFloor at v; rw [hd] at v; exact v : max d.floor h.prior < 2^64))
  let u113 := op4d39cb s
  have r112 := site112 e p112
  have p113 : At a u113 458 := by
    refine ⟨?_,p112.live,p112.frame⟩
    change s.rip + 3 = _
    rw [p112.pc,BitVec.add_assoc]
    rfl
  have bit : Cc.ae.eval u113.flags = decide (max d.floor h.prior ≤ d.extra) := by
    change Cc.ae.eval (Flags.sub .q s.regs.r11 s.regs.r9 s.flags) = _
    by_cases b : max d.floor h.prior ≤ d.extra
    · simp [Cc.eval,carry,q.spare,q.prior,left,right,b,Nat.not_lt.mpr b]
    · simp [Cc.eval,carry,q.spare,q.prior,left,right,b,Nat.lt_of_not_ge b]
  have r113 := site113 e p113
  have run := r112.append (r113)
  let t := {u113 with rip := (buffers a).entry + BitVec.ofNat 64 (if max d.floor h.prior ≤ d.extra then 499 else 460)}
  have eq : op7327 u113 = t := by
    unfold op7327 t
    rw [bit,p113.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 458 + 2+39 =
        a.b.entry + BitVec.ofNat 64 499 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 499) (by decide),if_true]
    by_cases b : max d.floor h.prior ≤ d.extra <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,testSpareLog,List.cons_append,List.nil_append,p112.pc,p113.pc] using run

end Quic.FrameNewCid.X86_64
