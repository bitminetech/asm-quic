import Proofs.QuicOnCRX86Events
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidX86Queue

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

def duplicateLiveLog (p : Buffers) : List Event :=
  [⟨p.entry + 499, 3, []⟩,
   ⟨p.entry + 502, 2, []⟩]

theorem duplicateLive (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p124 : At a s 499) :
    ∃ t, Runs a (duplicateLiveLog a.b) s t ∧ Choices a h d t ∧
      At a t (if h.seq = d.inUse then 626 else 504) := by
  have c := q.base
  have same : BitVec.ofNat 64 (h.seq) = BitVec.ofNat 64 (d.inUse) ↔ h.seq = d.inUse :=
    same64 (Nat.lt_trans z.seqBound (by decide)) ((hd ▸ entryLiveBound a : d.inUse < 2^64))
  let u125 := op4d39c5 s
  have r124 := site124 e p124
  have p125 : At a u125 502 := by
    refine ⟨?_,p124.live,p124.frame⟩
    change s.rip + 3 = _
    rw [p124.pc,BitVec.add_assoc]
    rfl
  have bit : Cc.e.eval u125.flags = decide (h.seq = d.inUse) := by
    change Cc.e.eval (Flags.sub .q s.regs.r13 s.regs.r8 s.flags) = _
    rw [eqCompare,q.seq,q.live]
    exact decide_eq_decide.mpr same
  have r125 := site125 e p125
  have run := r124.append (r125)
  let t := {u125 with rip := (buffers a).entry + BitVec.ofNat 64 (if h.seq = d.inUse then 626 else 504)}
  have eq : op747a u125 = t := by
    unfold op747a t
    rw [bit,p125.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 502 + 2+122 =
        a.b.entry + BitVec.ofNat 64 626 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 626) (by decide),if_true]
    by_cases b : h.seq = d.inUse <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,duplicateLiveLog,List.cons_append,List.nil_append,p124.pc,p125.pc] using run

def duplicateSpareLog (p : Buffers) : List Event :=
  [⟨p.entry + 504, 3, []⟩,
   ⟨p.entry + 507, 2, []⟩]

theorem duplicateSpare (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p126 : At a s 504) :
    ∃ t, Runs a (duplicateSpareLog a.b) s t ∧ Choices a h d t ∧
      At a t (if h.seq = d.extra then 626 else 509) := by
  have c := q.base
  have same : BitVec.ofNat 64 (h.seq) = BitVec.ofNat 64 (d.extra) ↔ h.seq = d.extra :=
    same64 (Nat.lt_trans z.seqBound (by decide)) ((hd ▸ entrySpareBound a : d.extra < 2^64))
  let u127 := op4d39dd s
  have r126 := site126 e p126
  have p127 : At a u127 507 := by
    refine ⟨?_,p126.live,p126.frame⟩
    change s.rip + 3 = _
    rw [p126.pc,BitVec.add_assoc]
    rfl
  have bit : Cc.e.eval u127.flags = decide (h.seq = d.extra) := by
    change Cc.e.eval (Flags.sub .q s.regs.r13 s.regs.r11 s.flags) = _
    rw [eqCompare,q.seq,q.spare]
    exact decide_eq_decide.mpr same
  have r127 := site127 e p127
  have run := r126.append (r127)
  let t := {u127 with rip := (buffers a).entry + BitVec.ofNat 64 (if h.seq = d.extra then 626 else 509)}
  have eq : op7475 u127 = t := by
    unfold op7475 t
    rw [bit,p127.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 507 + 2+117 =
        a.b.entry + BitVec.ofNat 64 626 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 626) (by decide),if_true]
    by_cases b : h.seq = d.extra <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,duplicateSpareLog,List.cons_append,List.nil_append,p126.pc,p127.pc] using run

def emptySpareLog (p : Buffers) : List Event :=
  [⟨p.entry + 509, 4, []⟩,
   ⟨p.entry + 513, 2, []⟩]

theorem emptySpare (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop)
    (q : Choices a h d s) (p128 : At a s 509) :
    ∃ t, Runs a (emptySpareLog a.b) s t ∧ Choices a h d t ∧
      At a t (if d.extra = absent then 520 else 515) := by
  have c := q.base
  have same : BitVec.ofNat 64 (d.extra) = BitVec.ofNat 64 (absent) ↔ d.extra = absent :=
    same64 ((hd ▸ entrySpareBound a : d.extra < 2^64)) (by decide)
  let u129 := op4983fbff s
  have r128 := site128 e p128
  have p129 : At a u129 513 := by
    refine ⟨?_,p128.live,p128.frame⟩
    change s.rip + 4 = _
    rw [p128.pc,BitVec.add_assoc]
    rfl
  have bit : Cc.e.eval u129.flags = decide (d.extra = absent) := by
    change Cc.e.eval (Flags.sub .q s.regs.r11 (BitVec.ofNat 64 absent) s.flags) = _
    rw [eqCompare,q.spare]
    exact decide_eq_decide.mpr same
  have r129 := site129 e p129
  have run := r128.append (r129)
  let t := {u129 with rip := (buffers a).entry + BitVec.ofNat 64 (if d.extra = absent then 520 else 515)}
  have eq : op7405 u129 = t := by
    unfold op7405 t
    rw [bit,p129.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 513 + 2+5 =
        a.b.entry + BitVec.ofNat 64 520 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 520) (by decide),if_true]
    by_cases b : d.extra = absent <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,emptySpareLog,List.cons_append,List.nil_append,p128.pc,p129.pc] using run

end Quic.FrameNewCid.X86_64
