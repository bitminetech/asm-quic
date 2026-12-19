import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidX86Locate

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

def sequenceOrderLog (p : Buffers) : List Event :=
  [⟨p.entry + 154, 3, []⟩,
   ⟨p.entry + 157, 6, []⟩]

theorem sequenceOrder (e : Loaded load a) {seq prior : Varint} {i : Nat}
    (q : Positioned a seq prior i s) (p44 : At a s 154) :
    ∃ t, Runs a (sequenceOrderLog a.b) s t ∧ Positioned a seq prior i t ∧
      At a t (if seq.val < prior.val then 683 else 163) := by
  have c := q.base
  have left : (BitVec.ofNat 64 seq.val).toNat = seq.val := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_trans seq.isLt (by decide))]
  have right : (BitVec.ofNat 64 prior.val).toNat = prior.val := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_trans prior.isLt (by decide))]
  let u45 := op4d39cd s
  have r44 := site44 e p44
  have p45 : At a u45 157 := by
    refine ⟨?_,p44.live,p44.frame⟩
    change s.rip + 3 = _
    rw [p44.pc,BitVec.add_assoc]
    rfl
  have bit : Cc.b.eval u45.flags = decide (seq.val < prior.val) := by
    change (Flags.sub .q s.regs.r13 s.regs.r9 s.flags).cf = _
    rw [carry,q.seq,q.prior,left,right]
  have r45 := site45 e p45
  have run := r44.append (r45)
  let t := {u45 with rip := (buffers a).entry + BitVec.ofNat 64 (if seq.val < prior.val then 683 else 163)}
  have eq : op0f8208020000 u45 = t := by
    unfold op0f8208020000 t
    rw [bit,p45.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 157 + 6+520 =
        a.b.entry + BitVec.ofNat 64 683 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 683) (by decide),if_true]
    by_cases b : seq.val < prior.val <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.packet,q.output,q.stop,q.cursor,q.seq,q.prior⟩,rfl,c.live,c.frame⟩
  simpa only [observe,sequenceOrderLog,List.cons_append,List.nil_append,p44.pc,p45.pc] using run

def lengthRoomLog (p : Buffers) : List Event :=
  [⟨p.entry + 163, 3, []⟩,
   ⟨p.entry + 166, 6, []⟩]

theorem lengthRoom (e : Loaded load a) {seq prior : Varint} {i : Nat}
    (cursor : i ≤ a.input.q.stop) (q : Positioned a seq prior i s) (p46 : At a s 163) :
    ∃ t, Runs a (lengthRoomLog a.b) s t ∧ Positioned a seq prior i t ∧
      At a t (if a.input.q.stop ≤ i then 683 else 172) := by
  have c := q.base
  have left : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt cursor e.cap)]
  have right : (BitVec.ofNat 64 a.input.q.stop).toNat = a.input.q.stop := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (e.cap)]
  let u47 := op4939f2 s
  have r46 := site46 e p46
  have p47 : At a u47 166 := by
    refine ⟨?_,p46.live,p46.frame⟩
    change s.rip + 3 = _
    rw [p46.pc,BitVec.add_assoc]
    rfl
  have bit : Cc.ae.eval u47.flags = decide (a.input.q.stop ≤ i) := by
    change Cc.ae.eval (Flags.sub .q s.regs.r10 s.regs.rsi s.flags) = _
    by_cases b : a.input.q.stop ≤ i
    · simp [Cc.eval,carry,q.cursor,q.stop,left,right,b,Nat.not_lt.mpr b]
    · simp [Cc.eval,carry,q.cursor,q.stop,left,right,b,Nat.lt_of_not_ge b]
  have r47 := site47 e p47
  have run := r46.append (r47)
  let t := {u47 with rip := (buffers a).entry + BitVec.ofNat 64 (if a.input.q.stop ≤ i then 683 else 172)}
  have eq : op0f83ff010000 u47 = t := by
    unfold op0f83ff010000 t
    rw [bit,p47.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 166 + 6+511 =
        a.b.entry + BitVec.ofNat 64 683 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 683) (by decide),if_true]
    by_cases b : a.input.q.stop ≤ i <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.packet,q.output,q.stop,q.cursor,q.seq,q.prior⟩,rfl,c.live,c.frame⟩
  simpa only [observe,lengthRoomLog,List.cons_append,List.nil_append,p46.pc,p47.pc] using run

end Quic.FrameNewCid.X86_64
