import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64Locate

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

def sequenceOrderLog (p : Buffers) : List Event :=
  [⟨p.entry + 160, 4, []⟩,
   ⟨p.entry + 164, 4, []⟩]

theorem sequenceOrder (e : Loaded load a) {seq prior : Varint} {i : Nat}
    (q : Positioned a seq prior i s) (p40 : At a s 160) :
    ∃ t, Runs a (sequenceOrderLog a.b) s t ∧ Positioned a seq prior i t ∧
      At a t (if seq.val < prior.val then 596 else 168) := by
  have c := q.base
  have left : (BitVec.ofNat 64 seq.val).toNat = seq.val := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_trans seq.isLt (by decide))]
  have right : (BitVec.ofNat 64 prior.val).toNat = prior.val := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_trans prior.isLt (by decide))]
  let u41 := opeb0602df s
  have r40 := site40 e p40
  have p41 : At a u41 164 := by
    refine ⟨?_,p40.live,p40.frame⟩
    change s.pc + 4 = _
    rw [p40.pc,BitVec.add_assoc]
    rfl
  have bit : ConditionHolds .CC u41.pstate = decide (seq.val < prior.val) := by
    change (!(compareFlags (reg s 22) (reg s 6)).c) = _
    rw [compareCarry,q.seq,q.prior,left,right]
    apply Bool.eq_iff_iff.mpr
    simp
  have r41 := site41 e p41
  have run := r40.append (r41)
  let t := {u41 with pc := (buffers a).entry + BitVec.ofNat 64 (if seq.val < prior.val then 596 else 168)}
  have eq : op54000d83 u41 = t := by
    unfold op54000d83 t
    rw [bit,p41.pc]
    by_cases b : seq.val < prior.val <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.packet,q.output,q.stop,q.cursor,q.seq,q.prior⟩,rfl,c.live,c.frame⟩
  simpa only [observe,sequenceOrderLog,List.cons_append,List.nil_append] using run

def lengthRoomLog (p : Buffers) : List Event :=
  [⟨p.entry + 168, 4, []⟩,
   ⟨p.entry + 172, 4, []⟩]

theorem lengthRoom (e : Loaded load a) {seq prior : Varint} {i : Nat}
    (cursor : i ≤ a.input.q.stop) (q : Positioned a seq prior i s) (p42 : At a s 168) :
    ∃ t, Runs a (lengthRoomLog a.b) s t ∧ Positioned a seq prior i t ∧
      At a t (if a.input.q.stop ≤ i then 596 else 176) := by
  have c := q.base
  have left : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt cursor e.cap)]
  have right : (BitVec.ofNat 64 a.input.q.stop).toNat = a.input.q.stop := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (e.cap)]
  let u43 := opeb01013f s
  have r42 := site42 e p42
  have p43 : At a u43 172 := by
    refine ⟨?_,p42.live,p42.frame⟩
    change s.pc + 4 = _
    rw [p42.pc,BitVec.add_assoc]
    rfl
  have bit : ConditionHolds .CS u43.pstate = decide (a.input.q.stop ≤ i) := by
    change (compareFlags (reg s 9) (reg s 1)).c = _
    rw [compareCarry,q.cursor,q.stop,left,right]
  have r43 := site43 e p43
  have run := r42.append (r43)
  let t := {u43 with pc := (buffers a).entry + BitVec.ofNat 64 (if a.input.q.stop ≤ i then 596 else 176)}
  have eq : op54000d42 u43 = t := by
    unfold op54000d42 t
    rw [bit,p43.pc]
    by_cases b : a.input.q.stop ≤ i <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.packet,q.output,q.stop,q.cursor,q.seq,q.prior⟩,rfl,c.live,c.frame⟩
  simpa only [observe,lengthRoomLog,List.cons_append,List.nil_append] using run

end Quic.FrameNewCid.ARM64
