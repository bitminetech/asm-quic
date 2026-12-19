import Proofs.QuicFrameStreamARM64Gate

namespace Quic.FrameStream.ARM64

open Arm64
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.Vget.ARM64 (compareFlags compareCarry)

def nonemptyLog (p : Buffers) : List Event :=
  [⟨p.entry + 68, 4, []⟩,
   ⟨p.entry + 72, 4, []⟩]

theorem nonempty (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    (hi : i < 2^64)
    (q : Reading a xs k i s) (p17 : At a s 68) :
    ∃ t, Runs a (nonemptyLog (buffers a)) s t ∧ Reading a xs k i t ∧
      At a t (if a.input.q.stop ≤ i then 236 else 76) := by
  have z := q
  have h := z.fixed
  have c := h.base
  have left : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi]
  have right : (BitVec.ofNat 64 a.input.q.stop).toNat = a.input.q.stop := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt a.input.cap]
  let u18 := opeb01013f s
  have r17 := site17 e p17
  have p18 : At a u18 72 := by
    refine ⟨?_,p17.live,p17.frame⟩
    change s.pc + 4 = _
    rw [p17.pc,BitVec.add_assoc]
    rfl
  have run := r17.append (site18 e p18)
  have bit : ConditionHolds .CS u18.pstate = decide (a.input.q.stop ≤ i) := by
    change (compareFlags (reg s 9) (reg s 1)).c = _
    rw [compareCarry,z.cursor,h.stop,left,right]
  let t := {u18 with pc := (buffers a).entry + BitVec.ofNat 64 (if a.input.q.stop ≤ i then 236 else 76)}
  have eq : op54000522 u18 = t := by
    unfold op54000522 t
    rw [bit,p18.pc]
    by_cases b : a.input.q.stop ≤ i <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,h.words,h.state,h.packet,h.output,h.kind,h.stop,h.src,h.ptr,h.mask⟩,z.cursor⟩,rfl,c.live,c.frame⟩
  simpa only [observe,nonemptyLog,List.cons_append,List.nil_append] using run

def moreTestLog (p : Buffers) : List Event :=
  [⟨p.entry + 116, 4, []⟩,
   ⟨p.entry + 120, 4, []⟩]

theorem moreTest (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    {v : Address} {endAt : Nat} (cap : endAt < 2^64) (hi : i < 2^64)
    (q : Accumulating a xs k i endAt v s) (p29 : At a s 116) :
    ∃ t, Runs a (moreTestLog (buffers a)) s t ∧ Accumulating a xs k i endAt v t ∧
      At a t (if endAt ≤ i then 140 else 124) := by
  have z := q.partialValue.reading
  have h := z.fixed
  have c := h.base
  have left : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi]
  have right : (BitVec.ofNat 64 endAt).toNat = endAt := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt cap]
  let u30 := opeb04013f s
  have r29 := site29 e p29
  have p30 : At a u30 120 := by
    refine ⟨?_,p29.live,p29.frame⟩
    change s.pc + 4 = _
    rw [p29.pc,BitVec.add_assoc]
    rfl
  have run := r29.append (site30 e p30)
  have bit : ConditionHolds .CS u30.pstate = decide (endAt ≤ i) := by
    change (compareFlags (reg s 9) (reg s 4)).c = _
    rw [compareCarry,z.cursor,q.bound,left,right]
  let t := {u30 with pc := (buffers a).entry + BitVec.ofNat 64 (if endAt ≤ i then 140 else 124)}
  have eq : op540000a2 u30 = t := by
    unfold op540000a2 t
    rw [bit,p30.pc]
    by_cases b : endAt ≤ i <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨⟨⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,h.words,h.state,h.packet,h.output,h.kind,h.stop,h.src,h.ptr,h.mask⟩,z.cursor⟩,q.partialValue.result⟩,q.bound⟩,rfl,c.live,c.frame⟩
  simpa only [observe,moreTestLog,List.cons_append,List.nil_append] using run


end Quic.FrameStream.ARM64
