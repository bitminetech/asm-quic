import Proofs.QuicFrameStreamARM64Width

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

def roomLog (p : Buffers) : List Event :=
  [⟨p.entry + 96, 4, []⟩,
   ⟨p.entry + 100, 4, []⟩]

theorem room (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    (hi : i < a.input.q.stop) (q : Selected a xs k i s) (p24 : At a s 96) :
    ∃ t, Runs a (roomLog (buffers a)) s t ∧ Selected a xs k i t ∧
      At a t (if a.input.q.stop < i + widthAt a i then 236 else 104) := by
  have z := q.reading
  have h := z.fixed
  have c := h.base
  have cap := a.input.cap
  have width : widthAt a i ≤ 8 := (V3.size _ _ _).2
  have count : (BitVec.ofNat 64 (widthAt a i)).toNat = widthAt a i := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have enough : (BitVec.ofNat 64 a.input.q.stop - BitVec.ofNat 64 i).toNat = a.input.q.stop - i := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def];simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  let u25 := opeb0400bf s
  have r24 := site24 e p24
  have p25 : At a u25 100 := by
    refine ⟨?_,p24.live,p24.frame⟩
    change s.pc + 4 = _
    rw [p24.pc,BitVec.add_assoc]
    rfl
  have run := r24.append (site25 e p25)
  have bit : ConditionHolds .CC u25.pstate = decide (a.input.q.stop < i + widthAt a i) := by
    change (!(compareFlags (reg s 5) (reg s 4)).c) = _
    rw [compareCarry,q.available,q.width,count,enough]
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  let t := {u25 with pc := (buffers a).entry + BitVec.ofNat 64 (if a.input.q.stop < i + widthAt a i then 236 else 104)}
  have eq : op54000443 u25 = t := by
    unfold op54000443 t
    rw [bit,p25.pc]
    by_cases b : a.input.q.stop < i + widthAt a i <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,h.words,h.state,h.packet,h.output,h.kind,h.stop,h.src,h.ptr,h.mask⟩,z.cursor⟩,q.first,q.width,q.available⟩,rfl,c.live,c.frame⟩
  simpa only [observe,roomLog,List.cons_append,List.nil_append] using run

end Quic.FrameStream.ARM64
