import Proofs.QuicVgetARM64
import Proofs.QuicFrameStreamARM64Begin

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

def gateLog (p : Buffers) : List Event :=
  [⟨p.entry + 56, 4, []⟩,
   ⟨p.entry + 60, 4, []⟩,
   ⟨p.entry + 64, 4, []⟩]

theorem gate (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    (q : Reading a xs k i s) (p14 : At a s 56) :
    ∃ t, Runs a (gateLog (buffers a)) s t ∧ Produced a xs k i 0 t ∧
      At a t (if BitVec.ofNat 64 a.input.q.kind &&& k = 0#64 then 140 else 68) := by
  have h := q.fixed
  have c := h.base
  let u15 := opd2800006 s
  have r14 := site14 e p14
  have p15 : At a u15 60 := by
    refine ⟨?_,p14.live,p14.frame⟩
    change s.pc + 4 = _
    rw [p14.pc,BitVec.add_assoc]
    rfl
  let u16 := opea0a02df u15
  have r15 := site15 e p15
  have p16 : At a u16 64 := by
    refine ⟨?_,p15.live,p15.frame⟩
    change u15.pc + 4 = _
    rw [p15.pc,BitVec.add_assoc]
    rfl
  have first := r14.append (r15)
  have run := first.append (site16 e p16)
  have bit : ConditionHolds .EQ u16.pstate = decide (BitVec.ofNat 64 a.input.q.kind &&& k = 0#64) := by
    change (reg s 22 &&& reg s 10 == 0#64) = _
    rw [h.kind,h.mask]
    apply Bool.eq_iff_iff.mpr
    simp
  let t := {u16 with pc := (buffers a).entry + BitVec.ofNat 64 (if BitVec.ofNat 64 a.input.q.kind &&& k = 0#64 then 140 else 68)}
  have eq : op54000260 u16 = t := by
    unfold op54000260 t
    rw [bit,p16.pc]
    by_cases b : BitVec.ofNat 64 a.input.q.kind &&& k = 0#64 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,h.words,h.state,h.packet,h.output,h.kind,h.stop,h.src,h.ptr,h.mask⟩,q.cursor⟩,rfl⟩,rfl,c.live,c.frame⟩
  simpa only [observe,gateLog,List.cons_append,List.nil_append] using run

end Quic.FrameStream.ARM64
