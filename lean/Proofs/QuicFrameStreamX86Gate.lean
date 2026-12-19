import Proofs.QuicVgetX86_64
import Proofs.QuicFrameStreamX86Begin

namespace Quic.FrameStream.X86_64

open X86
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.Vget.X86_64 (carry allOnes)

theorem canonicalAt (e : Loaded load a) {i : Nat} (hi : i < 258) :
    canonical (a.b.entry + BitVec.ofNat 64 i) = true :=
  (e.executable _ ⟨a.b.code os.profile, by simp [Buffers.images],
    e.geometry.site (d := i) (by rw [size]; exact hi)⟩).2

theorem andZero (x y : Address) (u : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .q (x &&& y) u f) = decide (x &&& y = 0#64) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,allOnes]

def gateLog (p : Buffers) : List Event :=
  [⟨p.entry + 53, 3, []⟩,
   ⟨p.entry + 56, 3, []⟩,
   ⟨p.entry + 59, 2, []⟩]

theorem gate (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    (q : Reading a xs k i s) (p16 : At a s 53) :
    ∃ t, Runs a (gateLog (buffers a)) s t ∧ Produced a xs k i 0 t ∧
      At a t (if BitVec.ofNat 64 a.input.q.kind &&& k = 0#64 then 137 else 61) := by
  have h := q.fixed
  have c := h.base
  let u17 := op4531c9 s
  have r16 := site16 e p16
  have p17 : At a u17 56 := by
    refine ⟨?_,p16.live,p16.frame⟩
    change s.rip + 3 = _
    rw [p16.pc,BitVec.add_assoc]
    rfl
  let u18 := op4d85dd u17
  have r17 := site17 e p17
  have p18 : At a u18 59 := by
    refine ⟨?_,p17.live,p17.frame⟩
    change u17.rip + 3 = _
    rw [p17.pc,BitVec.add_assoc]
    rfl
  have first := r16.append (r17)
  have run := first.append (site18 e p18)
  have bit : Cc.e.eval u18.flags = decide (BitVec.ofNat 64 a.input.q.kind &&& k = 0#64) := by
    change Cc.e.eval (Flags.logic .q (s.regs.r13 &&& s.regs.r11) _ _) = _
    rw [andZero,h.kind,h.mask]
  rw [show op4d85dd u17 = u18 from rfl] at run
  let t := {u18 with rip := (buffers a).entry + BitVec.ofNat 64 (if BitVec.ofNat 64 a.input.q.kind &&& k = 0#64 then 137 else 61)}
  have eq : op744c u18 = t := by
    unfold op744c t
    rw [bit,p18.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 59 + 2+76 =
        a.b.entry + BitVec.ofNat 64 137 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 137) (by decide),if_true]
    by_cases b : BitVec.ofNat 64 a.input.q.kind &&& k = 0#64 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,h.words,h.state,h.packet,h.output,h.kind,h.stop,h.src,h.ptr,h.mask⟩,q.cursor⟩,rfl⟩,rfl,c.live,c.frame⟩
  simpa only [observe,gateLog,List.cons_append,List.nil_append,p16.pc,p17.pc,p18.pc] using run

end Quic.FrameStream.X86_64
