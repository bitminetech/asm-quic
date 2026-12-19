import Proofs.QuicFrameNewCidX86Store

namespace Quic.FrameNewCid.X86_64

open X86
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def advanceLog (p : Buffers) : List Event :=
  [⟨p.entry + 132, 3, []⟩,
   ⟨p.entry + 135, 4, []⟩,
   ⟨p.entry + 139, 2, []⟩]

theorem advanceField (e : Loaded load a) {xs : List Address} {k v : Address} {i : Nat}
    (q : Produced a xs k i v s) (p42 : At a s 132)
    (choice : k = 16#64 ∨ k = 8#64) :
    ∃ t, Runs a (advanceLog (buffers a)) s t ∧ Produced a xs (k >>> (1 : Nat)) i v t ∧
      At a t (if k ≠ 8#64 then 49 else 141) := by
  have h := q.reading.fixed
  have c := h.base
  let u43 := op49d1eb s
  have r42 := site38 e p42
  have p43 : At a u43 135 := by
    refine ⟨?_,p42.live,p42.frame⟩
    change s.rip + 3 = _
    rw [p42.pc,BitVec.add_assoc]
    rfl
  let u44 := op4983fb04 u43
  have r43 := site39 e p43
  have p44 : At a u44 139 := by
    refine ⟨?_,p43.live,p43.frame⟩
    change u43.rip + 4 = _
    rw [p43.pc,BitVec.add_assoc]
    rfl
  have pre := r42.append (r43)
  have run := pre.append (site40 e p44)
  have shiftedMask : u44.regs.r11 = k >>> (1 : Nat) := by
    change (Quic.V3.X86_64.shifted s .shr .q .r11 1 3).regs.r11 = _
    rw [Quic.V3.X86_64.readShifted]
    simp only [Regs.set,Regs.get]
    rw [h.mask]
    rcases choice with rfl|rfl <;> rfl
  have bit : Cc.ne.eval u44.flags = decide (k ≠ 8#64) := by
    change Cc.ne.eval (Flags.sub .q u44.regs.r11 4 u43.flags) = _
    rw [shiftedMask]
    rcases choice with rfl|rfl <;> rfl
  rw [show op4983fb04 u43 = u44 from rfl] at run
  let t := {u44 with rip := (buffers a).entry + BitVec.ofNat 64 (if k ≠ 8#64 then 49 else 141)}
  have eq : op75a4 u44 = t := by
    unfold op75a4 t
    rw [bit,p44.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 139 + 2+(-92) =
        a.b.entry + BitVec.ofNat 64 49 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 49) (by decide),if_true]
    by_cases b : k ≠ 8#64 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,h.words,h.state,h.packet,h.output,h.stop,h.src,h.ptr,shiftedMask⟩,q.reading.cursor⟩,q.result⟩,rfl,c.live,c.frame⟩
  simpa only [observe,advanceLog,List.nil_append,List.cons_append,p42.pc,p43.pc,p44.pc] using run

end Quic.FrameNewCid.X86_64
