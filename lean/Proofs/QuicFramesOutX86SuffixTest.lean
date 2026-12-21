import Proofs.QuicFramesOutX86ZeroSites
import Proofs.QuicFramesOutWord

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

def suffixTestLog (b : Buffers) : List Event :=
  [⟨b.entry+439,8,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+447,2,[]⟩]

theorem suffixTestScope (e : Loaded l a) : Scoped os.profile a.b (suffixTestLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 439)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads os.profile a.b (a.b.connection+72) 8 from .inl (flagRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 447)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem suffixTest (e : Loaded l a) (h : Active a s 439 n) {flags : Address}
    (data : guardWord a.b s = flags) :
    ∃ t, Path engine os.profile a.b (suffixTestLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 1024 ≠ 0 then 457 else 449) n := by
  have p0 : s.rip = a.b.entry + 439 := h.pc
  have value : s.mem.readSize .q (s.regs.rbx+72) = flags := by
    rw [h.connection]; exact data
  let u1 := inst439 s
  have r0 := at_inst439 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,8,[(.read,s.regs.rbx+72,8)]⟩] s u1 at r0
  rw [p0,h.connection] at r0
  have p1 : u1.rip = a.b.entry + 447 := by
    change s.rip + 8 = _
    rw [p0,BitVec.add_assoc]; rfl
  have r1 := at_inst447 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 (inst447 u1) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (suffixTestLog a.b) s (inst447 u1) :=
    r0.append (r1)
  have branch : Cc.ne.eval u1.flags = decide (flags &&& 1024 ≠ 0) := by
    change (!Cc.e.eval (Flags.logic .q (s.mem.readSize .q (s.regs.rbx+72) &&& 1024) s.undefBit.1 s.flags)) = _
    rw [logicZero,value]
    by_cases eq : flags &&& 1024 = 0 <;> simp [eq]
  rw [inst447,branch] at path
  by_cases chosen : flags &&& 1024 ≠ 0
  · have target : u1.rip+2+8 = a.b.entry+457 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+457) = true :=
      (e.executable _ (e.geometry.site (d := 457) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u1.rip+2 = a.b.entry+449 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

end Quic.FramesOut.X86_64
