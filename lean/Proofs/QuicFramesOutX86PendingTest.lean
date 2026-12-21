import Proofs.QuicFramesOutX86PendingBack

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

variable {n : Nat}

open Quic.Expected.AppPending.Baseline (returnPC publicInputs)
open Quic.Expected.AppPending (read64)

def queryTestLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+171,6,[(.read,cell p b 48,8)]⟩,
   ⟨b.entry+177,6,[]⟩]

theorem queryTestScope (e : Loaded l a) : Scoped os.profile a.b (queryTestLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 171)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 48,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (g.frameWord (off := 48) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 177)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem queryTest (e : Loaded l a) (h : Active a s 171 n) {v : Address}
    (answer : read64 s.mem.read (scratchAt os.profile a.b 16) = v) :
    ∃ t, Path engine os.profile a.b (queryTestLog os.profile a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if v = 0 then 608 else 183) n := by
  have g := e.geometry
  have addr : scratchAt os.profile a.b 16 = cell os.profile a.b 48 := by cases os <;> rfl
  have loc : s.regs.rsp+48 = cell os.profile a.b 48 := by
    rw [h.sp];rfl
  have value : s.mem.readSize .q (s.regs.rsp+48) = v := by
    rw [loc,← addr,Quic.AppPending.X86_64.read64_bytes,answer]
  let u := inst171 s
  have r0 := at_inst171 e h.frame h.live h.pc
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,6,[(.read,s.regs.rsp+48,8)]⟩] s u at r0
  rw [h.pc,loc] at r0
  have p1 : u.rip = a.b.entry+177 := by
    change s.rip+6 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst177 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (queryTestLog os.profile a.b) s (inst177 u) := by
    simpa [observe,p1,queryTestLog] using r0.append r1
  have flag : Cc.e.eval u.flags = decide (v = 0) := by
    change Cc.e.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rsp+48)) 0 s.flags) = _
    rw [value,cmpEq]
  rw [inst177,flag] at path
  by_cases take : v = 0
  · have target : u.rip+6+425 = a.b.entry+608 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+608) = true := (e.executable _ (g.site (d := 608) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos take] at path ⊢
    rw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u.rip+6 = a.b.entry+183 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg take,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

end Quic.FramesOut.X86_64
