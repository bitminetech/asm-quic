import Proofs.QuicFramesOutX86AckCount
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

def ackTimerLog (b : Buffers) : List Event :=
  [⟨b.entry+115,7,[(.read,b.arena+208,8)]⟩,
   ⟨b.entry+122,4,[(.read,b.sprec+48,8)]⟩,
   ⟨b.entry+126,2,[]⟩]

theorem ackTimerScope (e : Loaded l a) : Scoped os.profile a.b (ackTimerLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 115)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.arena+208,8)) (show reads os.profile a.b (a.b.arena+208) 8 from .inl g.clockRead))) ?_
  refine Scoped.cons (g.observed (d := 122)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.sprec+48,8)) (show reads os.profile a.b (a.b.sprec+48) 8 from .inl (g.spaceRead (i := 48) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 126)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem ackTimer (e : Loaded l a) (start : Opened a s 115) :
    ∃ t, Path engine os.profile a.b (ackTimerLog a.b) s t ∧
      Opened a t (if a.b.ackAt.toNat ≤ a.b.now then 183 else 128) := by
  have g := e.geometry
  have h := start.1
  have data := start.ackData e
  have p0 : s.rip = a.b.entry+115 := h.pc
  let u1 := inst115 s
  have r0 := at_inst115 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,7,[(.read,s.regs.r15+208,8)]⟩] s u1 at r0
  rw [p0,h.arena] at r0
  have p1 : u1.rip = a.b.entry+122 := by
    change s.rip+7 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst122 u1
  have r1 := at_inst122 (s := u1) e h.frame h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,4,[(.read,s.regs.r14+48,8)]⟩] u1 u2 at r1
  rw [p1,h.sprec] at r1
  have p2 : u2.rip = a.b.entry+126 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst126 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨u2.rip,2,[]⟩] u2 (inst126 u2) at r2
  rw [p2] at r2
  have run : Path engine os.profile a.b (ackTimerLog a.b) s (inst126 u2) :=
    r0.append (r1.append (r2))
  have cond : Cc.ae.eval u2.flags = decide (a.b.ackAt.toNat ≤ a.b.now) := by
    change Cc.ae.eval (Flags.sub .q (s.mem.readSize .q (s.regs.r15+208)) (s.mem.readSize .q (s.regs.r14+48)) s.flags) = _
    rw [unsignedCarry,h.arena,h.sprec,data.now,data.deadline,BitVec.toNat_ofNat,Nat.mod_eq_of_lt g.now]
    rfl
  rw [inst126,cond] at run
  by_cases late : a.b.ackAt.toNat ≤ a.b.now
  · have target : u2.rip+2+55 = a.b.entry+183 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+183) = true := (e.executable _ (g.site (d := 183) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos late,target,Cpu.setRipChecked,if_pos canon] at run ⊢
    exact ⟨_,run,⟨⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,start.2⟩⟩
  · have target : u2.rip+2 = a.b.entry+128 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg late,target] at run ⊢
    exact ⟨_,run,⟨⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,start.2⟩⟩

end Quic.FramesOut.X86_64
