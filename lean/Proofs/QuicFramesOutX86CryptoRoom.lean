import Proofs.QuicFramesOutX86CryptoRoomSites

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu} {n : Nat}

def cryptoRoomLog (b : Buffers) : List Event :=
  [⟨b.entry+680,3,[]⟩,
   ⟨b.entry+683,3,[]⟩,
   ⟨b.entry+686,4,[]⟩,
   ⟨b.entry+690,6,[]⟩]

theorem cryptoRoomScope (e : Loaded l a) : Scoped os.profile a.b (cryptoRoomLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 680)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 683)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 686)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 690)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem cryptoRoom (e : Loaded l a) (h : Active a s 680 n) (fit : a.b.start + n ≤ 1184) :
    ∃ t, Path engine os.profile a.b (cryptoRoomLog a.b) s t ∧ t.mem = s.mem ∧ t.regs.rdx = a.b.limit - a.b.atByte n ∧
      Active a t (if 1184 - (a.b.start + n) ≤ 11 then 1029 else 696) n := by
  have p0 : s.rip = a.b.entry + 680 := h.pc
  let u1 := inst680 s
  have r0 := at_inst680 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry + 683 := by
    change s.rip + 3 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst683 u1
  have r1 := at_inst683 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry + 686 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst686 u2
  have r2 := at_inst686 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨u2.rip,4,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry + 690 := by
    change u2.rip + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  have r3 := at_inst690 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨u3.rip,6,[]⟩] u3 (inst690 u3) at r3
  rw [p3] at r3
  have path : Path engine os.profile a.b (cryptoRoomLog a.b) s (inst690 u3) :=
    r0.append (r1.append (r2.append (r3)))
  have branch : Cc.be.eval u3.flags = decide (1184 - (a.b.start + n) ≤ 11) := by
    change Cc.be.eval (Flags.sub .q (s.regs.r13-s.regs.r12) 11 u2.flags) = _
    rw [Quic.AckFrame.X86_64.cmpBE,h.limit,h.cursor,roomNat fit]; rfl
  rw [inst690,branch] at path
  by_cases chosen : 1184 - (a.b.start + n) ≤ 11
  · have target : u3.rip+6+333 = a.b.entry+1029 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1029) = true :=
      (e.executable _ (e.geometry.site (d := 1029) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,by change s.regs.r13 - s.regs.r12 = _;rw [h.limit,h.cursor],⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u3.rip+6 = a.b.entry+696 := by rw [p3,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,by change s.regs.r13 - s.regs.r12 = _;rw [h.limit,h.cursor],⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

end Quic.FramesOut.X86_64
