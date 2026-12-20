import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86MoveSites

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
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
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

variable {n : Nat}

def positiveLossLog (b : Buffers) : List Event :=
  [⟨b.entry+942,3,[]⟩,
   ⟨b.entry+945,6,[]⟩]

theorem positiveLossScope (e : Loaded l a) : Scoped os.profile a.b (positiveLossLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 942)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 945)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem positiveLoss (e : Loaded l a) (src : DataAt a s 942 q)
    (actual : s.regs.rax.toNat = n) (positive : 0 < n) :
    ∃ t, Path engine os.profile a.b (positiveLossLog a.b) s t ∧
      DataAt a t 951 q ∧ t.regs.rax.toNat = n := by
  have h := src.1
  have p0 : s.rip = a.b.entry+942 := h.pc
  let u := inst942 s
  have r0 := at_inst942 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u at r0
  rw [p0] at r0
  have p1 : u.rip = a.b.entry+945 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst945 (s := u) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u.rip,6,[]⟩] u (inst945 u) at r1
  rw [p1] at r1
  have nz : s.regs.rax ≠ 0 := by rw [ne_eq,← BitVec.toNat_inj,actual];exact Nat.ne_of_gt positive
  have no : Cc.e.eval u.flags = false := by
    change Cc.e.eval (Flags.logic .q s.regs.rax s.undefBit.1 s.flags) = _
    rw [logicZero,decide_eq_false nz]
  have pc : u.rip+6 = a.b.entry+951 := by rw [p1,BitVec.add_assoc];rfl
  simp only [inst945,no,Bool.false_eq_true,if_false] at r1
  exact ⟨_,r0.append r1,src.step ⟨h.frame,pc,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩ rfl,actual⟩

end Quic.StreamOut.X86_64
