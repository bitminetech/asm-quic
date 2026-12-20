import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64MoveSites

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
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
  [⟨b.entry+864,4,[]⟩]

theorem positiveLossScope (e : Loaded l a) : Scoped os.profile a.b (positiveLossLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 864)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem positiveLoss (e : Loaded l a) (src : DataAt a s 864 q)
    (actual : (reg s 0).toNat = n) (positive : 0 < n) :
    ∃ t, Path engine os.profile a.b (positiveLossLog a.b) s t ∧
      DataAt a t 868 q ∧ (reg t 0).toNat = n := by
  have h := src.1
  have p0 : s.pc = a.b.entry+864 := h.pc
  have path := at_inst864 e h.frame h.live p0
  have nz : reg s 0 ≠ 0 := by rw [ne_eq,← BitVec.toNat_inj,actual];exact Nat.ne_of_gt positive
  have pc : s.pc+4 = a.b.entry+868 := by rw [p0,BitVec.add_assoc];rfl
  rw [inst864,if_neg nz] at path
  exact ⟨_,path,src.step ⟨h.frame,pc,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩ rfl,actual⟩

end Quic.StreamOut.ARM64
