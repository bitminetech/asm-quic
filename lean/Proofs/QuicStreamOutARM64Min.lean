import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64ConnClamp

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

open Arm64
variable {n bound : Nat}

def minStreamLog (b : Buffers) : List Event :=
  [⟨b.entry+992,4,[]⟩,
   ⟨b.entry+996,4,[]⟩]

theorem minStreamScope (e : Loaded l a) : Scoped os.profile a.b (minStreamLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 992)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 996)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem minStream (e : Loaded l a) (src : CreditAt a s q 992 n)
    (cap : (reg s 12).toNat = bound) :
    ∃ t, Path engine os.profile a.b (minStreamLog a.b) s t ∧ t.mem = s.mem ∧
      CreditAt a t q 1000 (min n bound) := by
  have h := src.active
  have p0 : s.pc = a.b.entry+992 := h.pc
  let u := inst992 s
  have r0 := at_inst992 e h.frame h.live p0
  have p1 : u.pc = a.b.entry+996 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst996 (s := u) e h.frame h.live p1
  have pc : u.pc+4 = a.b.entry+1000 := by rw [p1,BitVec.add_assoc];rfl
  refine ⟨_,r0.append r1,rfl,⟨h.frame,pc,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,src.sent,src.last,?_⟩
  change (if ConditionHolds .LS (AddWithCarry64 (reg s 2) (~~~(reg s 12)) true).2
      then reg s 2 else reg s 12).toNat = _
  simp only [cmpLS,decide_eq_true_eq]
  exact wordMin src.bytesLeft cap

def minConnLog (b : Buffers) : List Event :=
  [⟨b.entry+1016,4,[]⟩,
   ⟨b.entry+1020,4,[]⟩]

theorem minConnScope (e : Loaded l a) : Scoped os.profile a.b (minConnLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1016)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1020)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem minConn (e : Loaded l a) (src : CreditAt a s q 1016 n)
    (cap : (reg s 12).toNat = bound) :
    ∃ t, Path engine os.profile a.b (minConnLog a.b) s t ∧ t.mem = s.mem ∧
      CreditAt a t q 1024 (min n bound) := by
  have h := src.active
  have p0 : s.pc = a.b.entry+1016 := h.pc
  let u := inst1016 s
  have r0 := at_inst1016 e h.frame h.live p0
  have p1 : u.pc = a.b.entry+1020 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1020 (s := u) e h.frame h.live p1
  have pc : u.pc+4 = a.b.entry+1024 := by rw [p1,BitVec.add_assoc];rfl
  refine ⟨_,r0.append r1,rfl,⟨h.frame,pc,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,src.sent,src.last,?_⟩
  change (if ConditionHolds .LS (AddWithCarry64 (reg s 2) (~~~(reg s 12)) true).2
      then reg s 2 else reg s 12).toNat = _
  simp only [cmpLS,decide_eq_true_eq]
  exact wordMin src.bytesLeft cap

end Quic.StreamOut.ARM64
