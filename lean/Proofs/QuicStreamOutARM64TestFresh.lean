import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64WantFin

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

variable {f : Bool} {n : Nat}

def testNewFinLog (b : Buffers) : List Event :=
  [⟨b.entry+1060,4,[]⟩]

theorem testNewFinScope (e : Loaded l a) : Scoped os.profile a.b (testNewFinLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1060)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem testNewFin (e : Loaded l a) (credit : CreditAt a s q 1060 n)
    (flag : reg s 1 = (finWord f)) :
    ∃ t, Path engine os.profile a.b (testNewFinLog a.b) s t ∧ t.mem = s.mem ∧
      CreditAt a t q (if f = true then 1068 else 1064) n ∧ reg t 1 = (finWord f) := by
  have h := credit.active
  have check : reg s 1 ≠ 0 ↔ f = true := by rw [flag];cases f <;> decide
  have p0 : s.pc = a.b.entry+1060 := h.pc
  have path := at_inst1060 e h.frame h.live p0
  simp only [inst1060,check,p0,BitVec.add_assoc] at path
  by_cases yes : f = true
  · rw [if_pos yes] at path ⊢
    exact ⟨_,path,rfl,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,credit.sent,credit.last,credit.bytesLeft⟩,flag⟩
  · rw [if_neg yes] at path ⊢
    exact ⟨_,path,rfl,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,credit.sent,credit.last,credit.bytesLeft⟩,flag⟩

def testNewCountLog (b : Buffers) : List Event :=
  [⟨b.entry+1064,4,[]⟩]

theorem testNewCountScope (e : Loaded l a) : Scoped os.profile a.b (testNewCountLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1064)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem testNewCount (e : Loaded l a) (credit : CreditAt a s q 1064 n)
    (flag : reg s 1 = (finWord f)) :
    ∃ t, Path engine os.profile a.b (testNewCountLog a.b) s t ∧ t.mem = s.mem ∧
      CreditAt a t q (if n = 0 then 1216 else 1068) n ∧ reg t 1 = (finWord f) := by
  have h := credit.active
  have check : reg s 2 = 0 ↔ n = 0 := by
    rw [← BitVec.toNat_inj,credit.bytesLeft];rfl
  have p0 : s.pc = a.b.entry+1064 := h.pc
  have path := at_inst1064 e h.frame h.live p0
  simp only [inst1064,check,p0,BitVec.add_assoc] at path
  by_cases yes : n = 0
  · rw [if_pos yes] at path ⊢
    exact ⟨_,path,rfl,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,credit.sent,credit.last,credit.bytesLeft⟩,flag⟩
  · rw [if_neg yes] at path ⊢
    exact ⟨_,path,rfl,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,credit.sent,credit.last,credit.bytesLeft⟩,flag⟩

end Quic.StreamOut.ARM64
