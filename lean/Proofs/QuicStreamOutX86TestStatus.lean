import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86DispatchSites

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

def testStatusLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1263,3,[]⟩,
   ⟨b.entry+1266,2,[]⟩]

theorem testStatusScope (e : Loaded l a) : Scoped os.profile a.b (testStatusLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1263)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1266)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem testStatus (e : Loaded l a) (src : Dispatched a q job sel tag ans s) :
    ∃ t, Path engine os.profile a.b (testStatusLog os.profile a.b) s t ∧
      Active a t (if reply ans = .failed then 1339 else 1268) q.wire.length ∧
      bytes t.mem = bytes s.mem ∧ tag.setWidth 32 = sel.word.setWidth 32 := by
  have h := src.active
  have take : BitVec.ofNat 64 ans.status ≠ 0 ↔ reply ans = .failed := by
    cases ans <;> simp [reply,StreamFrame.Result.status]
  have p0 : s.rip = a.b.entry + 1263 := h.pc
  let u := inst1263 s
  have r0 := at_inst1263 e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u at r0
  rw [p0] at r0
  have p1 : u.rip = a.b.entry + 1266 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1266 (s := u) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u.rip,2,[]⟩] u (inst1266 u) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (testStatusLog os.profile a.b) s (inst1266 u) :=
    r0.append r1
  have branch : Cc.ne.eval u.flags = decide (reply ans = .failed) := by
    change Cc.ne.eval (Flags.logic .q s.regs.rax s.undefBit.1 s.flags) = _
    rw [logicNonzero,src.status];exact decide_eq_decide.mpr take
  rw [inst1266,branch] at path
  by_cases no : reply ans = .failed
  · have target : u.rip+2+71 = a.b.entry+1339 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1339) = true :=
      (e.executable _ (e.geometry.site (d := 1339) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos no,no,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,rfl,src.selector⟩
  · have target : u.rip+2 = a.b.entry+1268 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg no,no,if_false,target] at path ⊢
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,rfl,src.selector⟩

end Quic.StreamOut.X86_64
