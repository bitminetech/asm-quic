import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64NewFlags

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

def compareEndLog (b : Buffers) : List Event :=
  [⟨b.entry+1048,4,[]⟩,
   ⟨b.entry+1052,4,[]⟩,
   ⟨b.entry+1056,4,[]⟩]

theorem compareEndScope (e : Loaded l a) : Scoped os.profile a.b (compareEndLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1048)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1052)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1056)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem compareEnd (e : Loaded l a) (src : CreditAt a s q 1048 (allowance a.b.q q))
    (prior : Prior a.b.q q) (zero : reg s 1 = 0) :
    ∃ t, Path engine os.profile a.b (compareEndLog a.b) s t ∧ t.mem = s.mem ∧
      CreditAt a t q 1060 (allowance a.b.q q) ∧
      reg t 1 = (finWord (decide (q.sent + allowance a.b.q q = a.b.q.queue.written))) := by
  have h := src.active
  have p0 : s.pc = a.b.entry+1048 := h.pc
  let u := inst1048 s
  have r0 := at_inst1048 (s := s) e h.frame h.live p0
  have p1 : u.pc = a.b.entry+1052 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let v := inst1052 u
  have r1 := at_inst1052 (s := u) e h.frame h.live p1
  have p2 : v.pc = a.b.entry+1056 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let t := inst1056 v
  have r2 := at_inst1056 (s := v) e h.frame h.live p2
  have p3 : t.pc = a.b.entry+1060 := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  refine ⟨t,(r0.append r1).append r2,rfl,⟨⟨h.frame,p3,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,src.sent,src.last,src.bytesLeft⟩,?_⟩
  have sum := creditEnd e.geometry prior src.sent src.bytesLeft
  change (if ConditionHolds .NE (AddWithCarry64 (reg s 10+reg s 2) (~~~(reg s 11)) true).2 then 0 else 1) = _
  simp only [cmpNE,ne_eq,← BitVec.toNat_inj,sum,src.last,finWord,decide_eq_true_eq]
  by_cases eq : q.sent + allowance a.b.q q = a.b.q.queue.written <;> simp [eq]

end Quic.StreamOut.ARM64
