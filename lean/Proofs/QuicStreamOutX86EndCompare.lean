import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86NewFlags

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

theorem cmpEq (a b : Address) (f : Flags) :
    Cc.e.eval (Flags.sub .q a b f) = decide (a = b) := by
  have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask]
  bv_omega


def compareEndLog (b : Buffers) : List Event :=
  [⟨b.entry+1130,4,[]⟩,
   ⟨b.entry+1134,3,[]⟩,
   ⟨b.entry+1137,4,[]⟩]

theorem compareEndScope (e : Loaded l a) : Scoped os.profile a.b (compareEndLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1130)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1134)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1137)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem compareEnd (e : Loaded l a) (src : CreditAt a s q 1130 (allowance a.b.q q))
    (prior : Prior a.b.q q) (zero : s.regs.rsi = 0) :
    ∃ t, Path engine os.profile a.b (compareEndLog a.b) s t ∧ t.mem = s.mem ∧
      CreditAt a t q 1141 (allowance a.b.q q) ∧
      t.regs.rsi = (finWord (decide (q.sent + allowance a.b.q q = a.b.q.queue.written))) := by
  have h := src.active
  have p0 : s.rip = a.b.entry+1130 := h.pc
  let u := inst1130 s
  have r0 := at_inst1130 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,4,[]⟩] s u at r0
  rw [p0] at r0
  have p1 : u.rip = a.b.entry+1134 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let v := inst1134 u
  have r1 := at_inst1134 (s := u) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u.rip,3,[]⟩] u v at r1
  rw [p1] at r1
  have p2 : v.rip = a.b.entry+1137 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  let t := inst1137 v
  have r2 := at_inst1137 (s := v) e h.frame h.live p2
  change Path engine os.profile a.b [⟨v.rip,4,[]⟩] v t at r2
  rw [p2] at r2
  have p3 : t.rip = a.b.entry+1141 := by
    change v.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  refine ⟨t,(r0.append r1).append r2,rfl,⟨⟨h.frame,p3,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,src.sent,src.last,src.bytesLeft⟩,?_⟩
  have sum := creditEnd e.geometry prior src.sent src.bytesLeft
  change Value.writeView .b s.regs.rsi (if Cc.e.eval (Flags.sub .q (s.regs.r8+s.regs.rdx) s.regs.r9 s.flags)
      then 1 else 0) = _
  simp only [cmpEq,zero,← BitVec.toNat_inj,sum,src.last]
  unfold finWord
  split <;> rfl

end Quic.StreamOut.X86_64
