import Proofs.QuicOnAckARM64Finish

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}

def gateLog (b : Buffers) : List Event :=
  [⟨b.entry+56,4,[]⟩]

theorem gateScope (e : Loaded l a) : Scoped os.profile a.b (gateLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 56)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem gate (e : Loaded l a) {q : Request} (act : Active a q s 56)
    (bank : Installed os.profile a.b (bytes a.initial.mem) (bytes s.mem) (saved a.initial))
    (batch : reg s 25 = 0) :
    ∃ t, Path engine os.profile a.b (gateLog a.b) s t ∧
      Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem)
        (saved a.initial) ∧
      reg t 25 = 0 ∧ Active a q t (if q.count = 0 then 836 else 60) := by
  have r0 := at_inst56 e act.frame act.live act.pc
  simp only [inst56,act.count] at r0
  by_cases take : q.count = 0
  · rw [if_pos take] at r0 ⊢
    have target : s.pc + 780 = a.b.entry+836 := by
      rw [act.pc,BitVec.add_assoc];rfl
    rw [target] at r0
    exact ⟨_,r0,bank,batch,act.frame,rfl,act.sp,act.arena,act.ranges,act.space,
      act.count,act.delay,act.connection,act.live,act.vectors,act.platform⟩
  · rw [if_neg take] at r0 ⊢
    have target : s.pc + 4 = a.b.entry+60 := by
      rw [act.pc,BitVec.add_assoc];rfl
    rw [target] at r0
    exact ⟨_,r0,bank,batch,act.frame,rfl,act.sp,act.arena,act.ranges,act.space,
      act.count,act.delay,act.connection,act.live,act.vectors,act.platform⟩

end Quic.OnAck.ARM64
