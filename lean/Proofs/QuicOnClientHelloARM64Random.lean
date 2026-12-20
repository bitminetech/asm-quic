import Proofs.QuicOnClientHelloARM64Mismatch

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Arm64

def randomLog (b : Buffers) : List Event :=
  [⟨b.entry+132,4,[]⟩,
   ⟨b.entry+136,4,[]⟩,
   ⟨b.entry+140,4,[]⟩]

theorem randomScope (e : Loaded l a) : Scoped os.profile a.b (randomLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 132)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 136)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 140)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

open Quic.TPRead (Wire)

theorem checkRandom (e : Loaded l a) (c : Children Arm64.State) {xs : Wire}
    (h : LegacyAt a s xs 132) :
    ∃ t, Route engine os.profile a.b c ((randomLog a.b).map Observation.step) s t ∧
      LegacyAt a t xs (if xs.length < 32 then 1972 else 144) := by
  have p0 := h.exit.pc
  have r0 := at_inst132 (s := s) e h.exit.frame h.exit.live p0
  let u1 := inst132 s
  have p1 : u1.pc = a.b.entry + 136 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst136 (s := u1) e h.exit.frame h.exit.live p1
  let u2 := inst136 u1
  have p2 : u2.pc = a.b.entry + 140 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst140 (s := u2) e h.exit.frame h.exit.live p2
  have path : Path engine os.profile a.b (randomLog a.b) s (inst140 u2) := by
    exact r0.append (r1.append r2)
  have flag : ConditionHolds .CC u2.pstate = decide (xs.length < 32) := by
    change ConditionHolds .CC (AddWithCarry64 (reg s 22-reg s 0) (~~~32#64) true).2 = _
    rw [unsignedBelow,h.limit,h.next,h.tail.remaining];rfl
  have run := Route.block (c := c) path (randomScope e)
  rw [inst140,flag] at run
  by_cases small : xs.length < 32
  · simp only [decide_eq_true_eq,if_pos small] at run ⊢
    have target : u2.pc + 1832 = a.b.entry + 1972 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.next⟩
  · simp only [decide_eq_true_eq,if_neg small] at run ⊢
    have target : u2.pc + 4 = a.b.entry + 144 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.next⟩

end Quic.OnClientHello.ARM64
