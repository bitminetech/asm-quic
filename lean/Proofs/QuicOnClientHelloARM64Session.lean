import Proofs.QuicOnClientHelloRandomSpan
import Proofs.QuicOnClientHelloARM64Random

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

open Quic.TPRead (Wire)

structure SessionAt (a : Invocation os) (s : Arm64.State) (xs : Wire) (off : Nat) : Prop where
  exit : ExitAt a s off
  outside : ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
    bytes s.mem v.toNat = bytes a.initial.mem v.toNat
  tail : Span a.b (bytes s.mem) (a.b.start+2+32) xs
  conn : reg s 19 = a.b.connection
  limit : reg s 22 = a.b.stop
  work : reg s 28 = a.b.work
  tls : reg s 20 = a.b.tls
  base : reg s 27 = a.b.stateBase
  key : reg s 24 = 0
  group : reg s 26 = 0
  flags : reg s 23 = 0
  cursor : reg s 0 = a.b.start+2+32
  stop : reg s 1 = a.b.stop

def sessionLog (b : Buffers) : List Event :=
  [⟨b.entry+144,4,[]⟩,
   ⟨b.entry+148,4,[]⟩,
   ⟨b.entry+152,4,[]⟩,
   ⟨b.entry+156,4,[]⟩]

theorem sessionScope (e : Loaded l a) : Scoped os.profile a.b (sessionLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 144)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 148)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 152)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 156)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkSession (e : Loaded l a) (c : Children Arm64.State) {xs : Wire}
    (h : LegacyAt a s xs 144) (full : 32 ≤ xs.length) :
    ∃ t, Route engine os.profile a.b c ((sessionLog a.b).map Observation.step) s t ∧
      SessionAt a t (xs.drop 32) (if xs.drop 32 = [] then 1972 else 160) := by
  have tail := h.tail.dropRandom full
  have p0 := h.exit.pc
  have r0 := at_inst144 (s := s) e h.exit.frame h.exit.live p0
  let u1 := inst144 s
  have p1 : u1.pc = a.b.entry + 148 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst148 (s := u1) e h.exit.frame h.exit.live p1
  let u2 := inst148 u1
  have p2 : u2.pc = a.b.entry + 152 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst152 (s := u2) e h.exit.frame h.exit.live p2
  let u3 := inst152 u2
  have p3 : u3.pc = a.b.entry + 156 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst156 (s := u3) e h.exit.frame h.exit.live p3
  have path : Path engine os.profile a.b (sessionLog a.b) s (inst156 u3) := by
    exact r0.append (r1.append (r2.append r3))
  have flag : ConditionHolds .CS u3.pstate = decide (xs.drop 32 = []) := by
    change ConditionHolds .CS (AddWithCarry64 (reg s 0+32) (~~~reg s 22) true).2 = _
    rw [unsignedCarry,h.limit,h.next]
    simp only [tail.atEnd]
  have cursor := congrArg (· + (32 : Address)) h.next
  have run := Route.block (c := c) path (sessionScope e)
  rw [inst156,flag] at run
  by_cases done : xs.drop 32 = []
  · simp only [decide_eq_true_eq,if_pos done] at run ⊢
    have target : u3.pc + 1816 = a.b.entry + 1972 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,cursor,h.limit⟩
  · simp only [decide_eq_true_eq,if_neg done] at run ⊢
    have target : u3.pc + 4 = a.b.entry + 160 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,cursor,h.limit⟩

end Quic.OnClientHello.ARM64
