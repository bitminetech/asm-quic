import Proofs.QuicOnClientHelloRandomSpan
import Proofs.QuicOnClientHelloX86Random

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.TPRead (Wire)

structure SessionAt (a : Invocation os) (s : Cpu) (xs : Wire) (off : Nat) : Prop where
  exit : ExitAt a s off
  outside : ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
    bytes s.mem v.toNat = bytes a.initial.mem v.toNat
  tail : Span a.b (bytes s.mem) (a.b.start+2+32) xs
  conn : s.regs.rbx = a.b.connection
  limit : s.regs.r13 = a.b.stop
  work : s.regs.r14 = a.b.work
  tls : s.regs.rbp = a.b.tls
  base : s.regs.r15 = a.b.stateBase
  key : wordAt (bytes s.mem) (cell os.profile a.b 8) = 0
  group : wordAt (bytes s.mem) (cell os.profile a.b 24) = 0
  flags : wordAt (bytes s.mem) (cell os.profile a.b 0) = 0
  direction : s.flags.df = false
  cursor : s.regs.rdi = a.b.start+2+32
  stop : s.regs.rsi = a.b.stop

def sessionLog (b : Buffers) : List Event :=
  [⟨b.entry+164,4,[]⟩,
   ⟨b.entry+168,3,[]⟩,
   ⟨b.entry+171,3,[]⟩,
   ⟨b.entry+174,6,[]⟩]

theorem sessionScope (e : Loaded l a) : Scoped os.profile a.b (sessionLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 164)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 168)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 171)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 174)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkSession (e : Loaded l a) (c : Children Cpu) {xs : Wire}
    (h : LegacyAt a s xs 164) (full : 32 ≤ xs.length) :
    ∃ t, Route engine os.profile a.b c ((sessionLog a.b).map Observation.step) s t ∧
      SessionAt a t (xs.drop 32) (if xs.drop 32 = [] then 2464 else 180) := by
  have tail := h.tail.dropRandom full
  have p0 := h.exit.pc
  have r0 := at_inst164 (s := s) e h.exit.frame h.exit.live p0
  let u1 := inst164 s
  have p1 : u1.rip = a.b.entry + 168 := by
    change s.rip + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst168 (s := u1) e h.exit.frame h.exit.live p1
  let u2 := inst168 u1
  have p2 : u2.rip = a.b.entry + 171 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst171 (s := u2) e h.exit.frame h.exit.live p2
  let u3 := inst171 u2
  have p3 : u3.rip = a.b.entry + 174 := by
    change u2.rip + 3 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst174 (s := u3) e h.exit.frame h.exit.live p3
  have path : Path engine os.profile a.b (sessionLog a.b) s (inst174 u3) := by
    simpa [observe,sessionLog,p0,p1,p2,p3] using r0.append (r1.append (r2.append r3))
  have flag : Cc.ae.eval u3.flags = decide (xs.drop 32 = []) := by
    change Cc.ae.eval (Flags.sub .q (s.regs.rax+32) s.regs.r13 u2.flags) = _
    rw [unsignedCarry,h.limit,h.next]
    simp only [tail.atEnd]
  have cursor := congrArg (· + (32 : Address)) h.next
  have run := Route.block (c := c) path (sessionScope e)
  rw [inst174,flag] at run
  by_cases done : xs.drop 32 = []
  · simp only [decide_eq_true_eq,if_pos done] at run ⊢
    have target : u3.rip + 6 + 2284 = a.b.entry + 2464 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2464) = true :=
      (e.executable _ (e.geometry.site (d := 2464) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,cursor,h.limit⟩
  · simp only [decide_eq_true_eq,if_neg done] at run ⊢
    have target : u3.rip + 6 = a.b.entry + 180 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,cursor,h.limit⟩

end Quic.OnClientHello.X86_64
