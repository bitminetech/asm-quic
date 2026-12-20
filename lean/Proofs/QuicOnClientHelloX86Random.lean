import Proofs.QuicOnClientHelloX86Mismatch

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

def randomLog (b : Buffers) : List Event :=
  [⟨b.entry+148,3,[]⟩,
   ⟨b.entry+151,3,[]⟩,
   ⟨b.entry+154,4,[]⟩,
   ⟨b.entry+158,6,[]⟩]

theorem randomScope (e : Loaded l a) : Scoped os.profile a.b (randomLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 148)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 151)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 154)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 158)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

open Quic.TPRead (Wire)

theorem checkRandom (e : Loaded l a) (c : Children Cpu) {xs : Wire}
    (h : LegacyAt a s xs 148) :
    ∃ t, Route engine os.profile a.b c ((randomLog a.b).map Observation.step) s t ∧
      LegacyAt a t xs (if xs.length < 32 then 2464 else 164) := by
  have p0 := h.exit.pc
  have r0 := at_inst148 (s := s) e h.exit.frame h.exit.live p0
  let u1 := inst148 s
  have p1 : u1.rip = a.b.entry + 151 := by
    change s.rip + 3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst151 (s := u1) e h.exit.frame h.exit.live p1
  let u2 := inst151 u1
  have p2 : u2.rip = a.b.entry + 154 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst154 (s := u2) e h.exit.frame h.exit.live p2
  let u3 := inst154 u2
  have p3 : u3.rip = a.b.entry + 158 := by
    change u2.rip + 4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst158 (s := u3) e h.exit.frame h.exit.live p3
  have path : Path engine os.profile a.b (randomLog a.b) s (inst158 u3) := by
    simpa [observe,randomLog,p0,p1,p2,p3] using r0.append (r1.append (r2.append r3))
  have flag : Cc.b.eval u3.flags = decide (xs.length < 32) := by
    change Cc.b.eval (Flags.sub .q (s.regs.r13-s.regs.rax) 32 u2.flags) = _
    rw [below,h.limit,h.next,h.tail.remaining];rfl
  have run := Route.block (c := c) path (randomScope e)
  rw [inst158,flag] at run
  by_cases small : xs.length < 32
  · simp only [decide_eq_true_eq,if_pos small] at run ⊢
    have target : u3.rip + 6 + 2300 = a.b.entry + 2464 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2464) = true :=
      (e.executable _ (e.geometry.site (d := 2464) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,h.next⟩
  · simp only [decide_eq_true_eq,if_neg small] at run ⊢
    have target : u3.rip + 6 = a.b.entry + 164 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,h.next⟩

end Quic.OnClientHello.X86_64
