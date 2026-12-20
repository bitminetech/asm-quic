import Proofs.QuicOnClientHelloX86SessionReject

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

def suiteGuardLog (b : Buffers) : List Event :=
  [⟨b.entry+252,3,[]⟩,
   ⟨b.entry+255,3,[]⟩,
   ⟨b.entry+258,3,[]⟩,
   ⟨b.entry+261,3,[]⟩,
   ⟨b.entry+264,6,[]⟩,
   ⟨b.entry+270,4,[]⟩,
   ⟨b.entry+274,6,[]⟩]

theorem suiteGuardScope (e : Loaded l a) : Scoped os.profile a.b (suiteGuardLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 252)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 255)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 258)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 261)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 264)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 270)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 274)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

open Quic.TPRead (Wire)

theorem suiteGuard (e : Loaded l a) (c : Children Cpu) {xs : Wire}
    (h : SessionLengthAt a s xs 252) :
    ∃ t, Route engine os.profile a.b c ((suiteGuardLog a.b).map Observation.step) s t ∧
      SessionLengthAt a t xs (if xs.length < 2 then 2464 else 280) ∧
      t.regs.rdi = a.b.start+2+32+1 ∧ t.regs.rsi = a.b.stop := by
  have len := h.tail.remaining
  have ordered : (a.b.start+2+32+1).toNat ≤ a.b.stop.toNat := by
    have := h.tail.last
    omega
  have live := h.exit.live
  have f := h.exit.frame
  have ip := h.exit.pc
  have mv := at_inst252 (s := s) e f live ip
  let j := inst252 s
  have jp : j.rip = a.b.entry + 255 := by
    change s.rip + 3 = _
    rw [ip,BitVec.add_assoc];rfl
  have mv2 := at_inst255 (s := j) e f live jp
  let i := inst255 j
  have p0 : i.rip = a.b.entry + 258 := by
    change j.rip + 3 = _
    rw [jp,BitVec.add_assoc];rfl
  have start : i.regs.rdi = a.b.start+2+32+1 := h.next
  have stop : i.regs.rsi = a.b.stop := h.limit
  let u := inst258 i
  let v := inst261 u
  have r0 := at_inst258 (s := i) e f live p0
  have p1 : u.rip = a.b.entry + 261 := by
    change i.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst261 (s := u) e f live p1
  have p2 : v.rip = a.b.entry + 264 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst264 (s := v) e f live p2
  have forward : Cc.b.eval v.flags = false := by
    change Cc.b.eval (Flags.sub .q i.regs.rsi i.regs.rdi i.flags) = _
    rw [below,stop,start,decide_eq_false (Nat.not_lt.mpr ordered)]
  let w := {v with rip := v.rip+6}
  rw [inst264,forward,if_neg (by decide)] at r2
  have p3 : w.rip = a.b.entry + 270 := by
    change v.rip+6 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst270 (s := w) e f live p3
  let z := inst270 w
  have p4 : z.rip = a.b.entry + 274 := by
    change w.rip+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst274 (s := z) e f live p4
  have path : Path engine os.profile a.b (suiteGuardLog a.b) s (inst274 z) := by
    change Path engine os.profile a.b [_] v w at r2
    simpa [observe,suiteGuardLog,ip,jp,p0,p1,p2,p3,p4] using mv.append (mv2.append (r0.append (r1.append (r2.append (r3.append r4)))))
  have flag : Cc.b.eval z.flags = decide (xs.length < 2) := by
    change Cc.b.eval (Flags.sub .q (i.regs.rsi-i.regs.rdi) 2 w.flags) = _
    rw [below,stop,start,len];rfl
  have run := Route.block (c := c) path (suiteGuardScope e)
  rw [inst274,flag] at run
  by_cases short : xs.length < 2
  · simp only [decide_eq_true_eq,if_pos short] at run ⊢
    have target : z.rip + 6 + 2184 = a.b.entry + 2464 := by
      rw [p4];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2464) = true :=
      (e.executable _ (e.geometry.site (d := 2464) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨f,live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,h.next⟩,start,stop⟩
  · simp only [decide_eq_true_eq,if_neg short] at run ⊢
    have target : z.rip + 6 = a.b.entry + 280 := by
      rw [p4,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨f,live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,h.next⟩,start,stop⟩

end Quic.OnClientHello.X86_64
