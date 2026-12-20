import Proofs.QuicOnClientHelloX86SuiteTest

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

def suiteReadGuardLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+389,3,[]⟩,
   ⟨b.entry+392,5,[(.read,cell p b 16,8)]⟩,
   ⟨b.entry+397,3,[]⟩,
   ⟨b.entry+400,3,[]⟩,
   ⟨b.entry+403,6,[]⟩,
   ⟨b.entry+409,4,[]⟩,
   ⟨b.entry+413,6,[]⟩]

theorem suiteReadGuardScope (e : Loaded l a) : Scoped os.profile a.b (suiteReadGuardLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 389)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.restoreRead (off := 392) (d := 16) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 397)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 400)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 403)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 409)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 413)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

open Quic.TPRead (Wire)

theorem suiteReadGuard (e : Loaded l a) (c : Children Cpu) {cur last mask : Address} {xs ys : Wire}
    (h : SuiteAt a s cur last xs ys mask 389) :
    ∃ t, Route engine os.profile a.b c ((suiteReadGuardLog os.profile a.b).map Observation.step) s t ∧
      SuiteAt a t cur last xs ys mask (if xs.length < 2 then 2464 else 419) ∧
      t.regs.rdi = cur ∧ t.regs.rsi = last := by
  have len := h.window.remaining
  have ordered : cur.toNat ≤ last.toNat := by
    have := h.window.extent
    omega
  have live := h.exit.live
  have f := h.exit.frame
  have ip := h.exit.pc
  have mv := at_inst389 (s := s) e f live ip
  let j := inst389 s
  have jp : j.rip = a.b.entry + 392 := by
    change s.rip + 3 = _
    rw [ip,BitVec.add_assoc];rfl
  have mv2 := at_inst392 (s := j) e f live jp
  let i := inst392 j
  have p0 : i.rip = a.b.entry + 397 := by
    change j.rip + 5 = _
    rw [jp,BitVec.add_assoc];rfl
  have start : i.regs.rdi = cur := h.cursor
  have addr : j.regs.rsp+16 = cell os.profile a.b 16 := by
    change s.regs.rsp+16 = _
    rw [h.exit.sp];rfl
  have stop : i.regs.rsi = last := by
    change j.mem.readSize .q (j.regs.rsp+16) = last
    rw [addr,read_word _ _ (e.geometry.frameFit (d := 16) (by cases os <;> decide))]
    exact h.savedEnd
  let u := inst397 i
  let v := inst400 u
  have r0 := at_inst397 (s := i) e f live p0
  have p1 : u.rip = a.b.entry + 400 := by
    change i.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst400 (s := u) e f live p1
  have p2 : v.rip = a.b.entry + 403 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst403 (s := v) e f live p2
  have forward : Cc.b.eval v.flags = false := by
    change Cc.b.eval (Flags.sub .q i.regs.rsi i.regs.rdi i.flags) = _
    rw [below,stop,start,decide_eq_false (Nat.not_lt.mpr ordered)]
  let w := {v with rip := v.rip+6}
  rw [inst403,forward,if_neg (by decide)] at r2
  have p3 : w.rip = a.b.entry + 409 := by
    change v.rip+6 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst409 (s := w) e f live p3
  let z := inst409 w
  have p4 : z.rip = a.b.entry + 413 := by
    change w.rip+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst413 (s := z) e f live p4
  have path : Path engine os.profile a.b (suiteReadGuardLog os.profile a.b) s (inst413 z) := by
    change Path engine os.profile a.b [_] v w at r2
    simpa [observe,suiteReadGuardLog,Ea.addr,Ea.offset,Regs.get,← addr,ip,jp,p0,p1,p2,p3,p4] using mv.append (mv2.append (r0.append (r1.append (r2.append (r3.append r4)))))
  have flag : Cc.b.eval z.flags = decide (xs.length < 2) := by
    change Cc.b.eval (Flags.sub .q (i.regs.rsi-i.regs.rdi) 2 w.flags) = _
    rw [below,stop,start,len];rfl
  have run := Route.block (c := c) path (suiteReadGuardScope e)
  rw [inst413,flag] at run
  by_cases short : xs.length < 2
  · simp only [decide_eq_true_eq,if_pos short] at run ⊢
    have target : z.rip + 6 + 2045 = a.b.entry + 2464 := by
      rw [p4];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2464) = true :=
      (e.executable _ (e.geometry.site (d := 2464) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨f,live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.window,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,h.cursor,h.bound,h.savedEnd⟩,start,stop⟩
  · simp only [decide_eq_true_eq,if_neg short] at run ⊢
    have target : z.rip + 6 = a.b.entry + 419 := by
      rw [p4,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨f,live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.window,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,h.cursor,h.bound,h.savedEnd⟩,start,stop⟩

end Quic.OnClientHello.X86_64
