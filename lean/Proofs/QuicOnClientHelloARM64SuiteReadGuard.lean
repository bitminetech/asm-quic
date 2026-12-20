import Proofs.QuicOnClientHelloARM64SuiteTest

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

def suiteReadGuardLog (b : Buffers) : List Event :=
  [⟨b.entry+320,4,[]⟩,
   ⟨b.entry+324,4,[]⟩,
   ⟨b.entry+328,4,[]⟩,
   ⟨b.entry+332,4,[]⟩,
   ⟨b.entry+336,4,[]⟩]

theorem suiteReadGuardScope (e : Loaded l a) : Scoped os.profile a.b (suiteReadGuardLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 320)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 324)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 328)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 332)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 336)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

open Quic.TPRead (Wire)

theorem suiteReadGuard (e : Loaded l a) (c : Children Arm64.State) {cur last mask : Address} {xs ys : Wire}
    (h : SuiteAt a s cur last xs ys mask 320) :
    ∃ t, Route engine os.profile a.b c ((suiteReadGuardLog a.b).map Observation.step) s t ∧
      SuiteAt a t cur last xs ys mask (if xs.length < 2 then 1972 else 340) := by
  have len := h.window.remaining
  have ordered : cur.toNat ≤ last.toNat := by
    have := h.window.extent
    omega
  have live := h.exit.live
  have f := h.exit.frame
  have ip := h.exit.pc
  have mv := at_inst320 (s := s) e f live ip
  let i := inst320 s
  have p0 : i.pc = a.b.entry + 324 := by
    change s.pc + 4 = _
    rw [ip,BitVec.add_assoc];rfl
  have start : reg i 0 = cur := h.cursor
  have stop : reg i 1 = last := h.savedEnd
  let u := inst324 i
  have r0 := at_inst324 (s := i) e f live p0
  have p1 : u.pc = a.b.entry + 328 := by
    change i.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst328 (s := u) e f live p1
  have forward : ConditionHolds .CC u.pstate = false := by
    change ConditionHolds .CC (AddWithCarry64 (reg i 1) (~~~reg i 0) true).2 = _
    rw [unsignedBelow,stop,start,decide_eq_false (Nat.not_lt.mpr ordered)]
  let v := {u with pc := u.pc+4}
  rw [inst328,forward,if_neg (by decide)] at r1
  have p2 : v.pc = a.b.entry + 332 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst332 (s := v) e f live p2
  let w := inst332 v
  have p3 : w.pc = a.b.entry + 336 := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst336 (s := w) e f live p3
  have path : Path engine os.profile a.b (suiteReadGuardLog a.b) s (inst336 w) :=
    mv.append (r0.append (r1.append (r2.append r3)))
  have flag : ConditionHolds .CC w.pstate = decide (xs.length < 2) := by
    change ConditionHolds .CC (AddWithCarry64 (reg i 1-reg i 0) (~~~2#64) true).2 = _
    rw [unsignedBelow,stop,start,len];rfl
  have run := Route.block (c := c) path (suiteReadGuardScope e)
  rw [inst336,flag] at run
  by_cases short : xs.length < 2
  · simp only [decide_eq_true_eq,if_pos short] at run ⊢
    have target : w.pc + 1636 = a.b.entry + 1972 := by
      rw [p3,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨f,live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.window,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.cursor,h.bound,h.savedEnd⟩⟩
  · simp only [decide_eq_true_eq,if_neg short] at run ⊢
    have target : w.pc + 4 = a.b.entry + 340 := by
      rw [p3,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨f,live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.window,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.cursor,h.bound,h.savedEnd⟩⟩

end Quic.OnClientHello.ARM64
