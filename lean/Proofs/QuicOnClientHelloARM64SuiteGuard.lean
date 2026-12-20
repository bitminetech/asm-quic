import Proofs.QuicOnClientHelloARM64SessionReject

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

def suiteGuardLog (b : Buffers) : List Event :=
  [⟨b.entry+216,4,[]⟩,
   ⟨b.entry+220,4,[]⟩,
   ⟨b.entry+224,4,[]⟩,
   ⟨b.entry+228,4,[]⟩,
   ⟨b.entry+232,4,[]⟩]

theorem suiteGuardScope (e : Loaded l a) : Scoped os.profile a.b (suiteGuardLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 216)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 220)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 224)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 228)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 232)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

open Quic.TPRead (Wire)

theorem suiteGuard (e : Loaded l a) (c : Children Arm64.State) {xs : Wire}
    (h : SessionLengthAt a s xs 216) :
    ∃ t, Route engine os.profile a.b c ((suiteGuardLog a.b).map Observation.step) s t ∧
      SessionLengthAt a t xs (if xs.length < 2 then 1972 else 236) := by
  have len := h.tail.remaining
  have ordered : (a.b.start+2+32+1).toNat ≤ a.b.stop.toNat := by
    have := h.tail.last
    omega
  have live := h.exit.live
  have f := h.exit.frame
  have ip := h.exit.pc
  have mv := at_inst216 (s := s) e f live ip
  let i := inst216 s
  have p0 : i.pc = a.b.entry + 220 := by
    change s.pc + 4 = _
    rw [ip,BitVec.add_assoc];rfl
  have start : reg i 0 = a.b.start+2+32+1 := h.next
  have stop : reg i 1 = a.b.stop := h.limit
  let u := inst220 i
  have r0 := at_inst220 (s := i) e f live p0
  have p1 : u.pc = a.b.entry + 224 := by
    change i.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst224 (s := u) e f live p1
  have forward : ConditionHolds .CC u.pstate = false := by
    change ConditionHolds .CC (AddWithCarry64 (reg i 1) (~~~reg i 0) true).2 = _
    rw [unsignedBelow,stop,start,decide_eq_false (Nat.not_lt.mpr ordered)]
  let v := {u with pc := u.pc+4}
  rw [inst224,forward,if_neg (by decide)] at r1
  have p2 : v.pc = a.b.entry + 228 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst228 (s := v) e f live p2
  let w := inst228 v
  have p3 : w.pc = a.b.entry + 232 := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst232 (s := w) e f live p3
  have path : Path engine os.profile a.b (suiteGuardLog a.b) s (inst232 w) :=
    mv.append (r0.append (r1.append (r2.append r3)))
  have flag : ConditionHolds .CC w.pstate = decide (xs.length < 2) := by
    change ConditionHolds .CC (AddWithCarry64 (reg i 1-reg i 0) (~~~2#64) true).2 = _
    rw [unsignedBelow,stop,start,len];rfl
  have run := Route.block (c := c) path (suiteGuardScope e)
  rw [inst232,flag] at run
  by_cases short : xs.length < 2
  · simp only [decide_eq_true_eq,if_pos short] at run ⊢
    have target : w.pc + 1740 = a.b.entry + 1972 := by
      rw [p3,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨f,live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.next⟩⟩
  · simp only [decide_eq_true_eq,if_neg short] at run ⊢
    have target : w.pc + 4 = a.b.entry + 236 := by
      rw [p3,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨f,live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.next⟩⟩

end Quic.OnClientHello.ARM64
