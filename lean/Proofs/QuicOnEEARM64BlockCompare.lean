import Proofs.QuicOnEEARM64BlockHeader

namespace Quic.OnEE.ARM64
open Quic.Baseline Quic.OnEE.Registered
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

theorem cmpNE (x y : Address) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := by
  have h : ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
    apply Bool.eq_iff_iff.mpr
    simp [ConditionHolds, AddWithCarry64, ← BitVec.toNat_inj]
    have := x.isLt
    have := y.isLt
    omega
  change (!ConditionHolds .EQ _) = _
  rw [h]
  by_cases eq : x = y <;> simp [eq]

def compareLog (b : Buffers) : List Event :=
  [⟨b.entry+116,4,[]⟩,
   ⟨b.entry+120,4,[]⟩,
   ⟨b.entry+124,4,[]⟩]

theorem compareScope (e : Loaded l a) : Scoped os.profile a.b (compareLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 116)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 120)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 124)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

open Quic.TPRead (Wire)

theorem compareLength (e : Loaded l a) (c : Children Arm64.State) {n : Nat} {xs : Wire}
    (h : BlockAt a s xs 116) (value : reg s 1 = BitVec.ofNat 64 n)
    (bound : n < 65536) :
    ∃ t, Route engine os.profile a.b c ((compareLog a.b).map Observation.step) s t ∧
      BlockAt a t xs (if n = xs.length then 128 else 484) := by
  have eq := h.tail.matches bound
  have p0 := h.exit.pc
  have r0 := at_inst116 (s := s) e h.exit.frame h.exit.live p0
  let u1 := inst116 s
  have p1 : u1.pc = a.b.entry + 120 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst120 (s := u1) e h.exit.frame h.exit.live p1
  let u2 := inst120 u1
  have p2 : u2.pc = a.b.entry + 124 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst124 (s := u2) e h.exit.frame h.exit.live p2
  have path : Path engine os.profile a.b (compareLog a.b) s (inst124 u2) := by
    exact r0.append (r1.append (r2))
  have flag : ConditionHolds .NE u2.pstate = decide (n ≠ xs.length) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 22-reg s 0) (~~~reg s 1) true).2 = _
    rw [cmpNE,h.limit,h.next,value]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (compareScope e)
  rw [inst124,flag] at run
  by_cases same : n = xs.length
  · simp only [decide_eq_true_eq,if_pos same,if_neg (show ¬ n ≠ xs.length from fun bad => bad same)] at run ⊢
    have target : u2.pc + 4 = a.b.entry + 128 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.flags,h.next⟩
  · simp only [decide_eq_true_eq,if_neg same,if_pos same] at run ⊢
    have target : u2.pc + 360 = a.b.entry + 484 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.flags,h.next⟩

end Quic.OnEE.ARM64
