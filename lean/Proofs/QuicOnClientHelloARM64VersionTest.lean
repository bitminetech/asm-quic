import Proofs.QuicOnClientHelloARM64VersionSites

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
  [⟨b.entry+124,4,[]⟩,
   ⟨b.entry+128,4,[]⟩]

theorem compareScope (e : Loaded l a) : Scoped os.profile a.b (compareLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 124)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 128)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

open Quic.TPRead (Wire)

theorem compareVersion (e : Loaded l a) (c : Children Arm64.State) {n : Nat} {xs : Wire}
    (h : LegacyAt a s xs 124) (value : reg s 1 = BitVec.ofNat 64 n)
    (bound : n < 65536) :
    ∃ t, Route engine os.profile a.b c ((compareLog a.b).map Observation.step) s t ∧
      LegacyAt a t xs (if n = 771 then 132 else 1980) := by
  have eq : BitVec.ofNat 64 n = 771#64 ↔ n = 771 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have p0 := h.exit.pc
  have r0 := at_inst124 (s := s) e h.exit.frame h.exit.live p0
  let u := inst124 s
  have p1 : u.pc = a.b.entry + 128 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst128 (s := u) e h.exit.frame h.exit.live p1
  have path : Path engine os.profile a.b (compareLog a.b) s (inst128 u) := by
    exact r0.append r1
  have flag : ConditionHolds .NE u.pstate = decide (n ≠ 771) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 1) (~~~771#64) true).2 = _
    rw [cmpNE,value]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (compareScope e)
  rw [inst128,flag] at run
  by_cases same : n = 771
  · simp only [decide_eq_true_eq,if_pos same,if_neg (show ¬ n ≠ 771 from fun bad => bad same)] at run ⊢
    have target : u.pc + 4 = a.b.entry + 132 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.next⟩
  · simp only [decide_eq_true_eq,if_neg same,if_pos same] at run ⊢
    have target : u.pc + 1852 = a.b.entry + 1980 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.next⟩

end Quic.OnClientHello.ARM64
