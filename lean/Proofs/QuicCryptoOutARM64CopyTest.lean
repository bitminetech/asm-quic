import Proofs.QuicCryptoOutARM64StartCopy
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.ARM64

open Arm64
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 700000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def copyTestLog (p : Buffers) : List Event :=
  [⟨p.entry + 200, 4, []⟩,
   ⟨p.entry + 204, 4, []⟩]

theorem copyTestScope (e : Loaded load a) :
    Scoped os.profile a.b (copyTestLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (g.observed (d := 200) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 204) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem copyTest (e : Loaded load a) {i : Nat} (c : Loop a s 200 i)
    (le : i ≤ a.x.request.count) :
    ∃ z, Runs a (copyTestLog a.b) s z ∧ Loop a z (if i = a.x.request.count then 224 else 208) i := by
  have p := c.base.here
  have limit := count_lt e
  have eq : decide (BitVec.ofNat 64 i = BitVec.ofNat 64 a.x.request.count) = decide (i = a.x.request.count) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le limit),Nat.mod_eq_of_lt limit]
  let u51 := opeb17017f s
  have r50 := site50 e p
  have p51 : At a u51 204 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r50
  have r := site51 e p51
  have cond : ConditionHolds .EQ u51.pstate = decide (i = a.x.request.count) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 11) (~~~(reg s 23)) true).2 = _
    rw [equalWords,c.index,c.count,eq]
  let dest := a.b.entry + BitVec.ofNat 64 (if i = a.x.request.count then 224 else 208)
  let z := {u51 with pc := dest}
  have jump : op540000a0 u51 = z := by
    unfold op540000a0 z dest
    rw [cond,p51.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  exact ⟨z,run.append r,⟨⟨rfl,p51.live,p51.frame⟩,c.base.sp,c.base.bank,c.base.vector,c.base.thread,c.base.fpsr,c.base.reserved,c.base.x25,c.base.x26,c.base.x27,c.base.x28⟩,c.good,c.data,
    c.slot,c.msg,c.count,c.dest,c.total,c.index⟩

end Quic.CryptoOut.ARM64
