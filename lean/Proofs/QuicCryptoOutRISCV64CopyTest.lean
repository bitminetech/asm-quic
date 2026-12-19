import Proofs.QuicCryptoOutRISCV64StartCopy
import Proofs.QuicCryptoOutWords

noncomputable section
namespace Quic.CryptoOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def copyTestLog (p : Buffers) : List Event :=
  [⟨p.entry + 158, 4, []⟩]

theorem copyTestScope (e : Loaded load a) :
    Scoped .linuxRV a.b (copyTestLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 222 := rfl
  refine Scoped.cons (g.observed (d := 158) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem copyTest (e : Loaded load a) {i : Nat} (c : Loop a s 158 i)
    (le : i ≤ a.x.request.count) :
    ∃ z, Runs a (copyTestLog a.b) s z ∧ Loop a z (if i = a.x.request.count then 182 else 162) i := by
  have p := c.base.here
  have limit := count_lt e
  have eq : decide (BitVec.ofNat 64 i = BitVec.ofNat 64 a.x.request.count) = decide (i = a.x.request.count) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le limit),Nat.mod_eq_of_lt limit]
  rw [e.caller] at p
  have br := one_branch e p (by decide) (lhs := 7) (rhs := 21) (target := 182)
    .eq 24 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) c.index c.count rfl (pc_relative _ _ rfl) rfl
  simp only [Quic.HeapFree.RISCV64.Condition.holds,eq,decide_eq_true_eq] at br
  have path := br.1
  simp only [observe,e.width] at path
  refine ⟨if i = a.x.request.count then jumpStep load.actualEntry 158 s (address load.actualEntry 182)
    else skipStep load.actualEntry 158 s,?_,⟨?_,?_,?_,?_⟩,c.good,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold copyTestLog;rw [e.entry];exact path
  · rw [e.caller];exact br.2
  · split
    · exact c.base.sp.jump
    · exact c.base.sp.skip
  · split <;> exact c.base.bank
  · apply c.base.framed.mem br.2.frame
    split <;> rfl
  · split <;> exact c.data
  · split
    · exact c.slot.jump
    · exact c.slot.skip
  · split
    · exact c.msg.jump
    · exact c.msg.skip
  · split
    · exact c.count.jump
    · exact c.count.skip
  · split
    · exact c.dest.jump
    · exact c.dest.skip
  · split
    · exact c.total.jump
    · exact c.total.skip
  · split
    · exact c.index.jump
    · exact c.index.skip

end Quic.CryptoOut.RISCV64
