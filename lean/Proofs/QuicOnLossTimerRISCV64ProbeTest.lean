import Proofs.QuicOnLossTimerRISCV64ProbeInit
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {f : Space → Address} {pc : Nat} {i : Address} {best : Option Space} {q : Space}

def probeTestLog (p : Buffers) : List Event :=
  [⟨p.entry + 210, 4, []⟩]

theorem probeTestScope (e : Loaded load a) :
    Scoped .linuxRV a.b (probeTestLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 210) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem probeTest (e : Loaded load a)
    (c : Ready a s 210) (h : ProbeLeader f s q.id best)
    (val : HasWord s 5 (f q)) :
    ∃ z, Runs a (probeTestLog a.b) s z ∧
      ProbeScan a f z (if (low f best).toNat ≤ (f q).toNat then 218 else 214) q.id best ∧
      HasWord z 5 (f q) := by
  have p81 := c.here
  rw [e.caller] at p81
  have br := one_branch e p81 (by decide) (target := 218) (lhs := 5) (rhs := 19)
    .ge (8) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (val) (h.minimum) rfl (pc_relative _ _ rfl) rfl
  dsimp only at br
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  have path := br.1
  simp only [observe,e.width] at path
  refine ⟨if (low f best).toNat ≤ (f q).toNat then jumpStep load.actualEntry 210 s (address load.actualEntry 218)
    else skipStep load.actualEntry 210 s,?_,⟨⟨⟨(by rw [e.caller];exact br.2),(by split;exact (c.sp).jump;exact (c.sp).skip),
      (by split <;> exact c.bank),c.framed.mem br.2.frame (by split <;> rfl)⟩,
    (by split <;> exact c.view),(by split;exact (c.state).jump;exact (c.state).skip),(by split;exact (c.conn).jump;exact (c.conn).skip)⟩,⟨(by split;exact (h.index).jump;exact (h.index).skip),
    (by split;exact (h.minimum).jump;exact (h.minimum).skip),(by split;exact (h.chosen).jump;exact (h.chosen).skip)⟩⟩,
    (by split;exact (val).jump;exact (val).skip)⟩
  unfold probeTestLog
  rw [e.entry];exact path

end Quic.OnLossTimer.RISCV64
