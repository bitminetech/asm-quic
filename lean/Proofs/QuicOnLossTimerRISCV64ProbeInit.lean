import Proofs.QuicOnLossTimerRISCV64Deadline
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


def schedule (a : Invocation) :=
  SetLossTimer.RFC9002.flightDeadline (timers a.b (original a)).recovery

def spaceOrNone (best : Option Space) := (best.map Space.id).getD unset

structure ProbeLeader (f : Space → Address) (s : RAMMachine) (i : Address) (best : Option Space) : Prop where
  index : HasWord s 18 (i)
  minimum : HasWord s 19 (low f best)
  chosen : HasWord s 20 (spaceOrNone best)

structure ProbeScan (a : Invocation) (f : Space → Address) (s : RAMMachine) (pc : Nat) (i : Address) (best : Option Space) : Prop where
  ready : Ready a s pc
  lead : ProbeLeader f s i best

theorem ProbeLeader.cross (h : ProbeLeader f s i best) (same : Across s t) :
    ProbeLeader f t i best :=
  ⟨same.1.trans h.index,same.2.1.trans h.minimum,same.2.2.1.trans h.chosen⟩

def probeInitLog (p : Buffers) : List Event :=
  [⟨p.entry + 122, 2, []⟩,
   ⟨p.entry + 124, 4, []⟩]

theorem probeInitScope (e : Loaded load a) :
    Scoped .linuxRV a.b (probeInitLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 122) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 124) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem probeInit (e : Loaded load a) (scan : Scan a s 122 3 none) :
    ∃ t, Runs a (probeInitLog a.b) s t ∧ ProbeScan a f t 126 0 none := by
  have c := scan.ready
  have p48 := c.here
  rw [e.caller] at p48
  obtain ⟨r48,p49⟩ := one_addi e p48 (by decide) (src := 0) (dst := 20)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (-1) rfl
  let u49 := regStep load.actualEntry 122 s 20 (-1)
  change At (a := a) load u49 124 at p49
  obtain ⟨r49,p50⟩ := one_addi e p49 (by decide) (src := 0) (dst := 18)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (0) rfl
  let u50 := regStep load.actualEntry 124 u49 18 (0)
  change At (a := a) load u50 126 at p50
  have path := r48.append r49
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have min : HasWord s 19 unset := scan.lead.minimum
  refine ⟨u50,?_,⟨⟨⟨(by rw [e.caller];exact p50),((c.sp).regKeep (by decide)).regKeep (by decide),
      c.bank,c.framed.mem p50.frame rfl⟩,
    c.view,((c.state).regKeep (by decide)).regKeep (by decide),((c.conn).regKeep (by decide)).regKeep (by decide)⟩,
    word_set (n := 18) (validReg _ (by decide)) _,((min).regKeep (by decide)).regKeep (by decide),(word_set (n := 20) (validReg _ (by decide)) _).regKeep (by decide)⟩⟩
  unfold probeInitLog
  rw [e.entry];exact path

end Quic.OnLossTimer.RISCV64
