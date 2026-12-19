import Proofs.QuicOnLossTimerRISCV64ProbeScan
import Proofs.QuicOnLossTimerKeyRules
import Proofs.QuicOnLossTimerRISCV64KeysLookup
import Proofs.QuicOnLossTimerRISCV64SelectedLookup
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
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

variable {v : Address}

structure Selection (a : Invocation) (pc : Nat) (v : Address) (s : RAMMachine) : Prop where
  ready : Ready a s pc
  value : HasWord s 20 (v)

def checkBestLog (p : Buffers) : List Event :=
  [⟨p.entry + 226, 2, []⟩,
   ⟨p.entry + 228, 4, []⟩]

theorem checkBestScope (e : Loaded load a) :
    Scoped .linuxRV a.b (checkBestLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 226) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 228) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem checkBest (e : Loaded load a) (c : Ready a s 226) (val : HasWord s 20 (v)) :
    ∃ z, Runs a (checkBestLog a.b) s z ∧
      Selection a (if v ≠ unset then 272 else 232) v z := by
  have p87 := c.here
  rw [e.caller] at p87
  obtain ⟨r87,p88⟩ := one_addi e p87 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (-1) rfl
  let u88 := regStep load.actualEntry 226 s 5 (-1)
  change At (a := a) load u88 228 at p88
  have rhs : HasWord u88 5 unset := word_set (validReg _ (by decide)) _
  have br := one_branch e p88 (by decide) (target := 272) (lhs := 20) (rhs := 5)
    .ne (44) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) ((val).regKeep (by decide)) (rhs) rfl (pc_relative _ _ rfl) rfl
  dsimp only at br
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  have path := r87.append br.1
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨if v ≠ unset then jumpStep load.actualEntry 228 u88 (address load.actualEntry 272)
    else skipStep load.actualEntry 228 u88,?_,⟨⟨(by rw [e.caller];exact br.2),(by split;exact ((c.sp).regKeep (by decide)).jump;exact ((c.sp).regKeep (by decide)).skip),
      (by split <;> exact c.bank),c.framed.mem br.2.frame (by split <;> rfl)⟩,
    (by split <;> exact c.view),(by split;exact ((c.state).regKeep (by decide)).jump;exact ((c.state).regKeep (by decide)).skip),(by split;exact ((c.conn).regKeep (by decide)).jump;exact ((c.conn).regKeep (by decide)).skip)⟩,(by split;exact ((val).regKeep (by decide)).jump;exact ((val).regKeep (by decide)).skip)⟩
  unfold checkBestLog
  rw [e.entry];exact path

def startKeysLog (p : Buffers) : List Event :=
  [⟨p.entry + 232, 4, []⟩]

theorem startKeysScope (e : Loaded load a) :
    Scoped .linuxRV a.b (startKeysLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 232) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem startKeys (e : Loaded load a) (c : Ready a s 232) :
    ∃ z, Runs a (startKeysLog a.b) s z ∧ Selection a 234 0 z := by
  have p89 := c.here
  rw [e.caller] at p89
  obtain ⟨r89,p90⟩ := one_addi e p89 (by decide) (src := 0) (dst := 20)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (0) rfl
  let u90 := regStep load.actualEntry 232 s 20 (0)
  change At (a := a) load u90 234 at p90
  simp only [observe,e.width] at r89
  refine ⟨u90,?_,⟨⟨(by rw [e.caller];exact p90),(c.sp).regKeep (by decide),
      c.bank,c.framed.mem p90.frame rfl⟩,
    c.view,(c.state).regKeep (by decide),(c.conn).regKeep (by decide)⟩,word_set (n := 20) (validReg _ (by decide)) _⟩
  unfold startKeysLog
  rw [e.entry];exact r89

def useHandshakeLog (p : Buffers) : List Event :=
  [⟨p.entry + 270, 2, []⟩]

theorem useHandshakeScope (e : Loaded load a) :
    Scoped .linuxRV a.b (useHandshakeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 270) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem useHandshake (e : Loaded load a) (c : Ready a s 270) :
    ∃ z, Runs a (useHandshakeLog a.b) s z ∧ Selection a 272 1 z := by
  have p102 := c.here
  rw [e.caller] at p102
  obtain ⟨r102,p103⟩ := one_addi e p102 (by decide) (src := 0) (dst := 20)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (1) rfl
  let u103 := regStep load.actualEntry 270 s 20 (1)
  change At (a := a) load u103 272 at p103
  simp only [observe,e.width] at r102
  refine ⟨u103,?_,⟨⟨(by rw [e.caller];exact p103),(c.sp).regKeep (by decide),
      c.bank,c.framed.mem p103.frame rfl⟩,
    c.view,(c.state).regKeep (by decide),(c.conn).regKeep (by decide)⟩,word_set (n := 20) (validReg _ (by decide)) _⟩
  unfold useHandshakeLog
  rw [e.entry];exact r102

end Quic.OnLossTimer.RISCV64
