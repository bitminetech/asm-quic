import Proofs.QuicOnLossTimerRISCV64KeyRead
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

def hasHandshakeLog (p : Buffers) : List Event :=
  [⟨p.entry + 254, 4, []⟩,
   ⟨p.entry + 258, 4, []⟩]

theorem hasHandshakeScope (e : Loaded load a) :
    Scoped .linuxRV a.b (hasHandshakeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 254) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 258) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem hasHandshake (e : Loaded load a) (h : KeyState a 254 v s) :
    ∃ z, Runs a (hasHandshakeLog a.b) s z ∧
      KeyState a (if v &&& 2#64 = 0#64 then 272 else 262) v z := by
  have c := h.sel.ready
  have p98 := c.here
  rw [e.caller] at p98
  obtain ⟨r98,p99⟩ := one_andi e p98 (by decide) (src := 5) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.value 2 rfl
  let u99 := regStep load.actualEntry 254 s 6 (v &&& 2#64)
  change At (a := a) load u99 258 at p99
  have lhs : HasWord u99 6 (v &&& 2#64) := word_set (validReg _ (by decide)) _
  have br := one_branch e p99 (by decide) (target := 272) (lhs := 6) (rhs := 0)
    .eq (14) _ 0#64 (.inr (validReg _ (by decide))) (.inl rfl) (lhs) (rfl) rfl (pc_relative _ _ rfl) rfl
  dsimp only at br
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  have path := r98.append br.1
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨if v &&& 2#64 = 0#64 then jumpStep load.actualEntry 258 u99 (address load.actualEntry 272)
    else skipStep load.actualEntry 258 u99,?_,⟨⟨⟨(by rw [e.caller];exact br.2),(by split;exact ((c.sp).regKeep (by decide)).jump;exact ((c.sp).regKeep (by decide)).skip),
      (by split <;> exact c.bank),c.framed.mem br.2.frame (by split <;> rfl)⟩,
    (by split <;> exact c.view),(by split;exact ((c.state).regKeep (by decide)).jump;exact ((c.state).regKeep (by decide)).skip),(by split;exact ((c.conn).regKeep (by decide)).jump;exact ((c.conn).regKeep (by decide)).skip)⟩,(by split;exact ((h.sel.value).regKeep (by decide)).jump;exact ((h.sel.value).regKeep (by decide)).skip)⟩,
    (by split;exact ((h.value).regKeep (by decide)).jump;exact ((h.value).regKeep (by decide)).skip)⟩
  unfold hasHandshakeLog
  rw [e.entry];exact path

def keysDiscardedLog (p : Buffers) : List Event :=
  [⟨p.entry + 262, 4, []⟩,
   ⟨p.entry + 266, 4, []⟩]

theorem keysDiscardedScope (e : Loaded load a) :
    Scoped .linuxRV a.b (keysDiscardedLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 262) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 266) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem keysDiscarded (e : Loaded load a) (h : KeyState a 262 v s) :
    ∃ z, Runs a (keysDiscardedLog a.b) s z ∧
      KeyState a (if v &&& 4#64 ≠ 0#64 then 272 else 270) v z := by
  have c := h.sel.ready
  have p100 := c.here
  rw [e.caller] at p100
  obtain ⟨r100,p101⟩ := one_andi e p100 (by decide) (src := 5) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.value 4 rfl
  let u101 := regStep load.actualEntry 262 s 6 (v &&& 4#64)
  change At (a := a) load u101 266 at p101
  have lhs : HasWord u101 6 (v &&& 4#64) := word_set (validReg _ (by decide)) _
  have br := one_branch e p101 (by decide) (target := 272) (lhs := 6) (rhs := 0)
    .ne (6) _ 0#64 (.inr (validReg _ (by decide))) (.inl rfl) (lhs) (rfl) rfl (pc_relative _ _ rfl) rfl
  dsimp only at br
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  have path := r100.append br.1
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨if v &&& 4#64 ≠ 0#64 then jumpStep load.actualEntry 266 u101 (address load.actualEntry 272)
    else skipStep load.actualEntry 266 u101,?_,⟨⟨⟨(by rw [e.caller];exact br.2),(by split;exact ((c.sp).regKeep (by decide)).jump;exact ((c.sp).regKeep (by decide)).skip),
      (by split <;> exact c.bank),c.framed.mem br.2.frame (by split <;> rfl)⟩,
    (by split <;> exact c.view),(by split;exact ((c.state).regKeep (by decide)).jump;exact ((c.state).regKeep (by decide)).skip),(by split;exact ((c.conn).regKeep (by decide)).jump;exact ((c.conn).regKeep (by decide)).skip)⟩,(by split;exact ((h.sel.value).regKeep (by decide)).jump;exact ((h.sel.value).regKeep (by decide)).skip)⟩,
    (by split;exact ((h.value).regKeep (by decide)).jump;exact ((h.value).regKeep (by decide)).skip)⟩
  unfold keysDiscardedLog
  rw [e.entry];exact path


end Quic.OnLossTimer.RISCV64
