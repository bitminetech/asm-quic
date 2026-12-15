import Proofs.QuicOnCloseARM64Gate

namespace Quic.OnClose.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (reg)
open Quic.HeapAlloc.ARM64 (addCarry)
set_option linter.unusedSimpArgs false
variable (c)

def mark (w : Address) := w ||| 1024
def flags (t : State) := set (gated c t) 9 (c.d.flags c.d.d.v.answer)
def marked (t : State) := set (flags c t) 9 (mark (c.d.flags c.d.d.v.answer))
def written (t : State) :=
  ((marked c t).setMem (t.mem.write64 c.d.flagAddr (mark (c.d.flags c.d.d.v.answer)))).advancePC
def changesTrace : List Obs :=
  [(c.d.entry+60,some (c.d.flagAddr,8),none),
    (c.d.entry+64,none,none),(c.d.entry+68,none,some (c.d.flagAddr,8))]

theorem writeRun (h : Back c t es) (yes : c.d.d.v.answer ≠ 0) (okState : c.d.selected.state.toNat < 3) :
    Route c (gated c t) (changesTrace c) (written c t) ∧ (written c t).pc = c.d.entry+72 := by
  have f := Private.kept (after c h)
  have live : t.status = .Running := (show Lookup.ARM64.ABI (invoked c) t from h.run.abi).1
  have p1 : (gated c t).pc = c.d.entry+60 := if_pos okState
  have ok : inside c.d.d.b.ram c.d.flagAddr 8 :=
    ⟨(flagsFit c.d yes).1.2.1,(flagsFit c.d yes).1.2.2⟩
  have b : Route c (gated c t) [(c.d.entry+60,some (c.d.flagAddr,8),none)] (flags c t) := by
    refine tick (i := 15) (op := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 11) 72))
      (by decide) p1 live f (by decide +kernel) ?_ ?_ ?_ (fun _ _ bad => by cases bad)
    · change ((gated c t).pc,some (c.d.flagAddr,8),none) = (_ : Obs)
      rw [p1]
    · have rd := f.readable _ _ (c.read c.d.d.b.ram (by simp) _ _ ok)
      rw [loadWord _ (gated c t) 11 9 72 rd]
      change set _ 9 (t.mem.read64 c.d.flagAddr) = _
      rw [flagValue c h yes];rfl
    · intro x n e;cases e;exact .inr ⟨yes,.inl rfl,rfl⟩
  have p2 : (flags c t).pc = c.d.entry+64 := by
    change (gated c t).pc+4 = _;rw [p1,BitVec.add_assoc];rfl
  have d : Route c (flags c t) [(c.d.entry+64,none,none)] (marked c t) := by
    exact quiet (i := 16) (op := .logicalImm .W64 .ORR (.gpr 9) (.gpr 9) 1024)
      (by decide) p2 live f (by decide +kernel) rfl rfl
  have p3 : (marked c t).pc = c.d.entry+68 := by
    change (flags c t).pc+4 = _;rw [p2,BitVec.add_assoc];rfl
  have e : Route c (marked c t) [(c.d.entry+68,none,some (c.d.flagAddr,8))] (written c t) := by
    refine tick (i := 17) (op := .str .X64 (.gpr 9) (.Offset (.gpr 11) 72))
      (by decide) p3 live f (by decide +kernel) ?_ ?_ (fun _ _ bad => by cases bad) ?_
    · change ((marked c t).pc,none,some (c.d.flagAddr,8)) = (_ : Obs)
      rw [p3]
    · have wr := (f.writeable _ _).trans (c.write c.d.d.b.ram (by simp) _ _ ok)
      exact storeWord _ (marked c t) 11 9 72 wr
    · intro x n eq;cases eq;exact .inr ⟨yes,.inl rfl,rfl⟩
  refine ⟨.cons b (.cons d e),?_⟩
  change (marked c t).pc + 4 = _
  rw [p3,BitVec.add_assoc];rfl

end Quic.OnClose.ARM64
