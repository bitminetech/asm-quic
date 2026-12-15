import Proofs.QuicOnCloseARM64Args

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
set_option linter.unusedSimpArgs false
variable (c)

def launchClose (t : State) := forward c (reasoned c (written c t))
def activeTrace := testTrace c ++ gateTrace c ++ changesTrace c ++ reasonTrace c ++ argsTrace c

theorem reached (h : Back c t es) (yes : c.d.active) :
    Route c t (activeTrace c) (launchClose c t) ∧ Kept c (launchClose c t) := by
  have abi : Lookup.ARM64.ABI (invoked c) t := h.run.abi
  obtain ⟨w,pc⟩ := writeRun c h yes.1 yes.2
  have mem : (written c t).mem = changed c t := by rw [changed,if_neg yes.1];rfl
  have kept : Kept c (written c t) :=
    (Private.kept (after c h)).trans ((frameDelta c mem).weaken (fun _ => Or.inr))
  obtain ⟨r,f⟩ := reasonRun c kept pc abi.1 abi.2.2.1
  have head : (reasoned c (written c t)).pc = c.d.entry+80 := by
    change (written c t).pc+4+4 = _;rw [pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have arg := argsRun c f head abi.1 abi.2.2.1 rfl rfl (eventRead c h mem)
  exact ⟨.append (.append (.append (.append (testRun c h) (gateRun c h yes.1)) w) r) arg,f⟩

end Quic.OnClose.ARM64
