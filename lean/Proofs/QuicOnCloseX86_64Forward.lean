import Proofs.QuicOnCloseX86_64Args

namespace Quic.OnClose.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)

set_option linter.unusedSimpArgs false
variable (c)

def launchClose (t : Cpu) := forward c (reasoned c (written c t))
def activeTrace := testTrace c ++ gateTrace c ++ changesTrace c ++ reasonTrace c ++ argsTrace c

theorem reached (h : Back c t es) (yes : c.d.active) (canon : canonical c.d.close.base = true) :
    Route c t (activeTrace c) (launchClose c t) ∧ Kept c (launchClose c t) := by
  have abi : Lookup.X86_64.ABI (invoked c) t := h.run.abi
  obtain ⟨w,e,regs,live,pc,_⟩ := writeRun c h yes.1 yes.2
  have mem : (written c t).mem = changed c t := by rw [changed,if_neg yes.1];exact e
  have kept : Kept c (written c t) :=
    (Private.kept (after c h)).trans ((frameDelta c mem).weaken (fun _ => Or.inr))
  have sp : (written c t).regs.rsp = c.d.base := by rw [regs];exact framePtr c (t := t) h
  have state : (written c t).regs.rbx = c.d.d.b.state := by
    rw [regs];exact abi.2.2.2.2 .rbx (.inl rfl)
  obtain ⟨r,f⟩ := reasonRun c kept pc live sp
  have arg := argsRun c f rfl live sp state (eventRead c h mem) canon
  refine ⟨.append (.append (.append (.append (testRun c h) (gateRun c h yes.1)) w) r) arg,?_⟩
  refine f.trans (MemoryFrame.word _ (c.d.d.b.low+16) (c.d.entry+88) ?_)
  intro j hj
  left
  have fit := stackFit c
  have valid := c.loans.frameIn.1
  unfold inside Region.Valid at *
  change c.d.frame.Contains (atByte (c.d.d.b.low+16) j)
  unfold Region.Contains
  rw [disp (by omega)];omega

end Quic.OnClose.X86_64
