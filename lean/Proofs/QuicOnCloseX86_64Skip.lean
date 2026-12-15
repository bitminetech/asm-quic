import Proofs.QuicOnCloseX86_64Exit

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

def bypassTrace := testTrace c ++ if c.d.d.v.answer = 0 then [] else gateTrace c

theorem highRegs (h : Back c t es) (g : GPR) (hg : HeapAlloc.X86_64.preserved g) (ne : g ≠ .rbx) :
    t.regs.get g = c.s.regs.get g := by
  have abi : Lookup.X86_64.ABI (invoked c) t := h.run.abi
  have eq : t.regs.get g = (launch c).regs.get g := abi.2.2.2.2 g hg
  rw [eq]
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl
  · contradiction
  all_goals simp only [launch,outArg,stateArg,handleArg,savedEvent,saveArg,subSp,start,Regs.get]

theorem bypass (h : Back c t es) (no : ¬ c.d.active) :
    ∃ u, Route c t (bypassTrace c) u ∧ Returning c u ∧ u.mem = t.mem := by
  have abi : Lookup.X86_64.ABI (invoked c) t := h.run.abi
  have img := (Private.kept (after c h)).loaded.code
  have zero : t.regs.rax = 0 := Option.some.inj h.run.result.1
  have regs := highRegs c h
  have ambient : HeapFree.X86_64.ambient t = HeapFree.X86_64.ambient c.s :=
    abi.2.2.2.1.trans (launchAmbient c)
  by_cases z : c.d.d.v.answer = 0
  · refine ⟨tested c t,?_,⟨img,abi.1,if_pos z,framePtr c (t := t) h,(reloaded c h).1,
      (reloaded c h).2.1,ambient,?_,zero⟩,rfl⟩
    · rw [bypassTrace,if_pos z,List.append_nil];exact testRun c h
    · intro g hg ne
      have eq := regs g hg ne
      rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> exact eq
  · have bad : ¬ c.d.selected.state.toNat < 3 := fun v => no ⟨z,v⟩
    refine ⟨gated c t,?_,⟨img,abi.1,if_neg bad,framePtr c (t := t) h,(reloaded c h).1,
      (reloaded c h).2.1,ambient,?_,zero⟩,rfl⟩
    · rw [bypassTrace,if_neg z];exact .append (testRun c h) (gateRun c h z)
    · intro g hg ne
      have eq := regs g hg ne
      rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> exact eq

end Quic.OnClose.X86_64
