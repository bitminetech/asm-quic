import Proofs.QuicMayElicitX86Baseline
import Proofs.QuicFramesOutGateApply
import Proofs.QuicFramesOutX86GateView

namespace Quic.FramesOut.X86_64
variable {ctx : Registered.GateContext}
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open MayElicit.Contract
variable {s : Cpu}
variable {ring : Load os.profile}

theorem gateUnique {xs ys : Observations} {t u : Cpu}
    (first : gateRun os a ring s xs t) (second : gateRun os a ring s ys u) : t = u := by
  cases os <;> unfold gateRun at first second
  all_goals
    obtain ⟨c, r, v, f1, f2, f3, f4, h⟩ := first
    obtain ⟨c', r', v', g1, g2, g3, g4, k⟩ := second
    cases Option.some.inj (f1.symm.trans g1)
    cases Option.some.inj (f2.symm.trans g2)
    cases Option.some.inj (f3.symm.trans g3)
    exact Option.some.inj (f4.symm.trans g4)

structure GatePost (a : Invocation os) (s t : Cpu) (ctx : GateContext) : Prop where
  status : t.regs.rax = 0
  returned : t.ms = none ∧ t.regs.rsp = s.regs.rsp+8 ∧
    t.rip = s.mem.readSize .q s.regs.rsp ∧ MayElicit.X86Frame.abi t = MayElicit.X86Frame.abi s
  memory : t.mem = (MayElicit.X86Frame.afterRing s).writeSize .q s.regs.r8
    (MayElicit.decisionWord {ctx.gate with needsReference := ctx.c.need}).toBitVec

theorem runGate (e : Loaded l a) (h : LiveGate a s ctx) (adm : gateGranted os a ring s)
    (rest : Children Cpu) :
    let obs := planned os.profile (gateKey os.profile a.b ring ctx.c)
    ∃ t, Route engine os.profile a.b (gateChildren a ring rest)
      [.nested .admission (.inl obs)] s t ∧
      GatePost a s t ctx ∧ obs.length = MayElicit.Resources.steps os.profile := by
  have input := h.gate_input e
  have key := h.gate_key ring
  cases os
  case linux =>
    obtain ⟨t,path,status,ret,mem,len⟩ :=
      gateReplay (MayElicit.X86Frame.machine .linux) MayElicit.X86Frame.linux_equal _ adm
    have keyEq : (MayElicit.X86Frame.machine .linux).publicKey
        ⟨ring,a.b.child .admission,gateGrants a,s⟩ =
        gateKey (Quic.HeapAlloc.X86_64.OS.linux).profile a.b ring ctx.c := key
    rw [keyEq] at path len
    refine ⟨t,?_,⟨Option.some.inj status,ret,?_⟩,len⟩
    · apply gateRoute rest (s := s) (t := t) (engine := engine) (b := a.b)
        (congrArg some h.pc) adm path
      intro ys u other
      exact gateUnique (a := a) (ring := ring) (s := s)
        (xs := planned _ (gateKey _ a.b ring ctx.c)) (ys := ys) path other
    · rw [← input]
      exact mem
  case macos =>
    obtain ⟨t,path,status,ret,mem,len⟩ :=
      gateReplay (MayElicit.X86Frame.machine .macos) MayElicit.X86Frame.macos_equal _ adm
    have keyEq : (MayElicit.X86Frame.machine .macos).publicKey
        ⟨ring,a.b.child .admission,gateGrants a,s⟩ =
        gateKey (Quic.HeapAlloc.X86_64.OS.macos).profile a.b ring ctx.c := key
    rw [keyEq] at path len
    refine ⟨t,?_,⟨Option.some.inj status,ret,?_⟩,len⟩
    · apply gateRoute rest (s := s) (t := t) (engine := engine) (b := a.b)
        (congrArg some h.pc) adm path
      intro ys u other
      exact gateUnique (a := a) (ring := ring) (s := s)
        (xs := planned _ (gateKey _ a.b ring ctx.c)) (ys := ys) path other
    · rw [← input]
      exact mem
  case windows =>
    obtain ⟨t,path,status,ret,mem,len⟩ :=
      gateReplay (MayElicit.X86Frame.machine .windows) MayElicit.X86Frame.windows_equal _ adm
    have keyEq : (MayElicit.X86Frame.machine .windows).publicKey
        ⟨ring,a.b.child .admission,gateGrants a,s⟩ =
        gateKey (Quic.HeapAlloc.X86_64.OS.windows).profile a.b ring ctx.c := key
    rw [keyEq] at path len
    refine ⟨t,?_,⟨Option.some.inj status,ret,?_⟩,len⟩
    · apply gateRoute rest (s := s) (t := t) (engine := engine) (b := a.b)
        (congrArg some h.pc) adm path
      intro ys u other
      exact gateUnique (a := a) (ring := ring) (s := s)
        (xs := planned _ (gateKey _ a.b ring ctx.c)) (ys := ys) path other
    · rw [← input]
      exact mem

end Quic.FramesOut.X86_64
