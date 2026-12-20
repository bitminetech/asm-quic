import Proofs.QuicMayElicitARM64Baseline
import Proofs.QuicAppFramesGateApply
import Proofs.QuicAppFramesARM64GateView

namespace Quic.AppFrames.ARM64
variable {ctx : Registered.GateContext}
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open MayElicit.Contract
variable {s : Arm64.State}
variable {ring : Load os.profile}

theorem gateUnique {xs ys : Observations} {t u : Arm64.State}
    (first : gateRun os a ring s xs t) (second : gateRun os a ring s ys u) : t = u := by
  cases os <;> unfold gateRun at first second
  all_goals
    obtain ⟨c, r, front, back, h1, n1, h2, h3, n3, h⟩ := first
    obtain ⟨c', r', front', back', k1, m1, k2, k3, m3, k⟩ := second
    obtain ⟨rfl, rfl⟩ := h1.unique k1 (n1.trans m1.symm)
    cases MayElicit.ARM64Frame.counted_unique (fun _ => rfl) h2 k2
    obtain ⟨rfl, rfl⟩ := h3.unique k3 (n3.trans m3.symm)
    exact rfl

structure GatePost (a : Invocation os) (s t : Arm64.State) (ctx : GateContext) : Prop where
  status : reg t 0 = 0
  returned : t.status = .Running ∧ t.sp = s.sp ∧ reg t 29 = reg s 29 ∧ reg t 30 = reg s 30 ∧
    t.pc = reg s 30 ∧ MayElicit.ARM64Frame.abi t = MayElicit.ARM64Frame.abi s
  memory : t.mem = (MayElicit.ARM64Frame.afterRing s).write64 (reg s 4)
    (MayElicit.decisionWord {ctx.gate with needsReference := ctx.c.need}).toBitVec

theorem runGate (e : Loaded l a) (h : LiveGate a s ctx) (adm : gateGranted os a ring s)
    (rest : Children Arm64.State) :
    let obs := planned os.profile (gateKey os.profile a.b ring ctx.c)
    ∃ t, Route engine os.profile a.b (gateChildren a ring rest)
      [.nested .admission (.inl obs)] s t ∧
      GatePost a s t ctx ∧ obs.length = MayElicit.Resources.steps os.profile := by
  have input := h.gate_input e
  have key := h.gate_key ring
  cases os
  case linux =>
    obtain ⟨t,path,status,ret,mem,len⟩ :=
      gateReplay (MayElicit.ARM64Frame.machine .linux) MayElicit.ARM64Frame.linux_equal _ adm
    have keyEq : (MayElicit.ARM64Frame.machine .linux).publicKey
        ⟨ring,a.b.child .admission,s⟩ =
        gateKey (Quic.HeapAlloc.ARM64.OS.linux).profile a.b ring ctx.c := key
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
      gateReplay (MayElicit.ARM64Frame.machine .macos) MayElicit.ARM64Frame.macos_equal _ adm
    have keyEq : (MayElicit.ARM64Frame.machine .macos).publicKey
        ⟨ring,a.b.child .admission,s⟩ =
        gateKey (Quic.HeapAlloc.ARM64.OS.macos).profile a.b ring ctx.c := key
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
      gateReplay (MayElicit.ARM64Frame.machine .windows) MayElicit.ARM64Frame.windows_equal _ adm
    have keyEq : (MayElicit.ARM64Frame.machine .windows).publicKey
        ⟨ring,a.b.child .admission,s⟩ =
        gateKey (Quic.HeapAlloc.ARM64.OS.windows).profile a.b ring ctx.c := key
    rw [keyEq] at path len
    refine ⟨t,?_,⟨Option.some.inj status,ret,?_⟩,len⟩
    · apply gateRoute rest (s := s) (t := t) (engine := engine) (b := a.b)
        (congrArg some h.pc) adm path
      intro ys u other
      exact gateUnique (a := a) (ring := ring) (s := s)
        (xs := planned _ (gateKey _ a.b ring ctx.c)) (ys := ys) path other
    · rw [← input]
      exact mem

end Quic.AppFrames.ARM64
