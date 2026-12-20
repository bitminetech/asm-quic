import Proofs.QuicMayElicitRVBaseline
import Proofs.QuicAppFramesGateApply
import Proofs.QuicAppFramesRISCV64GateView

noncomputable section
namespace Quic.AppFrames.RISCV64
variable {ctx : Registered.GateContext}
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open MayElicit.Contract
open Quic.RISCV64.WordRAM
variable {ring : Load .linuxRV}

theorem gateUnique {xs ys : Observations} {t u : RAMMachine}
    (first : gateRun a ring s xs t) (second : gateRun a ring s ys u) : t = u := by
  obtain ⟨c, s, r, h1, h2, h3, h4, h⟩ := first
  obtain ⟨c', s', r', g1, g2, g3, g4, k⟩ := second
  cases (EStateM.Result.ok.inj (h1.symm.trans g1)).2
  cases (EStateM.Result.ok.inj (h2.symm.trans g2)).2
  cases (EStateM.Result.ok.inj (h3.symm.trans g3)).2
  exact (EStateM.Result.ok.inj (h4.symm.trans g4)).2

structure GatePost (a : Invocation) (s t : RAMMachine) (ctx : GateContext) : Prop where
  status : t.regs.get? .x10 = some 0
  returned : t.regs.get? .PC = some (gateArgs a s).ra ∧ t.regs.get? .x1 = some (gateArgs a s).ra ∧
    t.regs.get? .x2 = some (gateArgs a s).sp ∧ MayElicit.RVImage.ABI (gateArgs a s) t
  memory : t.mem = (patchWord (MayElicit.RVImage.afterRing (gateArgs a s))
    (a.physical (gateArgs a s).out)
    (MayElicit.decisionWord {ctx.gate with needsReference := ctx.c.need}).toBitVec).mem

theorem runGate (e : Loaded l a) (h : LiveGate a s ctx) (adm : gateGranted a ring s)
    (rest : Children RAMMachine) :
    let obs := planned .linuxRV (gateKey .linuxRV a.b ring ctx.c)
    ∃ t, Route engine .linuxRV a.b (gateChildren a ring rest)
      [.nested .admission (.inl obs)] s t ∧
      GatePost a s t ctx ∧ obs.length = MayElicit.Resources.steps .linuxRV := by
  have input := h.gate_input e
  have ent : MayElicit.RVImage.ExecutionEntry ring (gateArgs a s) := adm.1.1
  have fixed : a.b.child .admission = (MayElicit.coordinates .linuxRV).gate := by
    have pc := Option.some.inj (h.pc.symm.trans ent.pc)
    simpa [MayElicit.RVImage.atOffset] using pc
  have key := h.gate_key ring fixed ent.atRing
  · obtain ⟨t,path,status,ret,mem,len⟩ :=
      gateReplay MayElicit.RVImage.machine MayElicit.RVImage.linux_equal _ adm
    have keyEq : (MayElicit.RVImage.machine).publicKey
        (gateInvocation a ring s) =
        gateKey .linuxRV a.b ring ctx.c := key
    rw [keyEq] at path len
    refine ⟨t,?_,⟨status,ret,?_⟩,len⟩
    · apply gateRoute rest (s := s) (t := t) h.pc adm path
      intro ys u other
      exact gateUnique path other
    · rw [← input]
      exact mem

end Quic.AppFrames.RISCV64
