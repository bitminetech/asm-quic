import Expected.QuicFramesOutGateCall
import Proofs.QuicFramesOutGateLease
import Proofs.QuicFramesOutRoute

namespace Quic.FramesOut.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open MayElicit.Contract

variable {p : Profile} {b : Buffers} {l ring : Load p} {calls : Calls p}

theorem gateReplay (m : Machine p) (cert : Equal m.Requirements)
    (a : m.Entry) (adm : m.Admitted a) :
    ∃ t, m.run a (planned p (m.publicKey a)) t ∧ m.status t = some 0 ∧ m.returned a t ∧
      m.exactMemory a t (MayElicit.decisionWord (m.input a)).toBitVec ∧
      (planned p (m.publicKey a)).length = MayElicit.Resources.steps p := by
  have full : m.Complete := cert.terminationAndBounds
  obtain ⟨es,t,run⟩ := full.1 a adm
  have trace : m.Trace := cert.publicControlAndAddresses
  have eq := (trace.1 a es t adm run).1
  subst es
  exact ⟨t,run,cert.referenceStatus a _ t adm run,cert.callingConvention.2 a _ t adm run,
    (cert.referenceOutput a _ t adm run).1,(full.2 a _ t adm run).1⟩

theorem GateLoad.admission {c : GateUse} (z : GateLoad l ring b) (g : Geometry p b)
    (linked : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (bound : Resolved l calls)
    (m : Machine p) (a : m.Entry) (ready : m.ready a)
    (load : m.load a = ring) (key : m.publicKey a = gateKey p b ring c)
    (auth : GatePermissions p b ring (m.grant a)) : m.Admitted a := by
  refine ⟨ready,?_,?_⟩
  · rw [key,load]
    exact (gateBinding c linked placed bound z.target z.branch z.slide).1
  · rw [key]
    exact g.gateLease z.code c auth

theorem gateRoute {S : Type} {engine : Engine S} {s t : S}
    {run : S → Observations → S → Prop} {granted : S → Prop}
    (rest : Children S) (pc : engine.pc s = some (b.child .admission))
    (adm : granted s) {obs : Observations} (ran : run s obs t)
    (unique : ∀ ys u, run s ys u → t = u) :
    Route engine p b (withGate rest run granted) [.nested .admission (.inl obs)] s t := by
  refine .call .admission (Call.present .cryptoGate p) pc ⟨obs,ran⟩ ⟨adm,ran⟩ ?_
  intro u proof
  obtain ⟨ys,r⟩ := proof
  exact unique ys u r

end Quic.FramesOut.Registered
