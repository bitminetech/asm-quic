import Proofs.QuicTPReadRISCV64Admitted
import Proofs.QuicOnClientHelloRISCV64Launch

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire PublicWire PublicContext)
open Quic.TPRead.Registered (context state prefix_state priorMax)

variable {r : ReaderPlan .linuxRV} {lo : Address} {xs ys : Wire}
  {t u : RAMMachine} {d : Invocation} {log : ReaderLog} {n : Nat}

def priorRecord (a : Invocation) := view (bytes a a.initial) a.b.connection

abbrev ReadDone (a : Invocation) (r : ReaderPlan .linuxRV) (s : RAMMachine) (lo : Address) (xs : Wire) :=
  TPRead.RISCV64.Complete (readerAt a r s lo (endOf lo xs))

theorem Calling.route (h : Calling a r s lo xs) (done : ReadDone a r s lo xs log n t) :
    Route engine .linuxRV a.b (children a r)
      [.nested .params (.inr (.inr (.inr (.inr log))))] s t := by
  have entry := h.admitted.loaded.pc
  refine .call .params (readerPresent _) entry ?_ ?_ ?_
  · refine ⟨rfl,?_⟩
    simp only [h.address]
    exact done.first
  · refine ⟨rfl,?_⟩
    simp only [h.address]
    exact ⟨h.admitted,done.route⟩
  · rintro v ⟨_,f⟩
    apply done.unique
    simp only [h.address] at f
    exact f

theorem Calling.paired {k : Load .linuxRV} (e : Loaded l a) (f : Loaded k d)
    (h : Calling a r s lo xs) (j : Calling d r u lo ys)
    (layout : a.b = d.b)
    (ctx : PublicContext (context (priorRecord a)) (context (priorRecord d)))
    (pub : PublicWire (context (priorRecord a)) (context (priorRecord d)) xs ys)
    (tx : (state (priorRecord a)).txMax = (state (priorRecord d)).txMax) :
    ∃ (es : ReaderLog) (code : Nat) (v w : RAMMachine),
      ReadDone a r s lo xs es code v ∧ ReadDone d r u lo ys es code w ∧
      TPRead.Registered.cost TPRead.Registered.steps es ≤ 240 * xs.length + 512 := by
  have same := h.outside.record e.geometry
  have other := j.outside.record f.geometry
  have slice : (readerAt a r s lo (endOf lo xs)).b = (readerAt d r u lo (endOf lo ys)).b := by
    change r.buffers a.b lo (endOf lo xs) = r.buffers d.b lo (endOf lo ys)
    rw [layout,endOf,endOf,pub.size]
  have hp := h.admitted
  have jp := j.admitted
  have ctx' : PublicContext (context (view (bytes a s) a.b.connection))
      (context (view (bytes d u) d.b.connection)) := by
    rw [same.ctx,other.ctx];exact ctx
  have pub' : PublicWire (context (view (bytes a s) a.b.connection))
      (context (view (bytes d u) d.b.connection))
      (TPRead.Registered.incomingWire (r.buffers a.b lo (endOf lo xs)) (bytes a s))
      (TPRead.Registered.incomingWire (r.buffers d.b lo (endOf lo ys)) (bytes d u)) := by
    rw [h.payload,j.payload,same.ctx,other.ctx];exact pub
  have tx' : (state (view (bytes a s) a.b.connection)).txMax =
      (state (view (bytes d u) d.b.connection)).txMax := by
    rw [prefix_state same,prefix_state other];exact tx
  obtain ⟨es,code,v,w,lhs,rhs,cost⟩ := TPRead.RISCV64.pairedRuns hp.loaded jp.loaded hp.decode jp.decode
    hp.compare jp.compare hp.copy jp.copy slice ctx' pub' tx'
  refine ⟨es,code,v,w,lhs,rhs,?_⟩
  rw [TPRead.Registered.cost_eq,← h.payload]
  exact cost

end Quic.OnClientHello.RISCV64
