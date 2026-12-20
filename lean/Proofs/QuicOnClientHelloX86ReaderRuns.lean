import Proofs.QuicTPReadX86Admitted
import Proofs.QuicOnClientHelloX86Launch

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.TPRead (Wire PublicWire PublicContext)
open Quic.TPRead.Registered (context state prefix_state priorMax)

variable {r : ReaderPlan os.profile} {lo : Address} {xs ys : Wire}
  {t u : Cpu} {d : Invocation os} {log : ReaderLog} {n : Nat}

def priorRecord (a : Invocation os) := view (bytes a.initial.mem) a.b.connection

abbrev ReadDone (a : Invocation os) (r : ReaderPlan os.profile) (s : Cpu) (lo : Address) (xs : Wire) :=
  TPRead.X86_64.Complete (readerAt a r s lo (endOf lo xs))

theorem Calling.route (h : Calling a r s lo xs) (done : ReadDone a r s lo xs log n t) :
    Route engine os.profile a.b (children a r)
      [.nested .params (.inr (.inr (.inr (.inr log))))] s t := by
  have entry := h.admitted.loaded.pc
  refine .call .params (readerPresent _) (congrArg some entry) ?_ ?_ ?_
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

theorem Calling.paired {k : Load os.profile} (e : Loaded l a) (f : Loaded k d)
    (h : Calling a r s lo xs) (j : Calling d r u lo ys)
    (layout : a.b = d.b)
    (ctx : PublicContext (context (priorRecord a)) (context (priorRecord d)))
    (pub : PublicWire (context (priorRecord a)) (context (priorRecord d)) xs ys)
    (tx : (state (priorRecord a)).txMax = (state (priorRecord d)).txMax) :
    ∃ (es : ReaderLog) (code : Nat) (v w : Cpu),
      ReadDone a r s lo xs es code v ∧ ReadDone d r u lo ys es code w ∧
      TPRead.Registered.cost TPRead.Registered.steps es ≤ 240 * xs.length + 512 := by
  have same := h.outside.record e.geometry
  have other := j.outside.record f.geometry
  have slice : (readerAt a r s lo (endOf lo xs)).b = (readerAt d r u lo (endOf lo ys)).b := by
    change r.buffers a.b lo (endOf lo xs) = r.buffers d.b lo (endOf lo ys)
    rw [layout,endOf,endOf,pub.size]
  have hp := h.admitted
  have jp := j.admitted
  have ctx' : PublicContext (context (view (bytes s.mem) a.b.connection))
      (context (view (bytes u.mem) d.b.connection)) := by
    rw [same.ctx,other.ctx];exact ctx
  have pub' : PublicWire (context (view (bytes s.mem) a.b.connection))
      (context (view (bytes u.mem) d.b.connection))
      (TPRead.Registered.incomingWire (r.buffers a.b lo (endOf lo xs)) (bytes s.mem))
      (TPRead.Registered.incomingWire (r.buffers d.b lo (endOf lo ys)) (bytes u.mem)) := by
    rw [h.payload,j.payload,same.ctx,other.ctx];exact pub
  have tx' : (state (view (bytes s.mem) a.b.connection)).txMax =
      (state (view (bytes u.mem) d.b.connection)).txMax := by
    rw [prefix_state same,prefix_state other];exact tx
  obtain ⟨es,code,v,w,lhs,rhs,cost⟩ := TPRead.X86_64.pairedRuns hp.loaded jp.loaded hp.decode jp.decode
    hp.compare jp.compare hp.copy jp.copy slice ctx' pub' tx'
  refine ⟨es,code,v,w,lhs,rhs,?_⟩
  rw [TPRead.Registered.cost_eq,← h.payload]
  exact cost

end Quic.OnClientHello.X86_64
