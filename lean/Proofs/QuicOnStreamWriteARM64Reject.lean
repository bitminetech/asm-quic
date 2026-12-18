import Proofs.QuicOnStreamWriteARM64ResetSystem

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def Rejection (a : Invocation os) (es : List Event) :=
  ∃ valid : Valid a.x, ∃ nz : a.x.offset ≠ 0,
    Quic.StreamResetLocal.ARM64.Shape os (resetKey os.profile a.b a.x valid nz) es ∧
    es.length ≤ 128 + 2424 * (a.x.tx.length + a.x.rx.length)

def rejectPath (a : Invocation os) (es : List Event) :=
  (rejectLog os a.b).map Observation.step ++ [.reset es]

theorem reject (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 244)
    (slot : wordAt (bytes s.mem) (a.b.locator os.profile) = a.x.offset) (nz : a.x.offset ≠ 0) :
    ∃ t es out, Route engine os.profile a.b (children a) (rejectPath a es) s t ∧
      Rejection a es ∧ StreamResetLocal.Result a.x.extent a.x.slot 0 a.x.arena a.x.tx a.x.rx out ∧
      Restorable a (placed a.b (original a) out) t ∧
      t.pc = (a.b.entry + 264) := by
  obtain ⟨u,run,k⟩ := enter_reset e c pc slot
  have data := (k.view.transfer e.geometry e.input).reset nz k.slot k.zero
  obtain ⟨i,key⟩ := data.input
  have ready := reset_entry e k i
  obtain ⟨es,t,h⟩ := Quic.StreamResetLocal.ARM64.total ready
  have w : resetWitness a u t es :=
    ⟨resetCall a u i,rfl,rfl,rfl,rfl,ready,h.path,h.calls⟩
  have path := reset_route e.geometry (congrArg some k.pc) w
  obtain ⟨out,result,mirror⟩ := data.outcome (n := bytes t.mem) i key h.result
  refine ⟨t,es,out,Route.append (.block run (reject_scope e)) path,
    ⟨data.valid,nz,?_,?_⟩,result,reset_exit e k h mirror (reset_system e k h)⟩
  · rw [← key];exact h.trace
  · have tx : i.tx = a.x.tx := congrArg StreamResetLocal.Registered.Public.tx key
    have rx : i.rx = a.x.rx := congrArg StreamResetLocal.Registered.Public.rx key
    rw [← tx,← rx];exact h.bound

end Quic.OnStreamWrite.ARM64
