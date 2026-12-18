import Proofs.QuicOnStreamWriteRISCV64ResetExit

noncomputable section
namespace Quic.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def Rejection (a : Invocation) (es : List Event) :=
  ∃ valid : Valid a.x, ∃ nz : a.x.offset ≠ 0,
    Quic.StreamResetLocal.RISCV64.Shape (resetKey .linuxRV a.b a.x valid nz) es ∧
    es.length ≤ 128 + 2424 * (a.x.tx.length + a.x.rx.length)

def rejectPath (a : Invocation) (es : List Event) :=
  (rejectLog a.b).map Observation.step ++ [.reset es]

theorem reject (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 202))
    (slot : wordAt (bytes a s) (a.b.locator .linuxRV) = a.x.offset) (nz : a.x.offset ≠ 0) :
    ∃ t es out, Route engine .linuxRV a.b (children a) (rejectPath a es) s t ∧
      Rejection a es ∧ StreamResetLocal.Result a.x.extent a.x.slot 0 a.x.arena a.x.tx a.x.rx out ∧
      Restorable a (placed a.b (original a) out) t ∧
      t.regs.get? .PC = some (a.b.entry + 216) := by
  obtain ⟨u,run,k⟩ := enter_reset e c pc slot
  have data := (k.view.transfer e.geometry e.input).reset nz k.slot k.zero
  obtain ⟨i,key⟩ := data.input
  have ready := reset_entry e k i
  obtain ⟨es,t,h⟩ := Quic.StreamResetLocal.RISCV64.total ready
  have w : resetWitness a u t es :=
    ⟨resetCall a u i,rfl,rfl,rfl,rfl,rfl,ready,h.path,h.calls⟩
  have path := reset_route e.geometry k.pc w
  obtain ⟨out,result,mirror⟩ := data.outcome (n := bytes a t) i key h.result
  refine ⟨t,es,out,Route.append (.block run (reject_scope e)) path,
    ⟨data.valid,nz,?_,?_⟩,result,reset_exit e k h mirror⟩
  · rw [← key];exact h.trace
  · have tx : i.tx = a.x.tx := congrArg StreamResetLocal.Registered.Public.tx key
    have rx : i.rx = a.x.rx := congrArg StreamResetLocal.Registered.Public.rx key
    rw [← tx,← rx];exact h.bound

end Quic.OnStreamWrite.RISCV64
