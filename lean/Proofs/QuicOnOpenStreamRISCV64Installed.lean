import Proofs.QuicOnOpenStreamRISCV64ChildControl
import Proofs.QuicOnOpenStreamInstalled

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem child_outcome {es : List Event} (e : Loaded load a) (k : CreationReady a s)
    (active : a.x.Active)
    (w : StreamNew.Registered.Completed Quic.StreamNew.RISCV64.machine.model a.calls.create (child e k active) es t) :
    t.regs.get? .PC = some (a.b.entry + 76) ∧
    ((a.x.opened = none ∧ Control a (original a) t ∧ HasWord t 10 1) ∨
     (HasWord t 10 0 ∧ Control a (bytes a t) t ∧
       wordAt (bytes a t) (a.b.request .linuxRV) = a.x.offset ∧ ∃ i, Installed a.b a.x (bytes a t) i)) := by
  have h := child_frame e k active w
  have d := Quic.StreamNew.RISCV64.precise_return (create_loaded e k active) w
  have pc := d.pc
  rw [child_buffers] at pc
  refine ⟨by exact pc,?_⟩
  have data := k.held.view.transfer e.geometry e.input
  have v := d.view
  have ret := d.exactStatus
  unfold Quic.StreamNew.RISCV64.original Quic.StreamNew.RISCV64.request at v
  unfold Quic.StreamNew.RISCV64.original at ret
  rw [child_buffers,child_layout] at v ret
  have eq : Mirror a.b.extent (view (bytes a t) a.b.state)
      (StreamNew.result a.x.layout (view (bytes a s) a.b.state)
        (view (bytes a s) (a.b.request .linuxRV))) := v
  have code : HasWord t 10 (StreamNew.status a.x.layout (view (bytes a s) a.b.state)) := ret
  rcases h.outcome e.geometry data active k.staged eq with ⟨no,err,same⟩|⟨ok,found⟩
  · rw [err] at code
    exact .inl ⟨no,child_control e k active w (h.noSlot e.geometry k.held.view data same),code⟩
  · rw [ok] at code
    exact .inr ⟨code,child_control e k active w (fun _ _ => rfl),
      h.request e.geometry k.staged,found⟩

end Quic.OnOpenStream.RISCV64
