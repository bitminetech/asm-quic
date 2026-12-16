import Expected.QuicStreamAckedRISCV64Insert
import Proofs.QuicStreamLostRISCV64Equal
import Proofs.QuicStreamAckedRISCV64CallSafe
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.CrxTouches.Registered (Obs)
open Quic.RangesAdd.Registered (Entered Runs requirements)

theorem insertEqual : Equal (requirements insertModel) := Quic.RangesAdd.RISCV64.linux_equal

theorem insertKept {c : RangesAdd.RISCV64.Invocation} {es : List Obs}
    (h : InsertRun insertModel l c es t) :
    (t.regs.get? .x10).isSome ∧ (∀ r, (c.state.regs.get? r).isSome → (t.regs.get? r).isSome) := by
  obtain ⟨u,run,done,abi,present,_⟩ := RangesAdd.RISCV64.registered_tracked l c h.entered
  have eq := (RangesAdd.Registered.complete_unique
    (step := insertModel.step l c) (done := insertModel.complete l c)
    RangesAdd.RISCV64.transition_deterministic (fun _ h _ _ => RangesAdd.RISCV64.transition_terminal h)
    run done h.run h.done).2
  subst u
  exact ⟨present,abi.2.2⟩

end Quic.StreamAcked.RISCV64
