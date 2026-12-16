import Expected.QuicStreamAckedRISCV64LossRun
import Proofs.QuicStreamLostRISCV64Equal
import Proofs.QuicStreamAckedRISCV64LossGrant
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

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {recov : Recovery d (buffers a) (lossOffset a)} {c : StreamLoss.Registered.Data .linuxRV}

variable {call : StreamLoss.RVBody.Call} {es : List RetryEvent}

theorem lossEqual :
    Equal (StreamLoss.Registered.requirements (StreamLoss.RVBody.model)) := StreamLoss.RVBody.linux_equal

theorem Retrying.enter (h : Retrying a s r) (e : Loaded l a)
    (env : LossEnv a d)
    (info : LossData a.input recov (bytes a s) r c) :
    ∃ call : StreamLoss.RVBody.Call, call.g.s = s ∧
      call.g.physical = a.physical ∧ call.g.footprint = a.footprint ∧
      HEq call.g.d c := by
  exact ⟨⟨⟨c,s,a.physical,a.footprint⟩,h.ready e env info⟩,rfl,rfl,rfl,HEq.rfl⟩

end Quic.StreamAcked.RISCV64
