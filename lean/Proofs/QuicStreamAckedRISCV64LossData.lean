import Expected.QuicStreamAckedRISCV64LossEnv
import Proofs.QuicStreamAckedRetried
import Proofs.QuicStreamAckedRISCV64LossLaunch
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

theorem Retrying.loss_image (h : Retrying a s r) (recov : Recovery d (buffers a) (lossOffset a))
    (env : LossEnv a d) :
    StreamLoss.Registered.Holds (bytes a s) ((lossBuffers a).code .linuxRV)
      (StreamLost.Linked.text .linuxRV) := by
  refine ⟨env.image.1,?_⟩
  intro i hi
  let code := (lossBuffers a).code .linuxRV
  have protectedCode : Registered.protectedCode (buffers a) .linuxRV code := recov.images.1
  have fit : i < code.size := hi
  have eq : (code.base + BitVec.ofNat 64 i).toNat = code.base.toNat + i :=
    offset_nat protectedCode.1 fit (by decide : 0 < 1)
  apply Eq.trans _ (env.image.2 i hi)
  change bytes a s (code.base.toNat + i) = bytes a a.initial (code.base.toNat + i)
  rw [← eq,h.writes _ (text_at protectedCode i fit)]

theorem Retrying.data (h : Retrying a s r) (e : Loaded l a) (recov : Recovery d (buffers a) (lossOffset a))
    (env : LossEnv a d) (out : Advanced a.input (arena a s))
    (omitted : (phase (bytes a a.initial) (buffers a)).2 = some r) :
    ∃ c, LossData a.input recov (bytes a s) r c := by
  have align : (buffers a).sp.toNat % 16 = 0 := by
    exact e.stackAligned
  have args : StreamLost.requestAt (bytes a s) ((buffers a).arg .linuxRV).toNat = retransmit r := by
    obtain ⟨x,y,z⟩ := h.packet.words e.geometry
    rw [StreamLost.requestAt,x,y,z]
    rfl
  exact recov.admitted a.input e.geometry align (bound_calls e d)
    (wrapper_bytes e h.writes) (h.loss_image recov env) args out omitted

end Quic.StreamAcked.RISCV64
