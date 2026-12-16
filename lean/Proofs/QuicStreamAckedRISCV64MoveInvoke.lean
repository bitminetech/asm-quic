import Proofs.QuicStreamAckedRISCV64Moved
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

variable {b : Bool} {eng : Engines d (buffers a)}

theorem Moving.invoke (h : Moving a b s r) (e : Loaded l a)
    (ins : InsertEnv a d) (env : MoveEnv a eng)
    (v : View (buffers a) (arena a s) (phase (bytes a a.initial) (buffers a)).1) :
    ∃ i es t, MoveRun a eng b s i es t ∧ visibleMotion (publicKey a.input) b es ∧
      Advanced a.input (arena a t) ∧ Moved a b t r := by
  obtain ⟨i,ci⟩ := (h.transfer e eng v).input
  have ready := h.ready e ins env ci
  obtain ⟨es,t,done⟩ := StreamAdvance.RISCV64.total ready
  obtain ⟨run,trace,result⟩ := h.motion e ci ready done
  exact ⟨i,es,t,run,trace,result,h.back e done (h.keep e done)⟩

end Quic.StreamAcked.RISCV64
