import Proofs.QuicStreamAdvanceRISCV64Prologue
import Expected.QuicStreamAdvanceRISCV64Checked
import Proofs.QuicStreamAdvanceRISCV64Permission
import Expected.QuicStreamAdvanceRISCV64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveRISCV64Baseline


noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000


variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}


variable {t u : RAMMachine} {xs ys : List Event}

theorem Checked.full (srv : Services a d) (e : Loaded l a) (check : Checked a d xs s t) :
    FullSteps (buffers a).entry ((buffers a).rangesPC .linuxRV) (buffers a).heapEntry xs s t := by
  induction check with
  | straight path _ => exact path.full
  | release c extent map protect state request entry path back => exact (embed_callee path).full
  | remove q entry path _ back =>
    rw [← (remove_pos e srv).2.1]
    exact removeFull path
  | append _ _ ih jh => exact ih.append jh

structure Segment (a : Invocation) (d : Load .linuxRV) (xs : List Event) (s t : RAMMachine) : Prop where
  scratch : Scratch s → Scratch t
  checked : Checked a d xs s t
  allowed : ∀ ev ∈ xs, eventAllowed .linuxRV (buffers a) ev

theorem Segment.append (x : Segment a d xs s t) (y : Segment a d ys t u) :
    Segment a d (xs ++ ys) s u :=
  ⟨fun initial => y.scratch (x.scratch initial),x.checked.append y.checked,fun ev h => (List.mem_append.mp h).elim
    (x.allowed ev) (y.allowed ev)⟩

theorem Segment.straight (path : Tracked (buffers a).entry (buffers a).heapEntry xs s t)
    (bounds : ∀ ev ∈ xs, ((buffers a).code .linuxRV).Contains ev.pc ∧
      eventAllowed .linuxRV (buffers a) ev) : Segment a d xs s t :=
  ⟨fun avail r hr => path.present r (avail r hr),
    .straight path.steps (fun ev h => (bounds ev h).1),fun ev h => (bounds ev h).2⟩

end Quic.StreamAdvance.RISCV64
