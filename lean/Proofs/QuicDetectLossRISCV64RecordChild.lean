import Proofs.QuicRecordAtRVBaseline
import Proofs.QuicDetectLossLookupAreas
import Expected.QuicDetectLossRISCV64RecordRaw
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64RecordAdmit
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {i : Nat} {item : Expected.Slot}

variable {es : List RecordAt.Registered.TraceEvent}

theorem RecordRun.raw (h : RecordRun a l s es t) : recordRaw s t := by
  obtain ⟨c,_,_,_,_,run⟩ := h
  exact run.2.1

theorem recordRaw_unique {u : RAMMachine} (left : recordRaw s t) (right : recordRaw s u) :
    t = u := by
  unfold recordRaw at left right
  have same := left.symm.trans right
  cases same
  rfl

theorem RecordStart.total (h : RecordStart a s i) (e : Loaded l a) (z : RecordEnv a d)
    (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item) :
    ∃ es t, RecordRun a (d.load .record) s es t := by
  obtain ⟨c,call,map,sp,entry⟩ := h.admit e z valid atSlot
  obtain ⟨t,run⟩ := RecordAt.RISCV64.linux_equal.terminationAndBounds.1
    (d.load .record) (recordState c s) entry
  exact ⟨_,t.machine,c,call.trans (h.call_eq e d),map,sp,entry,rfl,run.2⟩

theorem Scratch.recordAdvance (h : Scratch s) {pc : Address} {r : Register} {v : RegisterType r} :
    Scratch (RecordAt.RISCV64.advance s pc r v) :=
  ((h.putReg _ _).putReg _ _).putReg _ _

theorem Scratch.recordCall {c : RecordAt.RISCV64.CallState} (h : Scratch c.entry) :
    Scratch (RecordAt.RISCV64.call15 c) := by
  have done : Scratch (RecordAt.RISCV64.call12 c) :=
    h.recordAdvance.recordAdvance.recordAdvance.recordAdvance.recordAdvance.recordAdvance.recordAdvance.recordAdvance.recordAdvance.recordAdvance.recordAdvance.recordAdvance
  have patch : Scratch (Quic.RISCV64.WordRAM.patchWord (RecordAt.RISCV64.call12 c) c.physical
      (RecordAt.RISCV64.value c)) := done
  have store : Scratch (RecordAt.RISCV64.call13 c) := (patch.putReg _ _).putReg _ _
  have status : Scratch (RecordAt.RISCV64.call14 c) := store.recordAdvance
  exact ((status.putReg _ _).putReg _ _).putReg _ _

end Quic.DetectLoss.Machine.RISCV64
