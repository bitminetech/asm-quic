import Proofs.QuicDetectLossLookupAreas
import Expected.QuicDetectLossRISCV64RecordRaw
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64Lookup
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

theorem RecordStart.wrapper (h : RecordStart a s i) (e : Loaded l a) :
    readsImage (mappedRead a.physical s) (buffers a).entry (fetchImage .linuxRV) := by
  let p := buffers a
  have orig : readsImage (mappedRead a.physical a.initial) p.entry (fetchImage .linuxRV) := by
    rw [show p.entry = l.actualEntry from buffer_entry e];exact e.wrapperCode
  intro i hi
  let v := p.entry + BitVec.ofNat 64 i
  have fit : i + 1 ≤ (p.code .linuxRV).size := hi
  have area : (p.code .linuxRV).Contains v :=
    offset_in e.geometry.codeValid
      (show inside (p.code .linuxRV) p.entry (fetchImage .linuxRV).length from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi
  have fixed := h.fixed.2 _ (e.codeProtected _ area)
  change mappedRead a.physical s v = _
  rw [← orig i hi]
  change _ = mappedRead a.physical a.initial v
  unfold mappedRead
  rw [fixed]

theorem RecordStart.linked (h : RecordStart a s i) (e : Loaded l a) :
    RecordAt.Registered.LinkedCall .linuxRV (d.load .record) (mappedRead a.physical s) :=
  (bound_calls e d).record_linked e.geometry (h.wrapper e)

theorem RecordStart.window (h : RecordStart a s i) (e : Loaded l a) :
    let region := Region.mk (d.load .record).actualCall (RecordAt.Registered.callExtent .linuxRV)
    region.Valid ∧ (Region.mk ((buffers a).lookupOut .linuxRV) 8).Disjoint region :=
  (bound_calls e d).lookup_call e.geometry (h.wrapper e)

theorem record_aligned (e : Loaded l a) :
    (childEntry (buffers a) .record).toNat % 4 = 0 := by
  have al := e.codeAligned
  change ((buffers a).entry + BitVec.ofNat 64 (2^64-2400)).toNat % 4 = 0
  rw [buffer_entry e,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem RecordStart.input_ptr (h : RecordStart a s i) :
    HasWord s 11 ((buffers a).work .linuxRV) := by
  rw [work_base];exact h.arg

theorem RecordStart.output_ptr (h : RecordStart a s i) :
    HasWord s 12 ((buffers a).lookupOut .linuxRV) := by
  rw [Buffers.lookupOut,work_output];exact h.out

end Quic.DetectLoss.Machine.RISCV64
