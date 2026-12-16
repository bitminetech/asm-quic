import Expected.QuicRecordGoneRISCV64Install
import Proofs.QuicRecordGoneRISCV64Create
import Proofs.QuicRecordGoneGeometry

noncomputable section
namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {i : Nat} {d : Children l} {k : Site}

theorem FrameStart.wrapper (h : FrameStart a k s i) (e : Loaded l a) :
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

theorem FrameStart.imageAck (h : FrameStart a .ack s i) (z : AckImage a d) :
    readsImage (mappedRead a.physical s) (d.load .ack).actualEntry
      (RefAcked.Registered.image .linuxRV) := by
  intro j hj
  let r := (ackBuffers (buffers a) d).code .linuxRV
  let pc := (d.load .ack).actualEntry + BitVec.ofNat 64 j
  have area : r.Contains pc :=
    offset_in z.installed.valid
      (show inside r r.base r.size from ⟨Nat.le_refl _,Nat.le_refl _⟩) hj
  have fixed := h.fixed.2 _ (z.protectedCode _ area)
  change mappedRead a.physical s pc = _
  rw [← z.image j hj]
  change _ = mappedRead a.physical a.initial pc
  unfold mappedRead
  rw [fixed]

theorem FrameStart.imageLoss (h : FrameStart a .loss s i) (z : LossImage a d) :
    readsImage (mappedRead a.physical s) (d.load .loss).actualEntry
      (RefLost.Registered.image .linuxRV) := by
  intro j hj
  let r := (lossBuffers (buffers a) d).code .linuxRV
  let pc := (d.load .loss).actualEntry + BitVec.ofNat 64 j
  have area : r.Contains pc :=
    offset_in z.installed.valid
      (show inside r r.base r.size from ⟨Nat.le_refl _,Nat.le_refl _⟩) hj
  have fixed := h.fixed.2 _ (z.protectedCode _ area)
  change mappedRead a.physical s pc = _
  rw [← z.image j hj]
  change _ = mappedRead a.physical a.initial pc
  unfold mappedRead
  rw [fixed]

end Quic.RecordGone.RISCV64