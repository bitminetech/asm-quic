import Proofs.QuicDetectLossSpaceLink
import Expected.QuicDetectLossRISCV64SpaceRaw
import Proofs.QuicDetectLossRISCV64SpaceStart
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
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

variable {d : Children l}

theorem SpaceStart.index (h : SpaceStart a s) (e : Loaded l a) :
    mappedBytes (mapping a s) ((buffers a).arg .linuxRV) 8 = space a := by
  have rd : wordAt (bytes a s) ((buffers a).arg .linuxRV) = space a :=
    by rw [local_arg];exact h.indexWord
  rw [← rd]
  apply BitVec.eq_of_toNat_eq
  rw [mapped_readLE a s _ 8 e.geometry.arg_valid]
  exact (Nat.mod_eq_of_lt (StreamDropRx.readLE_bound _ _ 8)).symm

theorem SpaceStart.linked (h : SpaceStart a s) (e : Loaded l a) :
    Space.Registered.LinkedCall .linuxRV (d.load .space) (mappedRead a.physical s)
      (fun v n => ∀ i < n, (mapping a s).executable (v + BitVec.ofNat 64 i)) ((buffers a).output .linuxRV) := by
  have im : readsImage (mappedRead a.physical s) (buffers a).entry (fetchImage .linuxRV) := by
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
  apply (bound_calls e d).space_linked e.geometry im
  exact fun _ _ => trivial

theorem space_aligned (e : Loaded l a) :
    (childEntry (buffers a) .space).toNat % 4 = 0 := by
  have al := e.codeAligned
  change ((buffers a).entry + BitVec.ofNat 64 (2^64-4272)).toNat % 4 = 0
  rw [buffer_entry e,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

end Quic.DetectLoss.Machine.RISCV64
