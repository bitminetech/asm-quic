import Expected.QuicRefAckedRISCV64FindEnv
import Proofs.QuicRefAckedIsolation
import Proofs.QuicRefAckedRISCV64Match
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




variable {d : Children l}

theorem FindStart.linked (h : FindStart a s) (e : Loaded l a) :
    RefStream.Registered.Linked .linuxRV (d.load .find) (mappedRead a.physical s) := by
  apply (bound_calls e d).find_linked e.geometry
  let p := buffers a
  have orig : readsImage (mappedRead a.physical a.initial) p.entry (image .linuxRV) := by
    rw [show p.entry = l.actualEntry from buffer_entry e];exact e.wrapperCode
  intro i hi
  let v := p.entry + BitVec.ofNat 64 i
  have fit : i + 1 ≤ (p.code .linuxRV).size := hi
  have area : (p.code .linuxRV).Contains v :=
    offset_in e.geometry.codeValid
      (show inside (p.code .linuxRV) p.entry (image .linuxRV).length from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi
  have fixed := h.fixed.2 _ (e.codeProtected _ area)
  change mappedRead a.physical s v = _
  rw [← orig i hi]
  change _ = mappedRead a.physical a.initial v
  unfold mappedRead
  rw [fixed]

theorem find_aligned (e : Loaded l a) :
    (childEntry (buffers a) .find).toNat % 4 = 0 := by
  have al := e.codeAligned
  change ((buffers a).entry + 464#64).toNat % 4 = 0
  rw [buffer_entry e,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

end Quic.RefAcked.RISCV64
