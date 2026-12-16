import Proofs.QuicPersistentCongestionRISCV64Equal
import Expected.QuicDetectLossRISCV64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64PCPath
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


variable {d : Children l} {off : Nat}

theorem PCStart.wrapper (h : PCStart a s) (e : Loaded l a) :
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

theorem PCStart.span_ptr (h : PCStart a s) :
    HasWord s 11 (stackArg (buffers a) .linuxRV (spanOff .linuxRV)) := h.arg

theorem PCStart.linked (h : PCStart a s) (e : Loaded l a) :
    PersistentCongestion.Linked.CallerImage (d.load .persistent)
      (fun v => (mappedBytes (mapping a s) v 1).truncate 8) (connection a) := by
  have link := (bound_calls e d).persistent_linked e.geometry (h.wrapper e) (a.input.connArea e.geometry)
  refine ⟨link.1,link.2.1,link.2.2.1,link.2.2.2.1,link.2.2.2.2.1,?_⟩
  intro i hi
  rw [← link.2.2.2.2.2 i hi]
  simp [mapping,mappedBytes]

theorem pc_return (l : Load .linuxRV) :
    PersistentCongestion.Linked.returnPC l = continuation l := by
  rfl

end Quic.DetectLoss.Machine.RISCV64
