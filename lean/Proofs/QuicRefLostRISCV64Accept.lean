import Expected.QuicRefLostRISCV64StreamEnv
import Proofs.QuicRefLostLossData
import Proofs.QuicRefLostRISCV64Pass
import Proofs.QuicRefLostGeometry

noncomputable section
namespace Quic.RefLost.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




variable {d : Children l} {z : LossLink d}


theorem StreamStart.handoff (h : StreamStart a s) (e : Loaded l a)
    (y : StreamEnv a z) (kind : route (tag a) = .lookup 0) (live : answer a ≠ 0) :
    Handoff z a.input (packet a) (bytes a s) (answer a) y.loan := by
  have bound := bound_calls e d
  have x := h.transfer e kind live
  have align : (buffers a).sp.toNat % 16 = Quic.Put24.Contract.Profile.linuxRV.stack := by
    exact e.stackAligned
  refine ⟨x,e.geometry,x.valid e.geometry bound y.code align,?_⟩
  have im : readsImage (mappedRead a.physical s) (buffers a).entry (image .linuxRV) := by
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
  apply bound.lossLoaded e.geometry im
  · intro v; simp only [bytes,mappedBytesView,if_pos v.isLt,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · exact y.body s h.fixed

end Quic.RefLost.RISCV64
