import Proofs.QuicStreamAckedRISCV64Extra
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

theorem Packed.stateWrite {m u : Bytes} {r : Interval} {v : Address}
    (h : Packed p m r v) (g : Geometry .linuxRV p) (w : MemoryFrame p.ram.Contains m u) :
    Packed p u r v := by
  have same (i : Nat) (fit : i+8 ≤ 112) : wordAt u (slot p i) = wordAt m (slot p i) := w.stack g fit
  exact ⟨(same 80 (by decide)).trans h.start,(same 88 (by decide)).trans h.stop,
    (same 96 (by decide)).trans h.last⟩

theorem wrapper_bytes (e : Loaded l a)
    {m : Bytes} (w : MemoryFrame (mutable .linuxRV (buffers a)) (bytes a a.initial) m) :
    ∀ i (hi : i < (image .linuxRV).length),
      m ((buffers a).entry.toNat + i) = (image .linuxRV)[i] := by
  intro i hi
  have g := e.geometry
  let p := buffers a
  let v := p.entry + BitVec.ofNat 64 i
  have fit : i + 1 ≤ (p.code .linuxRV).size := hi
  have eq : v.toNat = p.entry.toNat + i := offset_nat g.codeValid fit (by decide : 0 < 1)
  have area : (p.code .linuxRV).Contains v := by
    change p.entry.toNat ≤ v.toNat ∧ v.toNat < p.entry.toNat + (image .linuxRV).length
    omega
  have orig : readsImage (mappedRead a.physical a.initial) p.entry (image .linuxRV) := by
    rw [show p.entry = l.actualEntry from buffer_entry e];exact e.wrapperCode
  have byte := orig i hi
  change m (p.entry.toNat + i) = _
  rw [← eq,w _ (g.protect_code area)]
  unfold bytes mappedBytesView
  rw [if_pos v.isLt,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  exact UInt8.toBitVec_inj.mp byte

end Quic.StreamAcked.RISCV64
