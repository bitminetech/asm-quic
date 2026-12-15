import Proofs.QuicStreamAckedRISCV64Args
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

theorem arg_eq (p : Buffers) : p.arg .linuxRV = slot p 80 := by
  rfl

theorem packet_read (_g : Geometry .linuxRV p) (m : Bytes) (d : Nat) (_fit : d+8 ≤ 112) :
    readWord m (slot p d).toNat = wordAt m (slot p d) := by
  have repr (v : Address) : BitVec.ofNat 64 v.toNat = v := by simp
  rw [wordAt, ← StreamAdvance.wordNat,repr]

theorem packet_offset (g : Geometry .linuxRV p) {d : Nat} (fit : d+8 ≤ 32) :
    (p.arg .linuxRV).toNat + d = (slot p (80+d)).toNat := by
  have f : (frame p).toNat + 112 ≤ 2^64 := by
    have valid := g.frame_valid
    change (p.frameBase .linuxRV).toNat + ownSize .linuxRV ≤ 2^64 at valid
    exact valid
  rw [arg_eq]
  simp only [slot,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Packed.words (g : Geometry .linuxRV p) {m : Bytes} {r : Interval} {c : Address}
    (h : Packed p m r c) :
    let b := (p.arg .linuxRV).toNat
    readWord m b = r.start ∧ readWord m (b+8) = r.stop ∧ readWord m (b+16) = c := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have eq := packet_offset g (d := 0) (by decide)
    rw [Nat.add_zero] at eq
    rw [eq,packet_read g _ _ (by decide)]; exact h.start
  · rw [packet_offset g (by decide),packet_read g _ _ (by decide)]; exact h.stop
  · rw [packet_offset g (by decide),packet_read g _ _ (by decide)]; exact h.last

theorem Packed.request (g : Geometry .linuxRV p) {m : Bytes} {r : Interval}
    (h : Packed p m r 6) :
    RangesAdd.requestAt m (p.arg .linuxRV).toNat = ⟨r,6⟩ := by
  obtain ⟨eq1,eq2,eq3⟩ := h.words g
  rw [RangesAdd.requestAt,eq1,eq2,eq3]
  rfl

theorem Saved.word (g : Geometry .linuxRV p) {m : Bytes} {v : Address}
    (h : Saved p s v m) :
    readWord m (p.offsetPtr .linuxRV).toNat = v := by
  have eq : (p.offsetPtr .linuxRV) = slot p 104 := by
    unfold Buffers.offsetPtr
    rw [arg_eq]
    unfold slot; rw [BitVec.add_assoc]
    rfl
  rw [eq,packet_read g _ _ (by decide)]
  exact h.offset

end Quic.StreamAcked.RISCV64
