import Proofs.QuicDiscardSpaceChildFrame
import Proofs.QuicDiscardSpaceRISCV64RecordGround
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



open Quic.StreamDrop (readLE_agree)
theorem MemoryFrame.childStack {m n : Bytes} (h : MemoryFrame (childWrite .linuxRV p) m n)
    (geo : Geometry .linuxRV p) {d : Nat} (fit : d+8 ≤ 128) :
    wordAt n (slot p d) = wordAt m (slot p d) := by
  apply congrArg (BitVec.ofNat 64)
  apply readLE_agree
  intro j hj
  have endFit := (stackFit geo fit).2.2
  have nat : (slot p d+BitVec.ofNat 64 j).toNat = (slot p d).toNat+j := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [← nat]
  exact h _ (child_protect geo (i := d) fit (geo.stack_read (stackFit geo fit).1) hj)

theorem Spills.child {m t : Bytes} (h : Spills p s m) (g : Geometry .linuxRV p)
    (w : MemoryFrame (childWrite .linuxRV p) m t) : Spills p s t := by
  exact ⟨(w.childStack g (d := 0) (by decide)).trans h.saved1,
    (w.childStack g (d := 8) (by decide)).trans h.saved8,
    (w.childStack g (d := 16) (by decide)).trans h.saved9,
    (w.childStack g (d := 24) (by decide)).trans h.saved18,
    (w.childStack g (d := 32) (by decide)).trans h.saved19,
    (w.childStack g (d := 40) (by decide)).trans h.saved20,
    (w.childStack g (d := 48) (by decide)).trans h.saved21,
    (w.childStack g (d := 56) (by decide)).trans h.saved22,
    (w.childStack g (d := 64) (by decide)).trans h.saved23,
    (w.childStack g (d := 72) (by decide)).trans h.saved24,
    (w.childStack g (d := 80) (by decide)).trans h.saved25,
    (w.childStack g (d := 88) (by decide)).trans h.saved26,
    (w.childStack g (d := 96) (by decide)).trans h.saved27⟩


end Quic.DiscardSpace.Machine.RISCV64
