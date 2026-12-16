import Proofs.QuicDetectLossSeparate
import Proofs.QuicDetectLossRetireLink
import Proofs.QuicDetectLossRetireInput
import Expected.QuicDetectLossRISCV64RetireEnv
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64RetireExecute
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


variable {i off : Nat} {item : Expected.Slot}


variable {d : Children l}

variable {b len : Nat}

theorem Spills.childWrite {m t : Bytes} (h : Spills p s m) (g : Geometry .linuxRV p)
    (loan : Loan .linuxRV p b len)
    (w : MemoryFrame (nestedMutable .linuxRV p b) m t) :
    Spills p s t ∧ ∀ i : Nat, i+8 ≤ 192 → wordAt t (slot p i) = wordAt m (slot p i) := by
  have keep {i : Nat} (fit : i+8 ≤ 192) :
      wordAt t (slot p i) = wordAt m (slot p i) := by
    apply congrArg (BitVec.ofNat 64)
    apply StreamDrop.readLE_agree
    intro j hj
    have area := g.stack_read (stackFit g fit).1
    have endFit := (stackFit g fit).2.2
    have nat : (slot p i+BitVec.ofNat 64 j).toNat = (slot p i).toNat+j := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [← nat]
    exact w _ (g.slot_clear loan (i := i) area fit hj)
  refine ⟨?_,fun _ hi => keep hi⟩
  exact ⟨(keep (i := 0) (by decide)).trans h.saved1,
    (keep (i := 8) (by decide)).trans h.saved8,
    (keep (i := 16) (by decide)).trans h.saved9,
    (keep (i := 24) (by decide)).trans h.saved18,
    (keep (i := 32) (by decide)).trans h.saved19,
    (keep (i := 40) (by decide)).trans h.saved20,
    (keep (i := 48) (by decide)).trans h.saved21,
    (keep (i := 56) (by decide)).trans h.saved22,
    (keep (i := 64) (by decide)).trans h.saved23,
    (keep (i := 72) (by decide)).trans h.saved24,
    (keep (i := 80) (by decide)).trans h.saved25,
    (keep (i := 88) (by decide)).trans h.saved26,
    (keep (i := 96) (by decide)).trans h.saved27⟩

end Quic.DetectLoss.Machine.RISCV64
