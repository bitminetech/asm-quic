import Proofs.QuicPersistentCongestionRISCV64Equal
import Expected.QuicDetectLossRISCV64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64PCCode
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

open Quic.RISCV64.WordRAM

theorem pc_write_scope (e : Loaded l a) (v : Address) (ok : PersistentCongestion.RISCV64.WriteField v) :
    canWrite (buffers a) (connection a + v) 8 := by
  have fit (i : Nat) (room : i+8 ≤ 2520) (al : i%8 = 0) :
      canWrite (buffers a) (connection a + BitVec.ofNat 64 i) 8 := by
    have f := a.input.connField i room al
    exact ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  rcases ok with rfl|rfl|rfl
  · exact fit 2232 (by decide) (by decide)
  · exact fit 2248 (by decide) (by decide)
  · exact fit 2264 (by decide) (by decide)

theorem pc_distinct (e : Loaded l a) (v w : Address) (hv : PersistentCongestion.RISCV64.WriteField v) (hw : PersistentCongestion.RISCV64.WriteField w)
    (diff : v ≠ w) :
    CCLost.Apart (a.physical (connection a+v)) 8 (a.physical (connection a+w)) 8 := by
  intro i hi j hj eq
  have one := pc_write_scope e v hv
  have two := pc_write_scope e w hw
  rw [← e.writeLinear _ _ one i hi,← e.writeLinear _ _ two j hj] at eq
  have pos := e.writeInjective _ _ _ one i hi eq
  rw [BitVec.add_assoc,BitVec.add_assoc] at pos
  have offsets : v + BitVec.ofNat 64 i = w + BitVec.ofNat 64 j := by bv_omega
  have lo : v.toNat % 8 = 0 ∧ v.toNat+8 ≤ 2^64 := by rcases hv with rfl|rfl|rfl <;> decide
  have hi' : w.toNat % 8 = 0 ∧ w.toNat+8 ≤ 2^64 := by rcases hw with rfl|rfl|rfl <;> decide
  apply diff
  apply BitVec.eq_of_toNat_eq
  have same := congrArg BitVec.toNat offsets
  rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at same
  omega

theorem pc_aligned (e : Loaded l a) :
    (childEntry (buffers a) .persistent).toNat % 4 = 0 := by
  have al := e.codeAligned
  change ((buffers a).entry + BitVec.ofNat 64 1648).toNat % 4 = 0
  rw [buffer_entry e,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem pc_fetch_room {i : Nat} (member : i ∈ PersistentCongestion.RISCV64.offsets) :
    i % 2 = 0 ∧ i+4 ≤ 132 :=
  (by decide +kernel : ∀ j ∈ PersistentCongestion.RISCV64.offsets, j % 2 = 0 ∧ j+4 ≤ 132) i member

theorem pc_fetch_scope (e : Loaded l a) (z : PCEnv a d)
    {i : Nat} (member : i ∈ PersistentCongestion.RISCV64.offsets) :
    let v := childEntry (buffers a) .persistent + BitVec.ofNat 64 i
    let scope := pcScope a (d.load .persistent)
    scope v 4 (.InstructionFetch ()) ∧ scope v 2 (.InstructionFetch ()) ∧
      scope (v + 2) 2 (.InstructionFetch ()) := by
  rw [← destination (bound_calls e d)]
  have fit := (pc_fetch_room member).2
  refine ⟨.inr ⟨rfl,inside_offset z.installed.valid fit (by decide)⟩,
    .inr ⟨rfl,inside_offset z.installed.valid (d := i) (by change i+2 ≤ 132; omega) (by decide)⟩,
    .inr ⟨rfl,?_⟩⟩
  rw [BitVec.add_assoc,show (2 : Address) = BitVec.ofNat 64 2 by rfl,← BitVec.ofNat_add]
  exact inside_offset z.installed.valid (by change i+2+2 ≤ 132;omega) (by decide)


theorem pc_reads (e : Loaded l a) (v : Address)
    (member : PersistentCongestion.RISCV64.ReadField (connection a) (pcSpan a) v) :
    canRead (buffers a) v 8 := by
  have fit (i : Nat) (room : i+8 ≤ 2520) (al : i%8 = 0) :
      canRead (buffers a) (connection a + BitVec.ofNat 64 i) 8 := by
    have f := a.input.connField i room al
    exact ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  rcases member with rfl|rfl|rfl|rfl|rfl
  · exact (stackScope e 176 (by decide) (by decide)).1
  · exact fit 2280 (by decide) (by decide)
  · exact fit 2272 (by decide) (by decide)
  · exact fit 2096 (by decide) (by decide)
  · exact fit 2256 (by decide) (by decide)

end Quic.DetectLoss.Machine.RISCV64
