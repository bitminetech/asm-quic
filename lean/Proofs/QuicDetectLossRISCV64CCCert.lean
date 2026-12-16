import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64CCCode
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

def ccLocation (v : Address) : Prop :=
  v = CCLost.recoveryOffset ∨ v = CCLost.windowOffset ∨ v = CCLost.thresholdOffset

theorem cc_write_scope (e : Loaded l a) (v : Address) (ok : ccLocation v) :
    canWrite (buffers a) (connection a + v) 8 := by
  have fit (i : Nat) (room : i+8 ≤ 2520) (al : i%8 = 0) :
      canWrite (buffers a) (connection a + BitVec.ofNat 64 i) 8 := by
    have f := a.input.connField i room al
    exact ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  rcases ok with rfl|rfl|rfl
  · exact fit 2248 (by decide) (by decide)
  · exact fit 2232 (by decide) (by decide)
  · exact fit 2240 (by decide) (by decide)

theorem cc_distinct (e : Loaded l a) (v w : Address) (hv : ccLocation v) (hw : ccLocation w)
    (diff : v ≠ w) :
    CCLost.Apart (a.physical (connection a+v)) 8 (a.physical (connection a+w)) 8 := by
  intro i hi j hj eq
  have one := cc_write_scope e v hv
  have two := cc_write_scope e w hw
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

theorem cc_extend (h : CCStart a s) (fr : ResidentFrame a.footprint s t) : CallFrame a t := by
  refine ⟨fun r out => (h.fixed.1 r out).trans (fr.1 r ?_),(fun j hj => (h.fixed.2 j hj).trans (fr.2 j hj)),h.fixed.retains.trans fr.retains⟩
  intro hit
  apply out
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold volatileReg <;> decide

theorem cc_aligned (e : Loaded l a) :
    (childEntry (buffers a) .congestion).toNat % 4 = 0 := by
  have al := e.codeAligned
  change ((buffers a).entry + BitVec.ofNat 64 672).toNat % 4 = 0
  rw [buffer_entry e,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

end Quic.DetectLoss.Machine.RISCV64
