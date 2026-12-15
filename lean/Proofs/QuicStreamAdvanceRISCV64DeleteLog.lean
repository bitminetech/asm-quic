import Proofs.QuicStreamAdvanceRISCV64Segment
import Expected.QuicStreamAdvanceRISCV64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveRISCV64Baseline


noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000


variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}


open Quic.RangesRemove.RISCV64 (callTrace_length callTrace_public callSteps)

def DeleteLog (profile : Quic.Put24.Contract.Profile) (p : Buffers) (k count : Nat) (es : List Event) : Prop :=
  ∃ c : R.RunContext,
    c.base = p.rangesPC profile ∧ c.space = listPtr p k ∧ c.indexPtr = slot p 16 ∧
    (R.count c).toNat = count ∧ (R.capacity c).toNat = 6 ∧ (R.index c).toNat = 0 ∧
    es = (R.callTrace c).map (removeEvent (p.rangesPC profile))

variable {p : Buffers} {profile : Quic.Put24.Contract.Profile} {k n : Nat} {xs ys : List Event}

theorem DeleteLog.unique (x : DeleteLog profile p k n xs) (y : DeleteLog profile p k n ys) :
    xs = ys := by
  obtain ⟨u,b,a,c,m,h,i,rfl⟩ := x
  obtain ⟨v,b',a',c',m',h',i',rfl⟩ := y
  have count := BitVec.eq_of_toNat_eq (m.trans m'.symm)
  have cap := BitVec.eq_of_toNat_eq (h.trans h'.symm)
  have idx := BitVec.eq_of_toNat_eq (i.trans i'.symm)
  rw [callTrace_public u v (b.trans b'.symm) (a.trans a'.symm) (c.trans c'.symm) count idx cap]

theorem DeleteLog.bound (x : DeleteLog profile p k n xs) : xs.length ≤ 74 := by
  obtain ⟨u,_,_,_,_,h,_,rfl⟩ := x
  rw [List.length_map]
  rw [callTrace_length,callSteps]
  split <;> first | decide | split <;> omega

end Quic.StreamAdvance.RISCV64
