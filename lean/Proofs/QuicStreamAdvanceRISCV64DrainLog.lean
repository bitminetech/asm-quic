import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64Pop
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
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : RAMMachine} {m : Bytes} {i : Nat}

def DrainLog (pr : Quic.Put24.Contract.Profile) (p : Buffers) (k : Nat) :
    List Interval → Address → List Event → Prop
  | [], _, es => es = countTrace p k
  | r :: rs, f, es =>
    if f.toNat < r.start.toNat then es = countTrace p k ++ gapTrace p k
    else ∃ call tail, DeleteLog pr p k (rs.length+1) call ∧
      DrainLog pr p k rs (if f ≤ r.stop then r.stop else f) tail ∧
      es = countTrace p k ++ (gapTrace p k ++ (popTrace p k f r.stop call ++ tail))

variable {pr : Quic.Put24.Contract.Profile} {k : Nat} {f : Address}
    {rs : List Interval} {es ys : List Event}

theorem DrainLog.unique (a : DrainLog pr p k rs f es) (b : DrainLog pr p k rs f ys) :
    es = ys := by
  induction rs generalizing f es ys with
  | nil =>
    rw [DrainLog] at a b
    exact a.trans b.symm
  | cons r rs ih =>
    rw [DrainLog] at a b
    by_cases h : f.toNat < r.start.toNat
    · rw [if_pos h] at a b
      exact a.trans b.symm
    rw [if_neg h] at a b
    obtain ⟨c,t,hc,ht,rfl⟩ := a
    obtain ⟨c',t',hc',ht',rfl⟩ := b
    rw [hc.unique hc',ih ht ht']

theorem DrainLog.bound (a : DrainLog pr p k rs f es) : es.length ≤ 8 + 100 * rs.length := by
  induction rs generalizing f es with
  | nil =>
    rw [DrainLog] at a
    rw [a];simp [countTrace]
  | cons r rs ih =>
    rw [DrainLog] at a
    split at a
    · rw [a];simp [countTrace,gapTrace] <;> omega
    obtain ⟨c,t,hc,ht,rfl⟩ := a
    have tail := ih ht
    have head := popTraceBound p k f r.stop hc.bound
    simp only [List.length_append,List.length_cons]
    have cLen : (countTrace p k).length ≤ 4 := by simp [countTrace]
    have gLen : (gapTrace p k).length ≤ 5 := by simp [gapTrace]
    omega

end Quic.StreamAdvance.RISCV64
