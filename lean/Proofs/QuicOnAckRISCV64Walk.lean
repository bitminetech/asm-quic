import Proofs.QuicOnAckRISCV64Visit
import Proofs.QuicOnAckFixedRanges

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def walkLog (b : Buffers) (q : Request) (rs : List Range) (top : Address) :
    Address → List Receipt → List Event
  | _, [] => rowCountLog b
  | v, row::rows =>
    rowCountLog b ++ (visitLog b v row q rs top ++
      (nextRowLog b ++ walkLog b q rs top (v+24) rows))

theorem walkBound (b : Buffers) (q : Request) (rs : List Range) (top : Address)
    (v : Address) (rows : List Receipt) :
    (walkLog b q rs top v rows).length ≤ 2 + rows.length * (29+12*rs.length) := by
  induction rows generalizing v with
  | nil => simp [walkLog,rowCountLog]
  | cons row rows ih =>
    have bound := ih (v+24)
    have step := visitBound b v row q rs top
    rw [walkLog,List.length_cons,Nat.succ_mul]
    simp only [List.length_append,rowCountLog,nextRowLog,List.length_cons,List.length_nil] at *
    omega

theorem walk (e : Loaded l a) {rows : List Receipt} (h : Walking l a q k m u z v n s 176)
    (data : Rows a.b u v rows) (count : n.toNat = rows.length)
    (ranges : Ranges a.b q u 0 rs) (fit : 16 ≤ a.b.rangeExtent) :
    let log := walkLog a.b q rs (largest a.b u) v rows
    let mem := markRows q.space rs u v rows
    let result := scanReceipts q.space (largest a.b u) rs rows z
    Scoped .linuxRV a.b log ∧ Ranges a.b q mem 0 rs ∧ largest a.b mem = largest a.b u ∧
    ∃ t, Path engine .linuxRV a.b log s t ∧ Sweep l a q k m mem result t 272 := by
  dsimp only
  induction rows generalizing s v u z n with
  | nil =>
    have empty : n = 0 := BitVec.eq_of_toNat_eq count
    obtain ⟨t,run,done⟩ := rowCount e h
    rw [if_pos empty] at done
    exact ⟨rowCountScope e,ranges,rfl,t,run,done.sweep⟩
  | cons row rows ih =>
    cases data with
    | cons head step tail =>
      rw [List.length_cons] at count
      have ne : n ≠ 0 := by
        intro eq
        rw [eq] at count
        change 0 = _ at count
        omega
      have left : (n-1).toNat = rows.length := by
        have := n.isLt
        rw [BitVec.toNat_sub]
        change (2^64-1+n.toNat)%2^64 = _
        omega
      obtain ⟨s1,r0,h1⟩ := rowCount e h
      rw [if_neg ne] at h1
      obtain ⟨s2,r1,h2⟩ := visit e h1 head ranges fit
      obtain ⟨s3,r2,h3⟩ := nextRow e h2
      obtain ⟨next,top⟩ := afterVisit e.geometry head ranges fit
      have remaining := Rows.afterRow e.geometry head step tail q.space rs
      have loop := ih h3 remaining left next
      rw [top] at loop
      obtain ⟨scope,fixed,eq,t,r3,done⟩ := loop
      rw [walkLog,markRows]
      have valid := visitScope e head ranges fit (largest a.b u)
      exact ⟨(rowCountScope e).append (valid.append ((nextRowScope e).append scope)),
        fixed,eq,t,r0.append (r1.append (r2.append r3)),done⟩

end Quic.OnAck.RISCV64
