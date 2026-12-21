import Proofs.QuicOnAckRISCV64Report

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

def visitLog (b : Buffers) (v : Address) (row : Receipt) (q : Request)
    (rs : List Range) (top : Address) :=
  let test := whichLog b v
  if row.space ≠ q.space then test
  else
    let probe := seekLog b v row rs
    if rs.any (·.contains row.number.toNat) then test ++ (probe ++ reportLog b v row top)
    else test ++ probe

theorem visitScope (e : Loaded l a) (data : RowData a.b u v row)
    (ranges : Ranges a.b q u 0 rs) (fit : 16 ≤ a.b.rangeExtent) (top : Address) :
    Scoped .linuxRV a.b (visitLog a.b v row q rs top) := by
  have first := whichScope e data
  have probe := seekScope e data ranges
  unfold visitLog
  dsimp only
  split
  · exact first
  split
  · exact first.append (probe.append (reportScope e data fit top))
  exact first.append probe

theorem visitBound (b : Buffers) (v : Address) (row : Receipt) (q : Request)
    (rs : List Range) (top : Address) :
    (visitLog b v row q rs top).length ≤ 24+12*rs.length := by
  have probe := HistoryProbe.searchBound b row.number.toNat 0 rs
  have tail := reportBound b v row top
  unfold visitLog
  dsimp only
  split
  · simp [whichLog];omega
  split <;> simp only [List.length_append,whichLog,seekLog,numberLog,List.length_cons,List.length_nil] <;> omega

theorem visit (e : Loaded l a) (h : Walking l a q k m u z v n s 180)
    (data : RowData a.b u v row) (ranges : Ranges a.b q u 0 rs) (fit : 16 ≤ a.b.rangeExtent) :
    ∃ t, Path engine .linuxRV a.b (visitLog a.b v row q rs (largest a.b u)) s t ∧
      Walking l a q k m (updateRow u v row q.space rs) (row.apply q.space (largest a.b u) rs z) v n t 266 := by
  obtain ⟨s1,r0,h1,tag⟩ := which e h data
  unfold visitLog updateRow Receipt.apply
  dsimp only
  by_cases diff : row.space ≠ q.space
  · rw [if_pos diff] at h1 ⊢
    have no : row.covered q.space rs = false := by simp [Receipt.covered,diff]
    simp only [no,Bool.false_eq_true,if_false]
    exact ⟨s1,r0,h1⟩
  rw [if_neg diff] at h1 ⊢
  have same : row.space = q.space := Classical.byContradiction diff
  obtain ⟨s2,r1,h2,number,info⟩ := seek e h1 data ranges tag
  have hit : row.covered q.space rs = rs.any (·.contains row.number.toNat) := by
    simp [Receipt.covered,same]
  rw [hit]
  cases found : rs.any (·.contains row.number.toNat) <;> simp only [found,Bool.false_eq_true,if_false,if_true] at h2 ⊢
  · exact ⟨s2,r0.append r1,h2⟩
  obtain ⟨t,r2,done⟩ := report e ⟨h2,number,info⟩ data fit
  exact ⟨t,r0.append (r1.append r2),done⟩

end Quic.OnAck.RISCV64
