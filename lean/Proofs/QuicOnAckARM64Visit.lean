import Proofs.QuicOnAckARM64Report

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def visitLog (p : Profile) (b : Buffers) (v : Address) (row : Receipt) (q : Request)
    (rs : List Range) (top : Address) :=
  let test := whichLog b v
  if row.space ≠ q.space then test
  else
    let probe := seekLog b v row rs
    if rs.any (·.contains row.number.toNat) then test ++ (probe ++ reportLog p b v row top)
    else test ++ probe

theorem visitScope (e : Loaded l a) (data : RowData a.b u v row)
    (ranges : Ranges a.b q u 0 rs) (fit : 16 ≤ a.b.rangeExtent) (top : Address) :
    Scoped os.profile a.b (visitLog os.profile a.b v row q rs top) := by
  have first := whichScope e data
  have probe := seekScope e data ranges
  unfold visitLog
  dsimp only
  split
  · exact first
  split
  · exact first.append (probe.append (reportScope e data fit top))
  exact first.append probe

theorem visitBound (p : Profile) (b : Buffers) (v : Address) (row : Receipt) (q : Request)
    (rs : List Range) (top : Address) :
    (visitLog p b v row q rs top).length ≤ 24+12*rs.length := by
  have probe := HistoryProbe.searchBound b row.number.toNat 0 rs
  have tail := reportBound p b v row top
  unfold visitLog
  dsimp only
  split
  · simp [whichLog];omega
  split <;> simp only [List.length_append,whichLog,seekLog,numberLog,List.length_cons,List.length_nil] <;> omega

theorem visit (e : Loaded l a) (h : Walking a q k m u z v n s 200)
    (data : RowData a.b u v row) (ranges : Ranges a.b q u 0 rs) (fit : 16 ≤ a.b.rangeExtent) :
    ∃ t, Path engine os.profile a.b (visitLog os.profile a.b v row q rs (largest a.b u)) s t ∧
      Walking a q k m (updateRow u v row q.space rs) (row.apply q.space (largest a.b u) rs z) v n t 308 := by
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

end Quic.OnAck.ARM64
