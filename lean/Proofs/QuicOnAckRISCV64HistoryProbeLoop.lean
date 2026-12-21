import Proofs.QuicOnAckRISCV64HistoryProbeBounds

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

namespace HistoryProbe

variable {v : Held} {i : Nat} {row : Range}

def searchLog (b : Buffers) (n : Nat) : Nat → List Range → List Event
  | _, [] => guardLog b
  | i, row::rs =>
    let first := (guardLog b ++ readPairLog b i) ++ belowLog b
    if n < row.smallest then first ++ searchLog b n (i+1) rs
    else if row.largest < n then (first ++ aboveLog b i) ++ searchLog b n (i+1) rs
    else first ++ aboveLog b i

theorem searchBound (b : Buffers) (n i : Nat) (rs : List Range) :
    (searchLog b n i rs).length ≤ 12*rs.length+2 := by
  induction rs generalizing i with
  | nil => simp [searchLog,guardLog]
  | cons row rs ih =>
    have bound := ih (i+1)
    rw [searchLog]
    split
    · simp only [List.length_append,guardLog,readPairLog,belowLog,List.length_cons,List.length_nil]
      omega
    split <;> simp only [List.length_append,guardLog,readPairLog,belowLog,aboveLog,List.length_cons,List.length_nil] <;> omega

theorem searchScope (e : Loaded l a) (n : Nat) {rs : List Range} (ranges : Ranges a.b q m i rs) :
    Scoped .linuxRV a.b (searchLog a.b n i rs) := by
  induction ranges with
  | nil _ => exact guardScope e
  | cons data _ ih =>
    have first := ((guardScope e).append (readPairScope e data)).append (belowScope e)
    rw [searchLog]
    split
    · exact first.append ih
    split
    · exact (first.append (aboveScope e data)).append ih
    exact first.append (aboveScope e data)

theorem search (e : Loaded l a) {rs : List Range} (ranges : Ranges a.b q m i rs)
    (h : Cursor l a q m v s 198 i) :
    ∃ t j, Path engine .linuxRV a.b (searchLog a.b v.pn.toNat i rs) s t ∧
      Cursor l a q m v t (if rs.any (·.contains v.pn.toNat) then 226 else 266) j := by
  induction ranges generalizing s with
  | nil last =>
    obtain ⟨t,path,done⟩ := guardIndex e h (Nat.le_of_eq last)
    rw [if_pos (Nat.le_of_eq last.symm)] at done
    exact ⟨t,_,path,done⟩
  | @cons i row rs data rest ih =>
    have lt : i < q.count.toNat := by have := rest.count;omega
    obtain ⟨u1,r0,h1⟩ := guardIndex e h (Nat.le_of_lt lt)
    rw [if_neg (Nat.not_le_of_lt lt)] at h1
    obtain ⟨u2,r1,h2,upper,lower⟩ := readPair e h1 data
    obtain ⟨u3,r2,h3,high⟩ := below e h2 data lower upper
    have first := (r0.append r1).append r2
    rw [searchLog,List.any_cons]
    by_cases low : v.pn.toNat < row.smallest
    · rw [if_pos low] at h3 ⊢
      have no : row.contains v.pn.toNat = false := by
        simp [Range.contains,Nat.not_le_of_lt low]
      rw [no,Bool.false_or]
      obtain ⟨t,j,loop,done⟩ := ih h3
      exact ⟨t,j,first.append loop,done⟩
    rw [if_neg low] at h3 ⊢
    obtain ⟨u4,r3,h4⟩ := above e h3 data high
    by_cases over : row.largest < v.pn.toNat
    · rw [if_pos over] at h4 ⊢
      have no : row.contains v.pn.toNat = false := by
        simp [Range.contains,Nat.not_le_of_lt over]
      rw [no,Bool.false_or]
      obtain ⟨t,j,loop,done⟩ := ih h4
      exact ⟨t,j,(first.append r3).append loop,done⟩
    rw [if_neg over] at h4 ⊢
    have yes : row.contains v.pn.toNat = true :=
      decide_eq_true ⟨Nat.le_of_not_gt low,Nat.le_of_not_gt over⟩
    rw [yes,Bool.true_or,if_pos rfl]
    exact ⟨u4,i+1,first.append r3,h4⟩

end HistoryProbe
end Quic.OnAck.RISCV64
