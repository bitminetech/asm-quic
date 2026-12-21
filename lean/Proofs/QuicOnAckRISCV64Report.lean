import Proofs.QuicOnAckRISCV64NextRow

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

def reportLog (b : Buffers) (v : Address) (row : Receipt) (top : Address) :=
  let last := markLog b v
  let first := freshLog b
  if row.fresh then
    let read := foundBitLog b ++ checkTopLog b
    if row.number = top then
      first ++ (read ++ (stampBitLog b ++ (rememberLog b v ++ last)))
    else first ++ (read ++ last)
  else first ++ last

theorem reportScope (e : Loaded l a) (data : RowData a.b u v row) (fit : 16 ≤ a.b.rangeExtent)
    (top : Address) : Scoped .linuxRV a.b (reportLog a.b v row top) := by
  have last := markScope e data
  have first := freshScope e
  have check := (foundBitScope e).append (checkTopScope e fit)
  unfold reportLog
  dsimp only
  split
  · split
    · exact first.append (check.append ((stampBitScope e).append ((rememberScope e data).append last)))
    exact first.append (check.append last)
  exact first.append last

theorem reportBound (b : Buffers) (v : Address) (row : Receipt) (top : Address) :
    (reportLog b v row top).length ≤ 16 := by
  unfold reportLog
  dsimp only
  split
  · split <;> simp [freshLog,markLog,foundBitLog,checkTopLog,stampBitLog,rememberLog]
  simp [freshLog,markLog]

theorem report (e : Loaded l a) (h : Covered l a q k m u z v n row s 226)
    (data : RowData a.b u v row) (fit : 16 ≤ a.b.rangeExtent) :
    ∃ t, Path engine .linuxRV a.b (reportLog a.b v row (largest a.b u)) s t ∧
      Walking l a q k m (markRow u v row) (row.report (largest a.b u) z) v n t 266 := by
  obtain ⟨s1,r0,h1⟩ := fresh e h
  unfold reportLog Receipt.report
  dsimp only
  by_cases freshRow : row.fresh
  · rw [if_pos freshRow,if_pos freshRow]
    rw [if_neg (show ¬ (row.info &&& 12 ≠ 8) from fun ne => ne freshRow)] at h1
    obtain ⟨s2,r1,h2⟩ := foundBit e h1
    obtain ⟨s3,r2,h3⟩ := checkTop e h2 fit
    by_cases same : row.number = largest a.b u
    · rw [if_pos same,if_pos same]
      rw [if_neg (show ¬ (row.number ≠ largest a.b u) from fun ne => ne same)] at h3
      obtain ⟨s4,r3,h4⟩ := stampBit e h3
      obtain ⟨s5,r4,h5⟩ := remember e h4 data
      obtain ⟨t,r5,done⟩ := mark e h5 data
      exact ⟨t,r0.append ((r1.append r2).append (r3.append (r4.append r5))),done⟩
    rw [if_neg same,if_neg same]
    rw [if_pos same] at h3
    obtain ⟨t,r3,done⟩ := mark e h3 data
    exact ⟨t,r0.append ((r1.append r2).append r3),done⟩
  rw [if_neg freshRow,if_neg freshRow]
  rw [if_pos (show row.info &&& 12 ≠ 8 from freshRow)] at h1
  obtain ⟨t,r1,done⟩ := mark e h1 data
  exact ⟨t,r0.append r1,done⟩

end Quic.OnAck.RISCV64
