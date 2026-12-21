import Proofs.QuicOnAckRISCV64SeekRecord
import Proofs.QuicOnAckRecordMatch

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

def filterLog (b : Buffers) (v : Address) (row : Receipt) (sp : Address) (rs : List Range) :=
  let flags := retireFlagLog b v
  if row.info &&& 16777216 = 0 then flags
  else if row.packetSpace ≠ sp then flags ++ packetKeyLog b
  else (flags ++ packetKeyLog b) ++ seekRecordLog b v row rs

theorem filterScope (e : Loaded l a) (data : RowData a.b u v row) (ranges : Ranges a.b q u 0 rs) :
    Scoped .linuxRV a.b (filterLog a.b v row q.space rs) := by
  have flags := retireFlagScope e data
  have key := packetKeyScope e
  unfold filterLog
  dsimp only
  split
  · exact flags
  split
  · exact flags.append key
  exact (flags.append key).append (seekRecordScope e data ranges)

theorem filterBound (b : Buffers) (v : Address) (row : Receipt) (sp : Address) (rs : List Range) :
    (filterLog b v row sp rs).length ≤ 12+12*rs.length := by
  have bound := RecordProbe.searchBound b row.number.toNat 0 rs
  simp only [filterLog,seekRecordLog,List.length_append,retireFlagLog,packetKeyLog,sentNumberLog,
    List.length_cons,List.length_nil]
  split <;> try split
  all_goals simp only [List.length_append,List.length_cons,List.length_nil] <;> omega

theorem filterSent (e : Loaded l a) (h : Indexed l a q k m u z n s 306)
    (ptr : HasWord s 10 v) (data : RowData a.b u v row) (ranges : Ranges a.b q u 0 rs) :
    ∃ t, Path engine .linuxRV a.b (filterLog a.b v row q.space rs) s t ∧
      if row.newly q.space rs then Pending l a q k m u z v n row t 368
      else Indexed l a q k m u z n t 274 := by
  obtain ⟨w,test,progress,address,info⟩ := retireFlag e h ptr data
  unfold filterLog Receipt.newly
  dsimp only
  by_cases dead : row.info &&& 16777216 = 0
  · rw [if_pos dead] at progress
    rw [if_pos dead,if_pos dead]
    exact ⟨w,test,progress⟩
  rw [if_neg dead] at progress
  rw [if_neg dead,if_neg dead]
  obtain ⟨y,key,candidate⟩ := packetKey e (k := k) (row := row) ⟨progress,address,info⟩
  change Candidate l a q k m u z v n row y (if row.packetSpace ≠ q.space then 274 else 334) at candidate
  by_cases wrong : row.packetSpace ≠ q.space
  · rw [if_pos wrong] at candidate
    rw [if_pos wrong,if_pos wrong]
    exact ⟨y,test.append key,candidate.cursor⟩
  rw [if_neg wrong] at candidate
  rw [if_neg wrong,if_neg wrong]
  obtain ⟨t,path,pending⟩ := seekRecord e candidate data ranges
  refine ⟨t,(test.append key).append path,?_⟩
  split <;> rename_i chk
  · rw [if_pos chk] at pending
    exact pending
  rw [if_neg chk] at pending
  exact pending.1.cursor

end Quic.OnAck.RISCV64
