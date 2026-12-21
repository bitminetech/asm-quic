import Proofs.QuicOnAckRISCV64SetBatch
import Proofs.QuicOnAckBatchMark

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

def flightPath (b : Buffers) (v : Address) (row : Receipt) :=
  if row.info &&& 67108864 = 0 then flightLog b else flightLog b ++ setBatchLog b v

theorem flightPathScope (e : Loaded l a) (data : RowData a.b u v row) :
    Scoped .linuxRV a.b (flightPath a.b v row) := by
  unfold flightPath
  split
  · exact flightScope e
  exact (flightScope e).append (setBatchScope e data)

theorem markFlight (e : Loaded l a) (h : Candidate l a q k m u z v n row s 406)
    (data : RowData a.b u v row) :
    ∃ t, Path engine .linuxRV a.b (flightPath a.b v row) s t ∧
      Indexed l a q k m (batchMark u v row) z n t 430 ∧ HasWord t 10 v := by
  obtain ⟨w,test,hold⟩ := flight e h
  unfold flightPath batchMark
  by_cases idle : row.info &&& 67108864 = 0
  · rw [if_pos idle] at hold
    rw [if_pos idle,if_pos idle]
    exact ⟨w,test,hold.cursor,hold.ptr⟩
  rw [if_neg idle] at hold
  rw [if_neg idle,if_neg idle]
  obtain ⟨t,write,step,addr⟩ := setBatch e hold data
  exact ⟨t,test.append write,step,addr⟩

def inspectLog (b : Buffers) (v : Address) (row : Receipt) (q : Request) (rs : List Range)
    (top : Address) :=
  let first := filterLog b v row q.space rs
  if row.newly q.space rs then first ++ (acknowledgeLog b v row top ++ flightPath b v row)
  else first

theorem inspectScope (e : Loaded l a) (data : RowData a.b u v row) (ranges : Ranges a.b q u 0 rs)
    (fit : 16 ≤ a.b.rangeExtent) (top : Address) :
    Scoped .linuxRV a.b (inspectLog a.b v row q rs top) := by
  have first := filterScope e data ranges
  unfold inspectLog
  dsimp only
  split
  · exact first.append ((acknowledgeScope e data fit top).append (flightPathScope e data))
  exact first

theorem inspectBound (b : Buffers) (v : Address) (row : Receipt) (q : Request)
    (rs : List Range) (top : Address) :
    (inspectLog b v row q rs top).length ≤ 30+12*rs.length := by
  have flags : (flightPath b v row).length ≤ 6 := by
    unfold flightPath
    split <;> simp [flightLog,setBatchLog]
  have := filterBound b v row q.space rs
  have := acknowledgeBound b v row top
  unfold inspectLog
  dsimp only
  split
  · rw [List.length_append,List.length_append];omega
  omega

theorem inspectRecord (e : Loaded l a) (h : Indexed l a q k m u z n s 306)
    (addr : HasWord s 10 v) (data : RowData a.b u v row)
    (ranges : Ranges a.b q u 0 rs) (fit : 16 ≤ a.b.rangeExtent) :
    ∃ t, Path engine .linuxRV a.b (inspectLog a.b v row q rs (largest a.b u)) s t ∧
      if row.newly q.space rs then
        Indexed l a q k m (batchMark u v row) (row.acknowledged (largest a.b u) z) n t 430 ∧ HasWord t 10 v
      else Indexed l a q k m u z n t 274 := by
  obtain ⟨w,test,step⟩ := filterSent e h addr data ranges
  unfold inspectLog
  dsimp only
  by_cases yes : row.newly q.space rs
  · rw [if_pos yes] at step
    simp only [if_pos yes]
    obtain ⟨y,ack,proof⟩ := acknowledge e step data fit
    obtain ⟨t,mark,done⟩ := markFlight e proof data
    exact ⟨t,test.append (ack.append mark),done⟩
  rw [if_neg yes] at step
  simp only [if_neg yes]
  exact ⟨w,test,step⟩

end Quic.OnAck.RISCV64
