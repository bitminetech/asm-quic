import Proofs.QuicOnAckARM64SetBatch
import Proofs.QuicOnAckBatchMark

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

def flightPath (b : Buffers) (v : Address) (row : Receipt) :=
  if row.info &&& 67108864 = 0 then flightLog b else flightLog b ++ setBatchLog b v

theorem flightPathScope (e : Loaded l a) (data : RowData a.b u v row) :
    Scoped os.profile a.b (flightPath a.b v row) := by
  unfold flightPath
  split
  · exact flightScope e
  exact (flightScope e).append (setBatchScope e data)

theorem markFlight (e : Loaded l a) (h : Candidate a q k m u z v n row s 484)
    (data : RowData a.b u v row) :
    ∃ t, Path engine os.profile a.b (flightPath a.b v row) s t ∧
      Indexed a q k m (batchMark u v row) z n t 500 ∧ reg t 0 = v := by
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

def inspectLog (p : Profile) (b : Buffers) (v : Address) (row : Receipt) (q : Request) (rs : List Range)
    (top : Address) :=
  let first := filterLog b v row q.space rs
  if row.newly q.space rs then first ++ (acknowledgeLog p b v row top ++ flightPath b v row)
  else first

theorem inspectScope (e : Loaded l a) (data : RowData a.b u v row) (ranges : Ranges a.b q u 0 rs)
    (fit : 16 ≤ a.b.rangeExtent) (top : Address) :
    Scoped os.profile a.b (inspectLog os.profile a.b v row q rs top) := by
  have first := filterScope e data ranges
  unfold inspectLog
  dsimp only
  split
  · exact first.append ((acknowledgeScope e data fit top).append (flightPathScope e data))
  exact first

theorem inspectBound (p : Profile) (b : Buffers) (v : Address) (row : Receipt) (q : Request)
    (rs : List Range) (top : Address) :
    (inspectLog p b v row q rs top).length ≤ 30+12*rs.length := by
  have flags : (flightPath b v row).length ≤ 6 := by
    unfold flightPath
    split <;> simp [flightLog,setBatchLog]
  have := filterBound b v row q.space rs
  have := acknowledgeBound p b v row top
  unfold inspectLog
  dsimp only
  split
  · rw [List.length_append,List.length_append];omega
  omega

theorem inspectRecord (e : Loaded l a) (h : Indexed a q k m u z n s 372)
    (addr : reg s 0 = v) (data : RowData a.b u v row)
    (ranges : Ranges a.b q u 0 rs) (fit : 16 ≤ a.b.rangeExtent) :
    ∃ t, Path engine os.profile a.b (inspectLog os.profile a.b v row q rs (largest a.b u)) s t ∧
      if row.newly q.space rs then
        Indexed a q k m (batchMark u v row) (row.acknowledged (largest a.b u) z) n t 500 ∧ reg t 0 = v
      else Indexed a q k m u z n t 324 := by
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

end Quic.OnAck.ARM64
