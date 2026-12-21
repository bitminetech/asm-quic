import Proofs.QuicOnAckARM64Elicits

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

def noticeLog (p : Profile) (b : Buffers) (row : Receipt) :=
  let initial := anyAckLog b ++ elicitsLog b
  if (row.info >>> 24) &&& 2 = 0 then initial else initial ++ elicitingAckLog b

def acknowledgeLog (p : Profile) (b : Buffers) (v : Address) (row : Receipt) (top : Address) :=
  let batch := noticeLog p b row ++ recordTopLog b
  if row.number = top then batch ++ (topAckLog b ++ saveSendLog p b v)
  else batch

theorem noticeScope (e : Loaded l a) (row : Receipt) : Scoped os.profile a.b (noticeLog os.profile a.b row) := by
  have both := (anyAckScope e).append (elicitsScope e)
  unfold noticeLog
  dsimp only
  split
  · exact both
  exact both.append (elicitingAckScope e)

theorem acknowledgeScope (e : Loaded l a) (data : RowData a.b u v row)
    (fit : 16 ≤ a.b.rangeExtent) (top : Address) :
    Scoped os.profile a.b (acknowledgeLog os.profile a.b v row top) := by
  have both := (noticeScope e row).append (recordTopScope e fit)
  unfold acknowledgeLog
  dsimp only
  split
  · exact both.append ((topAckScope e).append (saveSendScope e data))
  exact both

theorem acknowledgeBound (p : Profile) (b : Buffers) (v : Address) (row : Receipt) (top : Address) :
    (acknowledgeLog p b v row top).length ≤ 12 := by
  unfold acknowledgeLog noticeLog
  dsimp only
  split <;> split <;> simp [anyAckLog,elicitsLog,elicitingAckLog,recordTopLog,topAckLog,saveSendLog]

theorem notice (e : Loaded l a) (h : Pending a q k m u z v n row s 440) :
    ∃ t, Path engine os.profile a.b (noticeLog os.profile a.b row) s t ∧
      Pending a q k m u (row.noticed z) v n row t 460 := by
  obtain ⟨w,first,ack⟩ := anyAck e h
  obtain ⟨t,test,after⟩ := elicits e ack
  unfold noticeLog Receipt.noticed
  dsimp only
  by_cases no : (row.info >>> 24) &&& 2 = 0
  · rw [if_pos no] at after
    rw [if_pos no,if_pos no]
    exact ⟨t,first.append test,after⟩
  rw [if_neg no] at after
  rw [if_neg no,if_neg no]
  obtain ⟨y,last,done⟩ := elicitingAck e after
  exact ⟨y,(first.append test).append last,done⟩

theorem acknowledge (e : Loaded l a) (h : Pending a q k m u z v n row s 440)
    (data : RowData a.b u v row) (fit : 16 ≤ a.b.rangeExtent) :
    ∃ t, Path engine os.profile a.b (acknowledgeLog os.profile a.b v row (largest a.b u)) s t ∧
      Candidate a q k m u (row.acknowledged (largest a.b u) z) v n row t 484 := by
  obtain ⟨w,first,batch⟩ := notice e h
  obtain ⟨t,test,after⟩ := recordTop e batch fit
  unfold acknowledgeLog Receipt.acknowledged
  dsimp only
  by_cases same : row.number = largest a.b u
  · rw [if_neg (show ¬ (row.number ≠ largest a.b u) from fun ne => ne same)] at after
    rw [if_pos same,if_pos same]
    obtain ⟨y,flag,top⟩ := topAck e after
    obtain ⟨v,last,done⟩ := saveSend e top data
    exact ⟨v,(first.append test).append (flag.append last),done.1⟩
  rw [if_pos same] at after
  rw [if_neg same,if_neg same]
  exact ⟨t,first.append test,after.1⟩

end Quic.OnAck.ARM64
