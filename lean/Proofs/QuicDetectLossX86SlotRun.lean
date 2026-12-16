import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86LostRun
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {i off : Nat} {item : Expected.Slot}

variable {q : List HistoryEntry × Option SpanSweep}

variable {rows : List HistoryEntry} {row : HistoryEntry} {bar : Address}

def slotTrace (a : Invocation os) (i : Nat) (item : Expected.Slot) (ack : Nat) :=
  inspectTrace (buffers a) item ++ match item.live with
  | none => []
  | some pkt => liveSlotTrace a i item ack pkt ++
      if clearSlot a.input.x pkt then lostTrace a i item pkt else []

theorem slot_run (e : Loaded l a) (targets : Targets (buffers a)) (valid : a.input.x.space ≤ 2) (store : Storage a.input)
    {d : Children l} (z : RecordEnv a d) {ack : Nat} (someAck : a.input.x.largestAcked = some ack)
    (atSlot : a.input.x.occupied[i]? = some item) (h : Scanning a s i 291) :
    ∃ u v t, Steps (buffers a).entry (recordSetup (buffers a) (connection a)) s u ∧ RecordStart a u i ∧
      RecordRun (d.load .record) u (recordTrace a) v ∧
      Steps (buffers a).entry (slotTrace a i item ack) v t ∧
      (if retireSlot a.input.x item then Tracking a t i item 590 (prefixCursor a.input.x (i+1))
       else Scanning a t (i+1) 291) := by
  cases live : item.live with
  | none =>
    obtain ⟨u,v,t,start,hu,call,test,ht⟩ := dead_run e targets valid store z atSlot live h
    simp only [slotTrace,live,List.append_nil,retireSlot,Option.any,Bool.false_eq_true,if_false]
    exact ⟨u,v,t,start,hu,call,test,ht⟩
  | some pkt =>
    obtain ⟨u,v,w,start,hu,call,inspect,hw,tag⟩ := through_live e targets valid store z atSlot h
    rw [if_neg (show item.live ≠ none by simp [live])] at hw
    obtain ⟨y,visit,hy⟩ := liveSlot_run e targets valid store live someAck hw tag
    simp only [slotTrace,live,retireSlot,Option.any]
    by_cases lost : clearSlot a.input.x pkt = true
    · rw [if_pos lost] at hy
      obtain ⟨t,process,ht⟩ := lost_run e targets valid store live lost hy.1 hy.2.1 hy.2.2
      simp only [if_pos lost]
      exact ⟨u,v,t,start,hu,call,inspect.append (visit.append process),ht⟩
    · rw [if_neg lost] at hy
      simp only [if_neg lost,List.append_nil]
      exact ⟨u,v,y,start,hu,call,inspect.append visit,hy⟩

end Quic.DetectLoss.Machine.X86_64
