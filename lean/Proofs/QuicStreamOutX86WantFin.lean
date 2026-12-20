import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86EndCompare

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

def wantLog (b : Buffers) (q : Quic.StreamOut.State) :=
  if q.flags.toBitVec &&& 16 = 0 then finRequestedLog b
  else if q.flags.toBitVec &&& 32 ≠ 0 then finRequestedLog b ++ alreadySentLog b
  else finRequestedLog b ++ alreadySentLog b ++ compareEndLog b

theorem wantScope (e : Loaded l a) (q : Quic.StreamOut.State) :
    Scoped os.profile a.b (wantLog a.b q) := by
  unfold wantLog
  split
  · exact finRequestedScope e
  split
  · exact (finRequestedScope e).append (alreadySentScope e)
  exact ((finRequestedScope e).append (alreadySentScope e)).append (compareEndScope e)

theorem wantLength (b : Buffers) (q : Quic.StreamOut.State) : (wantLog b q).length ≤ 9 := by
  unfold wantLog
  split
  · exact Nat.le_of_ble_eq_true rfl
  split <;> exact Nat.le_of_ble_eq_true rfl

theorem wantSame (b : Buffers) {u : Quic.StreamOut.State} (h : Same q u) :
    wantLog b q = wantLog b u ∧ freshJob b q = freshJob b u := by
  simp only [wantLog,freshJob,wantFin,State.has,allowance,h.flags,h.sent,h.conn,true_and]
  rfl

theorem chooseFin (e : Loaded l a) (src : DataAt a s 1116 q) (prior : Prior a.b.q q)
    (credit : CreditAt a s q 1116 (allowance a.b.q q)) :
    ∃ t, Path engine os.profile a.b (wantLog a.b q) s t ∧
      DataAt a t 1141 q ∧ CreditAt a t q 1141 (allowance a.b.q q) ∧
      t.regs.rsi = (finWord (wantFin a.b.q q)) := by
  obtain ⟨u,p1,m1,h1,flags,z1⟩ := finRequested e credit (src.flags e)
  have mask16 : q.has 16 = decide (q.flags.toBitVec &&& 16 ≠ 0) := hasMask q 16
  have mask32 : q.has 32 = decide (q.flags.toBitVec &&& 32 ≠ 0) := hasMask q 32
  unfold wantLog
  by_cases noFin : q.flags.toBitVec &&& 16 = 0
  · rw [if_pos noFin] at h1 ⊢
    refine ⟨_,p1,src.step h1.active m1,h1,?_⟩
    rw [wantFin,mask16,decide_eq_false (fun ne => ne noFin)]
    exact z1
  rw [if_neg noFin] at h1 ⊢
  obtain ⟨v,p2,m2,h2,_,z2⟩ := alreadySent e h1 flags z1
  by_cases wasSent : q.flags.toBitVec &&& 32 ≠ 0
  · rw [if_pos wasSent] at h2 ⊢
    refine ⟨_,p1.append p2,src.step h2.active (m2.trans m1),h2,?_⟩
    rw [wantFin,mask32,decide_eq_true wasSent,Bool.not_true,Bool.and_false]
    exact z2
  rw [if_neg wasSent] at h2 ⊢
  obtain ⟨t,p3,m3,h3,fin⟩ := compareEnd e h2 prior z2
  refine ⟨_,(p1.append p2).append p3,src.step h3.active (m3.trans (m2.trans m1)),h3,?_⟩
  rw [wantFin,mask16,mask32,decide_eq_true noFin,decide_eq_false wasSent]
  exact fin

end Quic.StreamOut.X86_64
