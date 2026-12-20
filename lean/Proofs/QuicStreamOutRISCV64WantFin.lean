import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64EndCompare

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


open Quic.HeapFree.RISCV64 (Condition)
variable {tag : Address} {ans : StreamFrame.Result}

def wantLog (b : Buffers) (q : Quic.StreamOut.State) :=
  if q.flags.toBitVec &&& 16 = 0 then finRequestedLog b
  else if q.flags.toBitVec &&& 32 ≠ 0 then finRequestedLog b ++ alreadySentLog b
  else finRequestedLog b ++ alreadySentLog b ++ compareEndLog b

theorem wantScope (e : Loaded l a) (q : Quic.StreamOut.State) :
    Scoped .linuxRV a.b (wantLog a.b q) := by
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

theorem chooseFin (e : Loaded l a) (src : DataAt l a s 836 q) (prior : Prior a.b.q q)
    (credit : CreditAt l a s q 836 (allowance a.b.q q)) :
    ∃ t, Path engine .linuxRV a.b (wantLog a.b q) s t ∧
      DataAt l a t 870 q ∧ CreditAt l a t q 870 (allowance a.b.q q) ∧
      HasWord t 11 (finWord (wantFin a.b.q q)) := by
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

end Quic.StreamOut.RISCV64
