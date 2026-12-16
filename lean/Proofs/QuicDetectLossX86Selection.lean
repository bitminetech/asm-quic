import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86NumberTest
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

def selectionTrace (p : Buffers) (item : Expected.Slot) (space ack : Nat) (pkt : Packet) :=
  spaceTestTrace p ++ if pkt.space ≠ space then [] else
    readNumberTrace p (slotPtr p item) ++ (numberTestTrace p ++
      if ack < pkt.number then [] else readTimeTrace p (slotPtr p item))

theorem selection_run (e : Loaded l a) (targets : Targets (buffers a))
    (valid : a.input.x.space ≤ 2) (store : Storage a.input)
    {pkt : Packet} (live : item.live = some pkt) {ack : Nat} (someAck : a.input.x.largestAcked = some ack)
    (h : Visiting a s i item 358) (info : s.regs.rcx = infoW a.input item) :
    ∃ t, Steps (buffers a).entry (selectionTrace (buffers a) item a.input.x.space ack pkt) s t ∧
      (if eligible a.input.x.space ack pkt then
        Visiting a t i item 390 ∧ t.regs.rcx = infoW a.input item ∧
        t.regs.rdx = packetNumberW a.input item ∧ t.regs.r8 = packetTimeW a.input item
       else Scanning a t (i+1) 291) := by
  obtain ⟨u,check,hu,tag⟩ := spaceTest_run e targets valid live h info
  unfold selectionTrace
  by_cases other : pkt.space ≠ a.input.x.space
  · simp only [if_pos other] at hu
    obtain ⟨skip,timer⟩ := ignored_result a.input.x h.atSlot live someAck (.inl other)
    have no : eligible a.input.x.space ack pkt = false := by simp [eligible,other]
    simp only [if_pos other,List.append_nil,no,if_neg (by decide : ¬false = true)]
    exact ⟨u,check,hu.kept valid skip timer⟩
  rw [if_neg other] at hu ⊢
  obtain ⟨v,read,hv,flags,pn⟩ := readNumber_run e targets valid store hu tag
  obtain ⟨w,test,hw,flags',pn'⟩ := numberTest_run e targets valid live someAck hv flags pn
  by_cases newer : ack < pkt.number
  · simp only [if_pos newer] at hw
    obtain ⟨skip,timer⟩ := ignored_result a.input.x h.atSlot live someAck (.inr newer)
    have no : eligible a.input.x.space ack pkt = false := by simp [eligible,Nat.not_le_of_lt newer]
    simp only [if_pos newer,List.append_nil,no,if_neg (by decide : ¬false = true)]
    exact ⟨w,check.append (read.append test),hw.kept valid skip timer⟩
  rw [if_neg newer] at hw
  have yes : eligible a.input.x.space ack pkt = true := by
    simp [eligible,show pkt.space = a.input.x.space by omega,Nat.le_of_not_gt newer]
  simp only [if_neg newer,yes,if_pos rfl]
  obtain ⟨t,time,ht⟩ := readTime_run e targets valid store hw flags' pn'
  exact ⟨t,check.append (read.append (test.append time)),ht⟩

end Quic.DetectLoss.Machine.X86_64
