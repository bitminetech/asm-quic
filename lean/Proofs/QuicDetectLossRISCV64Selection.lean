import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64NumberTest
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {i off : Nat} {item : Expected.Slot}

def selectionTrace (p : Buffers) (item : Expected.Slot) (space ack : Nat) (pkt : Packet) :=
  spaceTestTrace p ++ if pkt.space ≠ space then [] else
    readNumberTrace p (slotPtr p item) ++ (numberTestTrace p ++
      if ack < pkt.number then [] else readTimeTrace p (slotPtr p item))

theorem selection_run (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (store : Storage a.input)
    {pkt : Packet} (live : item.live = some pkt) {ack : Nat} (someAck : a.input.x.largestAcked = some ack)
    (h : Visiting a s i item 244) (info : HasWord s 5 (infoW a.input item)) :
    ∃ t, Steps (buffers a).entry (selectionTrace (buffers a) item a.input.x.space ack pkt) s t ∧
      (if eligible a.input.x.space ack pkt then
        Visiting a t i item 268 ∧ HasWord t 5 (infoW a.input item) ∧
        HasWord t 6 (packetNumberW a.input item) ∧ HasWord t 7 (packetTimeW a.input item)
       else Scanning a t (i+1) 196) := by
  obtain ⟨u,check,hu,tag⟩ := spaceTest_run e valid live h info
  unfold selectionTrace
  by_cases other : pkt.space ≠ a.input.x.space
  · simp only [if_pos other] at hu
    obtain ⟨skip,timer⟩ := ignored_result a.input.x h.atSlot live someAck (.inl other)
    have no : eligible a.input.x.space ack pkt = false := by simp [eligible,other]
    simp only [if_pos other,List.append_nil,no,if_neg (by decide : ¬false = true)]
    exact ⟨u,check,hu.kept valid skip timer⟩
  rw [if_neg other] at hu ⊢
  obtain ⟨v,read,hv,flags,pn⟩ := readNumber_run e valid store hu tag
  obtain ⟨w,test,hw,flags',pn'⟩ := numberTest_run e valid live someAck hv flags pn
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
  obtain ⟨t,time,ht⟩ := readTime_run e valid store hw flags' pn'
  exact ⟨t,check.append (read.append (test.append time)),ht⟩

end Quic.DetectLoss.Machine.RISCV64
