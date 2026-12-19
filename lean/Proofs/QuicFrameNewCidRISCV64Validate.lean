import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Ready

noncomputable section
namespace Quic.FrameNewCid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)

def validateLog (p : Buffers) (m : Option Prefix) (tail : List Event) :=
  match m with
  | none => []
  | some h =>
    locateLog p ++ sequenceOrderLog p ++
    if h.seq < h.prior then [] else
    lengthRoomLog p ++
    if p.stop ≤ h.cursor then [] else
    measureLog p h.cursor ++ testZeroLog p ++
    if h.size = 0 then [] else
    testLimitLog p ++
    if 20 < h.size then [] else
    totalLog p ++
    if p.stop - (h.cursor+1) < h.size + 16 then [] else
    readyLog p ++ tail

structure Validated (a : Invocation) (load : Load .linuxRV) (t : RAMMachine) (h : Prefix) : Prop where
  state : Ready a h.seq h.prior h.cursor h.size t
  pc : At (a := a) load t 170
  publicData : metadata a.b (original a) = some h
  seqBound : h.seq < 2^62
  fits : Fits h.seq h.prior h.cursor h.size a.b.stop
  answer : decoded a = some (payload (cpuRead (original a)) a.b.packet
    h.cursor h.size a.b.stop h.seq h.prior)

theorem validate (e : Loaded load a)
    (tail : List Event) (post : RAMMachine → Prop)
    (done : ∀ {u : RAMMachine} {h : Prefix}, Validated a load u h → ∃ v, Runs a tail u v ∧ post v)
    {seq prior : Varint} {i : Nat} (q : Parsed a load s seq prior i) :
    ∃ t, Runs a (validateLog a.b (metadata a.b (original a)) tail) s t ∧
      (Short a load t ∨ post t) := by
  let n := lengthAt (cpuRead (original a)) a.b.packet i
  have hn : n < 256 := byte_bound _ _ _
  have decode := q.answer.trans (finish_slice _ _ _ _ e.cap)
  have fail (bad : ¬ Fits seq.val prior.val i n a.b.stop) : decoded a = none :=
    decode.trans (if_neg bad)
  have pub := q.publicData
  rw [pub,validateLog]
  obtain ⟨s₁,r₁,q₁,p₁⟩ := locate e q
  obtain ⟨s₂,r₂,q₂,p₂⟩ := sequenceOrder e q₁ p₁
  have early := r₁.append r₂
  by_cases order : seq.val < prior.val
  · rw [if_pos order] at p₂
    refine ⟨s₂,?_,.inl ⟨fail (fun h => Nat.not_le.mpr order h.1),q₂.base,p₂⟩⟩
    simpa only [info,if_pos order,List.append_nil] using early
  rw [if_neg order] at p₂
  obtain ⟨s₃,r₃,q₃,p₃⟩ := lengthRoom e q.cursor q₂ p₂
  change At (a := a) load s₃ (if a.b.stop ≤ i then 470 else 134) at p₃
  have room := early.append r₃
  by_cases empty : a.b.stop ≤ i
  · rw [if_pos empty] at p₃
    refine ⟨s₃,?_,.inl ⟨fail (fun h => Nat.not_lt.mpr empty h.2.1),q₃.base,p₃⟩⟩
    simpa only [info,if_neg order,if_pos empty,List.append_nil,List.append_assoc] using room
  rw [if_neg empty] at p₃
  have hi := Nat.lt_of_not_ge empty
  have meaning : info (cpuRead (original a)) a.b.packet a.b.stop i seq prior =
      (⟨seq.val,prior.val,i,n⟩ : Prefix) := by simp [info,hi,n]
  rw [meaning] at pub ⊢
  obtain ⟨s₄,r₄,q₄,p₄⟩ := measure e hi q₃ p₃
  obtain ⟨s₅,r₅,q₅,p₅⟩ := testZero e hn q₄ p₄
  change At (a := a) load s₅ (if n = 0 then 470 else 148) at p₅
  have read := room.append (r₄.append r₅)
  by_cases zero : n = 0
  · rw [if_pos zero] at p₅
    refine ⟨s₅,?_,.inl ⟨fail (fun h => h.2.2.1 zero),q₅.base,p₅⟩⟩
    simpa only [if_neg order,if_neg empty,if_pos zero,List.append_nil,List.append_assoc] using read
  rw [if_neg zero] at p₅
  obtain ⟨s₆,r₆,q₆,p₆⟩ := testLimit e hn q₅ p₅
  change At (a := a) load s₆ (if 20 < n then 470 else 154) at p₆
  have limit := read.append r₆
  by_cases big : 20 < n
  · rw [if_pos big] at p₆
    refine ⟨s₆,?_,.inl ⟨fail (fun h => Nat.not_le.mpr big h.2.2.2.1),q₆.base,p₆⟩⟩
    simpa only [if_neg order,if_neg empty,if_neg zero,if_pos big,List.append_nil,List.append_assoc] using limit
  rw [if_neg big] at p₆
  obtain ⟨s₇,r₇,q₇,p₇⟩ := testTotal e hi hn q₆ p₆
  change At (a := a) load s₇ (if a.b.stop - (i+1) < n + 16 then 470 else 166) at p₇
  have checked := limit.append r₇
  by_cases cut : a.b.stop - (i+1) < n + 16
  · rw [if_pos cut] at p₇
    refine ⟨s₇,?_,.inl ⟨fail (fun h => Nat.not_le.mpr cut h.2.2.2.2),q₇.base,p₇⟩⟩
    simpa only [if_neg order,if_neg empty,if_neg zero,if_neg big,if_pos cut,
      List.append_nil,List.append_assoc] using checked
  rw [if_neg cut] at p₇
  obtain ⟨s₈,r₈,q₈,p₈⟩ := ready e q₇ p₇
  have ok : Fits seq.val prior.val i n a.b.stop :=
    ⟨Nat.le_of_not_lt order,hi,zero,Nat.le_of_not_lt big,Nat.le_of_not_lt cut⟩
  obtain ⟨t,run,after⟩ := done (h := ⟨seq.val,prior.val,i,n⟩)
    ⟨q₈,p₈,pub,seq.isLt,ok,decode.trans (if_pos ok)⟩
  refine ⟨t,?_,.inr after⟩
  simpa only [if_neg order,if_neg empty,if_neg zero,if_neg big,if_neg cut,
    List.append_assoc] using checked.append (r₈.append run)

end Quic.FrameNewCid.RISCV64
