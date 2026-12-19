import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Endpoint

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

def takeSeqLog (p : Buffers) (d : Controls) (h : Prefix) :=
  emptyForSeqLog p ++
    if d.queued = absent then retireSeqLog p ++ skipToKeepLog p
    else conflictSeqLog p ++ if d.queued ≠ h.seq then [] else retireSeqLog p ++ skipToKeepLog p

theorem takeSeq (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop) (q : Choices a h d s) (pc : At (a := a) load s 200) :
    ∃ t, Runs a (takeSeqLog a.b d h) s t ∧ Endpoint a load h d t (queueIntent d h.seq (.keep h.seq)) := by
  obtain ⟨u,r,qu,pu⟩ := emptyForSeq e hd z q pc
  unfold takeSeqLog queueIntent
  by_cases none : d.queued = absent
  · rw [if_pos none] at pu
    rw [if_pos none,if_pos (Or.inl none)]
    obtain ⟨v,b,qv,pv⟩ := retireSeq e qu pu
    obtain ⟨w,c,qw,pw⟩ := skipToKeep e qv pv
    exact ⟨w,r.append (b.append c),qw,pw⟩
  rw [if_neg none] at pu
  rw [if_neg none]
  obtain ⟨y,m,qy,py⟩ := conflictSeq e hd z qu pu
  by_cases clash : d.queued ≠ h.seq
  · rw [if_pos clash] at py
    rw [if_pos clash,List.append_nil,if_neg (not_or.mpr ⟨none,clash⟩)]
    exact ⟨y,r.append m,qy.plan,py⟩
  rw [if_neg clash] at py
  rw [if_neg clash,if_pos (Or.inr (Decidable.of_not_not clash)),← List.append_assoc]
  obtain ⟨v,b,qv,pv⟩ := retireSeq e qy py
  obtain ⟨w,c,qw,pw⟩ := skipToKeep e qv pv
  exact ⟨w,(r.append m).append (b.append c),qw,pw⟩

def takeLiveLog (p : Buffers) (d : Controls) (h : Prefix) :=
  emptyForLiveLog p ++
    if d.queued = absent then retireLiveLog p
    else conflictLiveLog p ++ if d.queued ≠ d.inUse then [] else retireLiveLog p

theorem takeLive (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop) (q : Choices a h d s) (pc : At (a := a) load s 222) :
    ∃ t, Runs a (takeLiveLog a.b d h) s t ∧ Endpoint a load h d t (queueIntent d d.inUse .removeCurrent) := by
  obtain ⟨u,r,qu,pu⟩ := emptyForLive e hd z q pc
  unfold takeLiveLog queueIntent
  by_cases none : d.queued = absent
  · rw [if_pos none] at pu
    rw [if_pos none,if_pos (Or.inl none)]
    obtain ⟨v,b,qv,pv⟩ := retireLive e qu pu
    exact ⟨v,r.append b,qv,pv⟩
  rw [if_neg none] at pu
  rw [if_neg none]
  obtain ⟨y,m,qy,py⟩ := conflictLive e hd z qu pu
  by_cases clash : d.queued ≠ d.inUse
  · rw [if_pos clash] at py
    rw [if_pos clash,List.append_nil,if_neg (not_or.mpr ⟨none,clash⟩)]
    exact ⟨y,r.append m,qy.plan,py⟩
  rw [if_neg clash] at py
  rw [if_neg clash,if_pos (Or.inr (Decidable.of_not_not clash)),← List.append_assoc]
  obtain ⟨v,b,qv,pv⟩ := retireLive e qy py
  exact ⟨v,(r.append m).append b,qv,pv⟩

def takeSpareLog (p : Buffers) (d : Controls) (h : Prefix) :=
  emptyForSpareLog p ++
    if d.queued = absent then retireSpareLog p
    else conflictSpareLog p ++ if d.queued ≠ d.extra then [] else retireSpareLog p

theorem takeSpare (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop) (q : Choices a h d s) (pc : At (a := a) load s 324) :
    ∃ t, Runs a (takeSpareLog a.b d h) s t ∧ Endpoint a load h d t (queueIntent d d.extra .removeSpare) := by
  obtain ⟨u,r,qu,pu⟩ := emptyForSpare e hd z q pc
  unfold takeSpareLog queueIntent
  by_cases none : d.queued = absent
  · rw [if_pos none] at pu
    rw [if_pos none,if_pos (Or.inl none)]
    obtain ⟨v,b,qv,pv⟩ := retireSpare e qu pu
    exact ⟨v,r.append b,qv,pv⟩
  rw [if_neg none] at pu
  rw [if_neg none]
  obtain ⟨y,m,qy,py⟩ := conflictSpare e hd z qu pu
  by_cases clash : d.queued ≠ d.extra
  · rw [if_pos clash] at py
    rw [if_pos clash,List.append_nil,if_neg (not_or.mpr ⟨none,clash⟩)]
    exact ⟨y,r.append m,qy.plan,py⟩
  rw [if_neg clash] at py
  rw [if_neg clash,if_pos (Or.inr (Decidable.of_not_not clash)),← List.append_assoc]
  obtain ⟨v,b,qv,pv⟩ := retireSpare e qy py
  exact ⟨v,(r.append m).append b,qv,pv⟩

end Quic.FrameNewCid.RISCV64
