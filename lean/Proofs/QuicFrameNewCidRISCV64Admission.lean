import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Take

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

def reuseLog (p : Buffers) (d : Controls) (h : Prefix) :=
  duplicateLiveLog p ++ if h.seq = d.inUse then [] else
  duplicateSpareLog p ++ if h.seq = d.extra then [] else
  emptySpareLog p ++ if d.extra = absent then [] else skipToLimitLog p

theorem reuse (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop) (q : Choices a h d s) (pc : At (a := a) load s 348) :
    ∃ t, Runs a (reuseLog a.b d h) s t ∧ Endpoint a load h d t (reuseIntent d h) := by
  obtain ⟨u,r,qu,pu⟩ := duplicateLive e hd z q pc
  unfold reuseLog reuseIntent
  by_cases active : h.seq = d.inUse
  · rw [if_pos active] at pu
    rw [if_pos active,List.append_nil,if_pos (Or.inl active)]
    exact ⟨u,r,qu.plan,pu⟩
  rw [if_neg active] at pu
  rw [if_neg active]
  obtain ⟨v,b,qv,pv⟩ := duplicateSpare e hd z qu pu
  by_cases spare : h.seq = d.extra
  · rw [if_pos spare] at pv
    rw [if_pos spare,List.append_nil,if_pos (Or.inr spare)]
    exact ⟨v,r.append b,qv.plan,pv⟩
  rw [if_neg spare] at pv
  rw [if_neg spare,if_neg (not_or.mpr ⟨active,spare⟩)]
  obtain ⟨w,c,qw,pw⟩ := emptySpare e hd z qv pv
  by_cases empty : d.extra = absent
  · rw [if_pos empty] at pw
    rw [if_pos empty,List.append_nil,if_pos empty]
    exact ⟨w,r.append (b.append c),qw.plan,pw⟩
  rw [if_neg empty] at pw
  rw [if_neg empty,if_neg empty]
  obtain ⟨t,j,qt,pt⟩ := skipToLimit e qw.plan pw
  exact ⟨t,r.append (b.append (c.append j)),qt,pt⟩

def liveLog (p : Buffers) (d : Controls) (h : Prefix) :=
  testSpareLog p ++ if d.extra < max d.floor h.prior then takeSpareLog p d h
    else reuseLog p d h

theorem liveChoice (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop) (q : Choices a h d s) (pc : At (a := a) load s 320) :
    ∃ t, Runs a (liveLog a.b d h) s t ∧ Endpoint a load h d t (liveIntent d h) := by
  obtain ⟨u,r,qu,pu⟩ := testSpare e hd z q pc
  unfold liveLog liveIntent
  by_cases old : d.extra < max d.floor h.prior
  · rw [if_neg (Nat.not_le.mpr old)] at pu
    rw [if_pos old,if_pos old]
    obtain ⟨t,b,out⟩ := takeSpare e hd z qu pu
    exact ⟨t,r.append b,out⟩
  rw [if_pos (Nat.le_of_not_lt old)] at pu
  rw [if_neg old,if_neg old]
  obtain ⟨t,b,out⟩ := reuse e hd z qu pu
  exact ⟨t,r.append b,out⟩

def admitLog (p : Buffers) (d : Controls) (h : Prefix) :=
  testLiveLog p ++ if d.inUse < max d.floor h.prior then
    testBothLog p ++ if d.extra < max d.floor h.prior then [] else takeLiveLog p d h
  else liveLog p d h

theorem admitCID (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop) (q : Choices a h d s) (pc : At (a := a) load s 214) :
    ∃ t, Runs a (admitLog a.b d h) s t ∧ Endpoint a load h d t (admitIntent d h) := by
  obtain ⟨u,r,qu,pu⟩ := testLive e hd z q pc
  unfold admitLog admitIntent
  by_cases old : d.inUse < max d.floor h.prior
  · rw [if_neg (Nat.not_le.mpr old)] at pu
    rw [if_pos old,if_pos old]
    obtain ⟨v,b,qv,pv⟩ := testBoth e hd z qu pu
    by_cases both : d.extra < max d.floor h.prior
    · rw [if_pos both] at pv
      rw [if_pos both,List.append_nil,if_pos both]
      exact ⟨v,r.append b,qv.plan,pv⟩
    rw [if_neg both] at pv
    rw [if_neg both,if_neg both]
    obtain ⟨t,c,out⟩ := takeLive e hd z qv pv
    exact ⟨t,r.append (b.append c),out⟩
  rw [if_pos (Nat.le_of_not_lt old)] at pu
  rw [if_neg old,if_neg old]
  obtain ⟨t,b,out⟩ := liveChoice e hd z qu pu
  exact ⟨t,r.append b,out⟩

def sequenceLog (p : Buffers) (d : Controls) (h : Prefix) :=
  testSeqLog p ++ if h.seq < max d.floor h.prior then takeSeqLog p d h
    else admitLog p d h

theorem sequenceChoice (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop) (q : Choices a h d s) (pc : At (a := a) load s 196) :
    ∃ t, Runs a (sequenceLog a.b d h) s t ∧ Endpoint a load h d t (seqIntent d h) := by
  obtain ⟨u,r,qu,pu⟩ := testSeq e hd z q pc
  unfold sequenceLog seqIntent
  by_cases old : h.seq < max d.floor h.prior
  · rw [if_neg (Nat.not_le.mpr old)] at pu
    rw [if_pos old,if_pos old]
    obtain ⟨t,b,out⟩ := takeSeq e hd z qu pu
    exact ⟨t,r.append b,out⟩
  rw [if_pos (Nat.le_of_not_lt old)] at pu
  rw [if_neg old,if_neg old]
  obtain ⟨t,b,out⟩ := admitCID e hd z qu pu
  exact ⟨t,r.append b,out⟩

end Quic.FrameNewCid.RISCV64
