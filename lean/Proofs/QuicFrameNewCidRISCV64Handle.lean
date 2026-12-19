import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Install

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

set_option maxHeartbeats 750000
variable {h : Prefix} {d : Controls}

def currentChangeLog (p : Buffers) (h : Prefix) (d : Controls) :=
  activateLog p ++ currentLog p ++ freshSlotLog p ++
  if d.extra = absent then installLog p h 104 else
    promoteLog p ++ samePromotedLog p ++
    if h.seq = d.extra then clearReturnLog p else skipToFillLog p ++ fillLog p h

theorem replaceCurrent (e : Loaded load a) (hd : entries a = d)
    (z : Complete h a.b.stop) (q : Endpoint a load h d s .removeCurrent) :
    ∃ t, Runs a (currentChangeLog a.b h d) s t ∧ Done 0 a
      (effect a.b (original a) h (Intent.removeCurrent.result d h)) t := by
  obtain ⟨u,r,qu,pu⟩ := activateToken e rfl q.1 q.2
  obtain ⟨v,b,qv,pv⟩ := currentTarget e qu pu
  obtain ⟨w,c,qw,pw⟩ := freshSlot e hd z qv pv
  have same := (PacketSame.refl a.b (original a)).active e.geometry
  have first := (r.append b).append c
  unfold currentChangeLog
  simp only [Intent.result]
  by_cases empty : d.extra = absent
  · rw [if_pos empty] at pw
    rw [if_pos empty,if_pos empty]
    obtain ⟨t,j,out⟩ := installRecord e z same (off := 104) (by decide) (by decide) qw pw
    exact ⟨t,first.append j,out⟩
  rw [if_neg empty] at pw
  rw [if_neg empty,if_neg empty]
  obtain ⟨x,j,qx,px⟩ := promoteRecord e qw pw
  obtain ⟨y,k,qy,py⟩ := samePromoted e hd z qx px
  by_cases duplicate : h.seq = d.extra
  · rw [if_pos duplicate] at py
    rw [if_pos duplicate,if_pos duplicate]
    obtain ⟨t,last,out⟩ := clearReturn e qy py
    exact ⟨t,first.append ((j.append k).append last),out⟩
  rw [if_neg duplicate] at py
  rw [if_neg duplicate,if_neg duplicate]
  obtain ⟨a',jump,q',p'⟩ := skipToFill e qy py
  obtain ⟨t,last,out⟩ := fillRecord e z (same.promoted e.geometry) q' p'
  exact ⟨t,first.append ((j.append k).append (jump.append last)),out⟩

def spareChangeLog (p : Buffers) (h : Prefix) (d : Controls) :=
  replaceSpareLog p ++ if h.seq = d.inUse then clearReturnLog p else fillLog p h

theorem changeSpare (e : Loaded load a) (hd : entries a = d)
    (z : Complete h a.b.stop) (q : Endpoint a load h d s .removeSpare) :
    ∃ t, Runs a (spareChangeLog a.b h d) s t ∧ Done 0 a
      (effect a.b (original a) h (Intent.removeSpare.result d h)) t := by
  obtain ⟨u,r,qu,pu⟩ := replaceSpare e hd z q.1 q.2
  unfold spareChangeLog
  simp only [Intent.result]
  by_cases same : h.seq = d.inUse
  · rw [if_neg (show ¬ h.seq ≠ d.inUse from fun ne => ne same)] at pu
    rw [if_pos same,if_pos same]
    obtain ⟨t,last,out⟩ := clearReturn e qu pu
    exact ⟨t,r.append last,out⟩
  rw [if_pos same] at pu
  rw [if_neg same,if_neg same]
  obtain ⟨t,last,out⟩ := fillRecord e z (PacketSame.refl _ _) qu pu
  exact ⟨t,r.append last,out⟩

def actionLog (p : Buffers) (h : Prefix) (d : Controls) : Intent → List Event
  | .protocol => protocolLog p
  | .limit => limitLog p
  | .keep _ => commitLog p
  | .removeCurrent => currentChangeLog p h d
  | .removeSpare => spareChangeLog p h d
  | .fillSpare => fillLog p h

theorem action (e : Loaded load a) (hd : entries a = d)
    (z : Complete h a.b.stop) {k : Intent} (q : Endpoint a load h d s k) :
    ∃ t, Runs a (actionLog a.b h d k) s t ∧ Done 0 a
      (effect a.b (original a) h (k.result d h)) t := by
  cases k with
  | protocol => exact protocolReturn e q
  | limit => exact limitReturn e q
  | keep id => exact keepReturn e q
  | removeCurrent => exact replaceCurrent e hd z q
  | removeSpare => exact changeSpare e hd z q
  | fillSpare => exact fillRecord e z (PacketSame.refl _ _) q.1 q.2

def handleLog (p : Buffers) (h : Prefix) (d : Controls) :=
  chooseLog p d h ++ actionLog p h d (intent d h)

theorem handle (e : Loaded load a) (hd : entries a = d) (q : Validated a load s h) :
    ∃ t, Runs a (handleLog a.b h d) s t ∧ Done 0 a
      (effect a.b (original a) h (decideFrame d h.seq h.prior)) t := by
  obtain ⟨u,r,qu⟩ := choose e hd q
  obtain ⟨t,b,out⟩ := action e hd (h := h) ⟨q.seqBound,q.fits⟩ qu
  rw [intent_result] at out
  exact ⟨t,r.append b,out⟩

end Quic.FrameNewCid.RISCV64
