import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Admission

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

def selectFloorLog (p : Buffers) (d : Controls) (h : Prefix) :=
  testFloorLog p ++ if d.floor ≤ h.prior then [] else raiseFloorLog p

theorem selectFloor (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (z : Complete h a.b.stop) (q : Retirement a h d s) (pc : At (a := a) load s 184) :
    ∃ t, Runs a (selectFloorLog a.b d h) s t ∧ Floored a h d t ∧
      At (a := a) load t 190 := by
  obtain ⟨u,r,qu,pu⟩ := testFloor e hd z q pc
  unfold selectFloorLog
  by_cases le : d.floor ≤ h.prior
  · rw [if_pos le] at pu
    rw [if_pos le,List.append_nil]
    exact ⟨u,r,qu.floorReady le,pu⟩
  rw [if_neg le] at pu
  rw [if_neg le]
  obtain ⟨t,b,qt,pt⟩ := raiseFloor e le qu pu
  exact ⟨t,r.append b,qt,pt⟩

def chooseLog (p : Buffers) (d : Controls) (h : Prefix) :=
  loadCheckLengthLog p ++ zeroCIDLog p ++ if d.length = 0 then [] else
  loadRetirementLog p ++ selectFloorLog p d h ++ loadChoicesLog p ++ sequenceLog p d h

theorem choose (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d)
    (q : Validated a load s h) :
    ∃ t, Runs a (chooseLog a.b d h) s t ∧ Endpoint a load h d t (intent d h) := by
  have z : Complete h a.b.stop := ⟨q.seqBound,q.fits⟩
  obtain ⟨u,r,qu,pu⟩ := loadCheckLength e (h := h) q.state q.pc
  rw [hd] at qu
  obtain ⟨v,b,qv,pv⟩ := zeroCID e hd z qu pu
  unfold chooseLog intent
  by_cases none : d.length = 0
  · rw [if_pos none] at pv
    rw [if_pos none,List.append_nil,if_pos none]
    exact ⟨v,r.append b,qv,pv⟩
  rw [if_neg none] at pv
  rw [if_neg none,if_neg none]
  rw [← hd] at qv
  obtain ⟨w,c,qw,pw⟩ := loadRetirement e qv pv
  rw [hd] at qw
  obtain ⟨x,k,qx,px⟩ := selectFloor e hd z qw pw
  rw [← hd] at qx
  obtain ⟨y,j,qy,py⟩ := loadChoices e qx px
  rw [hd] at qy
  obtain ⟨t,g,out⟩ := sequenceChoice e hd z qy py
  exact ⟨t,(r.append b).append (((c.append k).append j).append g),out⟩

end Quic.FrameNewCid.RISCV64
