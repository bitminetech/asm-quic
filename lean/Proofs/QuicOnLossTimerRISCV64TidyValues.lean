import Proofs.QuicOnLossTimerRISCV64TidySend
import Expected.QuicOnLossTimerRISCV64TidyCall
import Proofs.QuicRingTidyByteBridge
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {m : Bytes}
open Quic.RingTidy.RISCV64 (mappedLive)


theorem TidyStart.pointers (h : TidyStart a r n m s) :
    (tidyCall a s).metadata = a.b.connection + 2200 ∧
    (tidyCall a s).records = recordBase a.b r ∧
    (tidyCall a s).target = a.b.resume .linuxRV 2 := by
  simp only [tidyCall,reg,h.metadata,h.records,h.link]
  exact ⟨rfl,rfl,rfl⟩

theorem TidyStart.dimensions (e : Loaded load a) (h : TidyStart a r n m s) :
    ((tidyCall a s).capacity).toNat = r.capacity ∧ ((tidyCall a s).head).toNat = r.head ∧ ((tidyCall a s).count).toNat = n := by
  have g := e.geometry
  obtain ⟨_,cap,hd,num⟩ := h.shape.words g
  unfold RingTidy.RISCV64.Call.capacity RingTidy.RISCV64.Call.head RingTidy.RISCV64.Call.count
  rw [h.pointers.1,show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,BitVec.add_assoc,BitVec.add_assoc]
  refine ⟨?_,?_,?_⟩
  · have w := h.view.conn g (off := 2200) (by decide) (by decide)
    change (mappedBytes (mapping a s) (a.b.connection + 2200) 8).toNat = _
    exact (congrArg BitVec.toNat ((mappedWord (a := a) (s := s) w.fit rfl).trans w.value)).trans cap
  · have w := h.view.conn g (off := 2208) (by decide) (by decide)
    change (mappedBytes (mapping a s) (a.b.connection + 2208) 8).toNat = _
    exact (congrArg BitVec.toNat ((mappedWord (a := a) (s := s) w.fit rfl).trans w.value)).trans hd
  · have w := h.view.conn g (off := 2216) (by decide) (by decide)
    change (mappedBytes (mapping a s) (a.b.connection + 2216) 8).toNat = _
    exact (congrArg BitVec.toNat ((mappedWord (a := a) (s := s) w.fit rfl).trans w.value)).trans num

theorem TidyStart.live (e : Loaded load a) (h : TidyStart a r n m s) (j : Nat) (hj : j < r.capacity) :
    mappedLive (mapping a s) (recordBase a.b r) j = recordLive a.b r m j := by
  have fit : (infoWord a.b r j).toNat + 8 ≤ 2^64 :=
    subvalid e.geometry.state (h.shape.address e.geometry hj).1
  have same := trim_live h.shape e.geometry h.view hj
  change ((mappedBytes (mapping a s) (infoWord a.b r j) 8 >>> (24 : Nat)) &&& 1 != 0) = _
  have low (w : Address) : (w &&& 1 != 0) = w.getLsbD 0 := RingTidy.mask_bit w 0 (by decide)
  rw [mappedWord fit rfl,same,low,BitVec.getLsbD_ushiftRight]
  rfl

theorem TidyStart.result (e : Loaded load a) (h : TidyStart a r n m s) :
    (tidyCall a s).finalHead = BitVec.ofNat 64 (trimmed a.b r n m).1 ∧
    (tidyCall a s).finalCount = BitVec.ofNat 64 (trimmed a.b r n m).2 := by
  obtain ⟨cap,hd,num⟩ := h.dimensions e
  have eq := trimmed_eq a.b r n m h.shape.first (h.live e)
  rw [RingTidy.RISCV64.Call.finalHead,RingTidy.RISCV64.Call.finalCount,h.pointers.2.1,cap,hd,num,← eq]
  exact ⟨rfl,rfl⟩

end Quic.OnLossTimer.RISCV64
