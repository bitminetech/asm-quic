import Proofs.QuicOnLossTimerX86TidySend
import Expected.QuicRingTidyX86Trace
import Proofs.QuicRingTidyByteBridge
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {m : Bytes}
open Quic.RingTidy.X86_64 (capacity initialHead initialCount slotAddress slotLive referenceHead referenceCount)

theorem TidyStart.dimensions (e : Loaded load a) (h : TidyStart a r n m s) :
    (capacity s).toNat = r.capacity ∧ (initialHead s).toNat = r.head ∧ (initialCount s).toNat = n := by
  have g := e.geometry
  obtain ⟨_,cap,hd,num⟩ := h.shape.words g
  unfold capacity initialHead initialCount
  rw [h.metadata,BitVec.add_assoc,BitVec.add_assoc]
  refine ⟨?_,?_,?_⟩
  · have w := h.view.conn g (off := 2200) (by decide) (by decide)
    change (s.mem.readSize .q (a.b.connection + 2200)).toNat = _
    exact (congrArg BitVec.toNat ((read_word s.mem (a.b.connection + 2200) w.fit).trans w.value)).trans cap
  · have w := h.view.conn g (off := 2208) (by decide) (by decide)
    change (s.mem.readSize .q (a.b.connection + 2208)).toNat = _
    exact (congrArg BitVec.toNat ((read_word s.mem (a.b.connection + 2208) w.fit).trans w.value)).trans hd
  · have w := h.view.conn g (off := 2216) (by decide) (by decide)
    change (s.mem.readSize .q (a.b.connection + 2216)).toNat = _
    exact (congrArg BitVec.toNat ((read_word s.mem (a.b.connection + 2216) w.fit).trans w.value)).trans num

theorem TidyStart.address (h : TidyStart a r n m s) :
    slotAddress s = infoWord a.b r := by
  funext j
  rw [slotAddress,h.records,BitVec.add_comm (BitVec.ofNat 64 j <<< (7 : Nat))];rfl

theorem TidyStart.live (e : Loaded load a) (h : TidyStart a r n m s) (j : Nat) (hj : j < r.capacity) :
    slotLive s j = recordLive a.b r m j := by
  have fit : (infoWord a.b r j).toNat + 8 ≤ 2^64 :=
    subvalid e.geometry.state (h.shape.address e.geometry hj).1
  have same := trim_live h.shape e.geometry h.view hj
  rw [slotLive,h.address,read_word _ _ fit,same]
  exact RingTidy.mask_bit _ 24 (by decide)

theorem TidyStart.result (e : Loaded load a) (h : TidyStart a r n m s) :
    referenceHead s = BitVec.ofNat 64 (trimmed a.b r n m).1 ∧
    referenceCount s = BitVec.ofNat 64 (trimmed a.b r n m).2 := by
  obtain ⟨cap,hd,num⟩ := h.dimensions e
  have eq := trimmed_eq a.b r n m h.shape.first (h.live e)
  rw [referenceHead,referenceCount,cap,hd,num,← eq]
  exact ⟨rfl,rfl⟩

end Quic.OnLossTimer.X86_64
