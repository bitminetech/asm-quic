import Proofs.QuicRingTidyByteBridge
import Proofs.QuicOnAckX86AtTidy
import Expected.QuicOnAckX86TidyEnv

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.TPWrite.X86_64 (read_word)
open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {slots : List (Nat × Address)} {t : Cpu}

open Quic.RingTidy.X86_64 (capacity initialHead initialCount slotAddress slotLive referenceHead referenceCount)

theorem TidyStart.dimensions (e : Loaded l a) (h : TidyStart a r n m slots s) :
    (Quic.RingTidy.X86_64.capacity s).toNat = r.capacity ∧ (initialHead s).toNat = r.head ∧ (initialCount s).toNat = n := by
  have g := e.geometry
  have cap := h.shape.cap
  have hd := h.shape.head
  have num := h.shape.size
  unfold Quic.RingTidy.X86_64.capacity initialHead initialCount
  rw [h.metadata,BitVec.add_assoc,BitVec.add_assoc]
  refine ⟨?_,?_,?_⟩
  · have hit := g.connHit (d := 2200) (n := 8) (by decide) (by decide)
    change (s.mem.readSize .q (a.b.connection + 2200)).toNat = _
    exact (congrArg BitVec.toNat ((read_word s.mem (a.b.connection + 2200) (subvalid g.state hit)).trans (h.bank.stateWord g hit))).trans cap
  · have hit := g.connHit (d := 2208) (n := 8) (by decide) (by decide)
    change (s.mem.readSize .q (a.b.connection + 2208)).toNat = _
    exact (congrArg BitVec.toNat ((read_word s.mem (a.b.connection + 2208) (subvalid g.state hit)).trans (h.bank.stateWord g hit))).trans hd
  · have hit := g.connHit (d := 2216) (n := 8) (by decide) (by decide)
    change (s.mem.readSize .q (a.b.connection + 2216)).toNat = _
    exact (congrArg BitVec.toNat ((read_word s.mem (a.b.connection + 2216) (subvalid g.state hit)).trans (h.bank.stateWord g hit))).trans num

theorem TidyStart.address (h : TidyStart a r n m slots s) :
    slotAddress s = infoWord a.b r := by
  funext j
  rw [slotAddress,h.records,BitVec.add_comm (BitVec.ofNat 64 j <<< (7 : Nat))];rfl

theorem TidyStart.recordBit (e : Loaded l a) (h : TidyStart a r n m slots s) (j : Nat) (hj : j < r.capacity) :
    slotLive s j = recordLive a.b r m j := by
  have fit : (infoWord a.b r j).toNat + 8 ≤ 2^64 :=
    subvalid e.geometry.state (h.shape.address e.geometry hj).1
  have same := h.bank.stateWord e.geometry (h.shape.address e.geometry hj).1
  rw [slotLive,h.address,read_word _ _ fit,same]
  exact RingTidy.mask_bit _ 24 (by decide)

theorem TidyStart.result (e : Loaded l a) (h : TidyStart a r n m slots s) :
    referenceHead s = BitVec.ofNat 64 (trimmed a.b r n m).1 ∧
    referenceCount s = BitVec.ofNat 64 (trimmed a.b r n m).2 := by
  obtain ⟨cap,hd,num⟩ := h.dimensions e
  have eq := trimmed_eq a.b r n m (h.shape.start h.nonempty) (h.recordBit e)
  rw [referenceHead,referenceCount,cap,hd,num,← eq]
  exact ⟨rfl,rfl⟩

end Quic.OnAck.X86_64
