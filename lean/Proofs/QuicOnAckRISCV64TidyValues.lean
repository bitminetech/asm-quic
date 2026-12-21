import Proofs.QuicRingTidyByteBridge
import Proofs.QuicOnAckRISCV64AtTidy
import Expected.QuicOnAckRISCV64TidyEnv

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {origin : RAMMachine}
open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {slots : List (Nat × Address)} {t : RAMMachine}

open Quic.RingTidy.RISCV64 (mappedLive)


theorem TidyStart.pointers (h : TidyStart a r n m slots s) :
    (tidyCall a s).metadata = a.b.connection + 2200 ∧
    (tidyCall a s).records = recordBase a.b r ∧
    (tidyCall a s).target = resume a.b .tidy := by
  simp only [tidyCall,reg,h.metadata,h.records,h.link]
  exact ⟨rfl,rfl,rfl⟩

theorem TidyStart.dimensions (e : Loaded l a) (h : TidyStart a r n m slots s) :
    ((tidyCall a s).capacity).toNat = r.capacity ∧ ((tidyCall a s).head).toNat = r.head ∧ ((tidyCall a s).count).toNat = n := by
  have g := e.geometry
  have cap := h.shape.cap
  have hd := h.shape.head
  have num := h.shape.size
  unfold RingTidy.RISCV64.Call.capacity RingTidy.RISCV64.Call.head RingTidy.RISCV64.Call.count
  rw [h.pointers.1,show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,BitVec.add_assoc,BitVec.add_assoc]
  refine ⟨?_,?_,?_⟩
  · have hit := g.connHit (d := 2200) (n := 8) (by decide) (by decide)
    change (mappedBytes (mapping a s) (a.b.connection + 2200) 8).toNat = _
    exact (congrArg BitVec.toNat ((mappedWord (a := a) (s := s) (subvalid g.state hit) rfl).trans (h.bank.stateWord g hit))).trans cap
  · have hit := g.connHit (d := 2208) (n := 8) (by decide) (by decide)
    change (mappedBytes (mapping a s) (a.b.connection + 2208) 8).toNat = _
    exact (congrArg BitVec.toNat ((mappedWord (a := a) (s := s) (subvalid g.state hit) rfl).trans (h.bank.stateWord g hit))).trans hd
  · have hit := g.connHit (d := 2216) (n := 8) (by decide) (by decide)
    change (mappedBytes (mapping a s) (a.b.connection + 2216) 8).toNat = _
    exact (congrArg BitVec.toNat ((mappedWord (a := a) (s := s) (subvalid g.state hit) rfl).trans (h.bank.stateWord g hit))).trans num

theorem TidyStart.recordBit (e : Loaded l a) (h : TidyStart a r n m slots s) (j : Nat) (hj : j < r.capacity) :
    mappedLive (mapping a s) (recordBase a.b r) j = recordLive a.b r m j := by
  have fit : (infoWord a.b r j).toNat + 8 ≤ 2^64 :=
    subvalid e.geometry.state (h.shape.address e.geometry hj).1
  have same := h.bank.stateWord e.geometry (h.shape.address e.geometry hj).1
  change ((mappedBytes (mapping a s) (infoWord a.b r j) 8 >>> (24 : Nat)) &&& 1 != 0) = _
  have low (w : Address) : (w &&& 1 != 0) = w.getLsbD 0 := RingTidy.mask_bit w 0 (by decide)
  rw [mappedWord fit rfl,same,low,BitVec.getLsbD_ushiftRight]
  rfl

theorem TidyStart.result (e : Loaded l a) (h : TidyStart a r n m slots s) :
    (tidyCall a s).finalHead = BitVec.ofNat 64 (trimmed a.b r n m).1 ∧
    (tidyCall a s).finalCount = BitVec.ofNat 64 (trimmed a.b r n m).2 := by
  obtain ⟨cap,hd,num⟩ := h.dimensions e
  have eq := trimmed_eq a.b r n m (h.shape.start h.nonempty) (h.recordBit e)
  rw [RingTidy.RISCV64.Call.finalHead,RingTidy.RISCV64.Call.finalCount,h.pointers.2.1,cap,hd,num,← eq]
  exact ⟨rfl,rfl⟩

end Quic.OnAck.RISCV64
