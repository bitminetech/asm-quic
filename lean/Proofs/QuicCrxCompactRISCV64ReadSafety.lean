import Proofs.QuicCrxCompactRISCV64FirstGuard

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem slotFits (entry : Entered machine l s) (small : (countWord l s).toNat ≤ 4)
    (n : Nat) (activeSlot : n < (countWord l s).toNat) (off : Nat) (bound : off ≤ 8)
    (kind : Quic.Put24.Contract.Access) :
    FitsLive (active (machine.byte s) (key l s)) ⟨kind, offset (slot l s n) off, 8⟩ := by
  let k := key l s
  let region := active (machine.byte s) k
  have size : region.size = 16 * (countWord l s).toNat := by
    change 16 * (if (countWord l s).toNat ≤ 4 then (countWord l s).toNat else 0) = _
    rw [if_pos small]
  have valid : region.Valid := by
    have space := entry.2.1.spaceValid
    change k.space.toNat + 496 ≤ 2^64 at space
    unfold Region.Valid
    rw [size]
    change (offset k.space 424).toNat + 16 * (countWord l s).toNat ≤ 2^64
    rw [offsetNat _ _ (by omega)]
    omega
  have inside := offsetFits region valid (16*n+off) 8 (by rw [size];omega) (by decide) kind
  change FitsLive region ⟨kind, offset (offset k.space rangesOffset) (16*n+off), 8⟩ at inside
  rw [offsetAdd, ← Nat.add_assoc, ← offsetAdd] at inside
  exact inside

theorem slotReadSafe (entry : Entered machine l s) (small : (countWord l s).toNat ≤ 4)
    (n : Nat) (activeSlot : n < (countWord l s).toNat) (off : Nat) (bound : off ≤ 8)
    (i : Nat) (site : i ∈ offsets) :
    Safe .linuxRV machine.image (machine.byte s) (key l s)
      (readAt l.actualEntry i (offset (slot l s n) off) 8) := by
  refine ⟨rfl,fetchFits entry i site,?_⟩
  intro e member
  simp only [readAt, List.mem_singleton] at member
  subst e
  exact .inr (.inl (slotFits entry small n activeSlot off bound .read))

def headTrace (l : Load .linuxRV) (s : Guest) :=
  firstReads l s ++ (firstChecks l s).1.map (plain l.actualEntry)

theorem headSafe (entry : Entered machine l s) (small : (countWord l s).toNat ≤ 4)
    (pos : 0 < (countWord l s).toNat) (o : Observation) (mem : o ∈ headTrace l s) :
    Safe .linuxRV machine.image (machine.byte s) (key l s) o := by
  rcases List.mem_append.mp mem with mem | mem
  · simp only [firstReads,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact idleSafe entry 28 (by decide +kernel)
    · simpa only [offsetZero] using slotReadSafe entry small 0 pos 0 (by decide) 32 (by decide +kernel)
    · exact slotReadSafe entry small 0 pos 8 (by decide) 36 (by decide +kernel)
  · obtain ⟨i,site,rfl⟩ := List.mem_map.mp mem
    exact idleSafe entry i ((firstSites _ _ _).2.1 i site)

theorem headBound (l : Load .linuxRV) (s : Guest) : (headTrace l s).length ≤ 7 := by
  have len := (firstSites (lowWord l s 0) (highWord l s 0) (takenWord l s)).1
  simp only [headTrace,firstChecks,List.length_append,List.length_map]
  change 3 + _ ≤ 7
  omega

end Quic.CrxCompact.RISCV64
