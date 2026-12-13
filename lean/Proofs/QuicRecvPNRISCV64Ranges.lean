import Proofs.QuicRecvPNRISCV64Start
import Proofs.QuicRecvPNReference

noncomputable section
namespace Quic.RecvPN.RISCV64
open Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 950000

def slot (g : Guest) (i : Nat) : Address := addr g.layout.space.base (80 + 16 * i)
def lowerWord (g : Guest) (i : Nat) : Address := liveWord g g.machine (slot g i)
def upperWord (g : Guest) (i : Nat) : Address := liveWord g g.machine (addr (slot g i) 8)

def machineRanges (g : Guest) : List Range :=
  decode (entryBytes g) g.layout.space.base.toNat (machineCount g).toNat

theorem rangesLength (g : Guest) : (machineRanges g).length = (machineCount g).toNat := by
  simp [machineRanges, decode]

theorem slotsAddress {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (i h : Nat) (bound : i < 12) (half : h ≤ 8) :
    (addr (slot g i) h).toNat = slotAddress g.layout.space.base.toNat i + h := by
  have valid := spaceSizeBound loaded
  change g.layout.space.base.toNat + 496 ≤ 2^64 at valid
  rw [slot, addrPlus, addrNat _ _ (by omega)]
  simp [slotAddress, rangesOffset, Nat.add_assoc]

theorem slotsZero {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) (i : Nat) (bound : i < 12) :
    (slot g i).toNat = slotAddress g.layout.space.base.toNat i := by
  simpa [addr] using slotsAddress loaded i 0 bound (by decide)

theorem slotRead {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (i h : Nat) (idx : i < 12) (half : h = 0 ∨ h = 8) : MayRead g (addr (slot g i) h) := by
  rw [slot, addrPlus]
  exact spaceRead loaded _ (by rcases half with rfl | rfl <;> omega) (by unfold spaceSize; rcases half with rfl | rfl <;> omega)

theorem slotWrite {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (i h : Nat) (idx : i < 12) (half : h = 0 ∨ h = 8) : MayWrite g (addr (slot g i) h) := by
  rw [slot, addrPlus]
  exact spaceWrite loaded _ (by rcases half with rfl | rfl <;> omega) (by unfold spaceSize; rcases half with rfl | rfl <;> omega)

theorem wordSlotUnchanged {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) {s : RAMMachine}
    (outside : outsideFrame g s) (i h : Nat) (idx : i < 12) (half : h = 0 ∨ h = 8) :
    liveWord g s (addr (slot g i) h) = liveWord g g.machine (addr (slot g i) h) := by
  apply liveWordCongr
  intro k lane
  have fit : Fits g.layout.spaceRegion (addr (slot g i) h) 8 := by
    rw [slot, addrPlus]
    exact (spaceWord loaded _ (by rcases half with rfl | rfl <;> omega)
      (by unfold spaceSize; rcases half with rfl | rfl <;> omega)).2
  exact outside _ (outsideDataWord loaded (widenSpaceFits loaded fit) (by simp) k lane)

theorem rangeWordsAt {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (legal : (machineCount g).toNat ≤ 12) {i : Nat} (idx : i < (machineRanges g).length) :
    (machineRanges g)[i].lo = (lowerWord g i).toNat ∧ (machineRanges g)[i].hi = (upperWord g i).toNat := by
  have bound : i < 12 := by rw [rangesLength] at idx; omega
  have size := spaceSizeBound loaded
  change g.layout.space.base.toNat + 496 ≤ 2^64 at size
  have lo := slotsZero loaded i bound
  have hi := slotsAddress loaded i 8 bound (by decide)
  have w0 := wordReadBytes g g.machine (slot g i) (by
    rw [lo]; unfold slotAddress rangesOffset; omega)
  have w1 := wordReadBytes g g.machine (addr (slot g i) 8) (by
    rw [hi]; unfold slotAddress rangesOffset; omega)
  rw [lo] at w0
  rw [hi] at w1
  simp only [machineRanges, decode, List.getElem_map, List.getElem_range, decodeRange]
  exact ⟨w0.symm, w1.symm⟩

theorem canonicalRanges {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (legal : (machineCount g).toNat ≤ 12) : Canonical (machineRanges g) := by
  have valid := loaded.valid.2
  change (readWord (entryBytes g) (g.layout.space.base.toNat + 72) ≤ capacity →
    Canonical (decode (entryBytes g) g.layout.space.base.toNat (readWord (entryBytes g) (g.layout.space.base.toNat + 72)))) at valid
  rw [← initialCount loaded] at valid
  exact valid legal

theorem packetDomain {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) : (machinePacket g).toNat < pnLimit := by
  rw [initialPacket loaded]
  exact loaded.valid.1

theorem successorWord (value pn : Address) (hi : value.toNat < pnLimit) :
    value + (1 : Address) = pn ↔ value.toNat + 1 = pn.toNat := by
  have max : value.toNat + 1 < 2^64 := by unfold pnLimit at hi; omega
  rw [BitVec.toNat_eq (x := value + (1 : Address)), BitVec.toNat_add]
  change (value.toNat + 1) % 2^64 = pn.toNat ↔ _
  rw [Nat.mod_eq_of_lt max]

theorem predecessorWord (pn lo : Address) (lt : pn.toNat < lo.toNat) :
    pn = lo - (1 : Address) ↔ pn.toNat + 1 = lo.toNat := by
  have bound : (1#64).toNat ≤ lo.toNat := by change 1 ≤ lo.toNat; omega
  change pn = lo - 1#64 ↔ _
  rw [BitVec.toNat_eq (x := pn), BitVec.toNat_sub_of_le bound]
  change (pn.toNat = lo.toNat-1) ↔ _
  omega

end Quic.RecvPN.RISCV64
