import Proofs.QuicStreamReadRVLoop

noncomputable section
namespace Quic.StreamRead.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def arenaExtentWord (l : Load .linuxRV) (s : Guest) : Word := read64 s (key l s).extents
def offsetWord (l : Load .linuxRV) (s : Guest) : Word := read64 s (key l s).request
def highWord (l : Load .linuxRV) (s : Guest) : Word := read64 s (address (key l s).stream 96)
def lowWord (l : Load .linuxRV) (s : Guest) : Word := read64 s (address (key l s).stream 88)
def headWord (l : Load .linuxRV) (s : Guest) : Word := read64 s (address (key l s).stream 72)

def initialBound (l : Load .linuxRV) (s : Guest) : Word := arenaExtentWord l s - 16
def initialRemaining (l : Load .linuxRV) (s : Guest) : Word := highWord l s - offsetWord l s + (offsetWord l s - lowWord l s)
def initialSkip (l : Load .linuxRV) (s : Guest) : Word := offsetWord l s - lowWord l s
def initialDst (l : Load .linuxRV) (s : Guest) : Word := (key l s).dst + capacityStart l s

theorem limitCheck (value : Word) : value >>> 62 = 0#64 ↔ value.toNat < streamLimit := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change value.toNat / 2^62 = 0 ↔ value.toNat < streamLimit
  simp [Nat.div_eq_zero_iff, streamLimit]

theorem setupShape (l : Load .linuxRV) (s : Guest) :
    setupValid l s ↔ highWord l s >>> 62 = 0 ∧ offsetWord l s ≤ highWord l s ∧
      capacityCount l s ≤ highWord l s - offsetWord l s ∧ lowWord l s ≤ offsetWord l s ∧
      initialRemaining l s ≤ arenaExtentWord l s ∧ 16 ≤ arenaExtentWord l s := by
  unfold setupValid
  simp only [address_zero, Classical.not_not, BitVec.not_lt, arenaExtentWord, offsetWord, highWord,
    lowWord, initialRemaining]

theorem queueArithmetic (hi lo off : Word) (before : off ≤ hi) (after : lo ≤ off) :
    ((hi-off)+(off-lo)).toNat = hi.toNat-lo.toNat := by
  have available := BitVec.toNat_sub_of_le before
  have skip := BitVec.toNat_sub_of_le after
  change off.toNat ≤ hi.toNat at before
  change lo.toNat ≤ off.toNat at after
  have width := hi.isLt
  rw [BitVec.toNat_add_of_lt (by omega), available, skip]
  omega

theorem setupFit (l : Load .linuxRV) (s : Guest) :
    setupValid l s ↔ queueFits (key l s).values (key l s).queue ∧ 16 ≤ (key l s).values.arenaExtent := by
  let k := key l s
  let hi := highWord l s
  let lo := lowWord l s
  let off := offsetWord l s
  let n := capacityCount l s
  let a := arenaExtentWord l s
  change setupValid l s ↔ queueFits k.values k.queue ∧ 16 ≤ k.values.arenaExtent
  rw [setupShape]
  change (hi >>> 62 = 0 ∧ off ≤ hi ∧ n ≤ hi-off ∧ lo ≤ off ∧ (hi-off)+(off-lo) ≤ a ∧ 16 ≤ a) ↔ _
  change _ ↔ (lo.toNat ≤ off.toNat ∧ off.toNat + n.toNat ≤ hi.toNat ∧
    hi.toNat < streamLimit ∧ hi.toNat - lo.toNat ≤ a.toNat) ∧ 16 ≤ a.toNat
  constructor
  · rintro ⟨limit, order, enough, after, arena, minArena⟩
    have avail := BitVec.toNat_sub_of_le order
    have total := queueArithmetic hi lo off order after
    change n.toNat ≤ (hi-off).toNat at enough
    change off.toNat ≤ hi.toNat at order
    change lo.toNat ≤ off.toNat at after
    change ((hi-off)+(off-lo)).toNat ≤ a.toNat at arena
    change 16 ≤ a.toNat at minArena
    exact ⟨⟨after, by omega, (limitCheck _).mp limit, by omega⟩, minArena⟩
  · rintro ⟨⟨after, enough, limit, arena⟩, minArena⟩
    have order : off ≤ hi := by change off.toNat ≤ hi.toNat; omega
    have fresh : lo ≤ off := after
    have avail := BitVec.toNat_sub_of_le order
    have total := queueArithmetic hi lo off order fresh
    refine ⟨(limitCheck _).mpr limit, order, ?_, fresh, ?_, minArena⟩
    · change n.toNat ≤ (hi-off).toNat
      have b : off.toNat ≤ hi.toNat := order
      omega
    · change ((hi-off)+(off-lo)).toNat ≤ a.toNat
      omega

theorem setupRemaining (l : Load .linuxRV) (s : Guest) (valid : setupValid l s) :
    (initialRemaining l s).toNat = (key l s).queue.written - (key l s).queue.base := by
  have v := (setupShape l s).mp valid
  exact queueArithmetic _ _ _ v.2.1 v.2.2.2.1

theorem setupSkip (l : Load .linuxRV) (s : Guest) (valid : setupValid l s) :
    (initialSkip l s).toNat = (key l s).values.offset - (key l s).queue.base := by
  exact BitVec.toNat_sub_of_le ((setupShape l s).mp valid).2.2.2.1

theorem setupBound (l : Load .linuxRV) (s : Guest) (valid : setupValid l s) :
    (key l s).values.arenaExtent = (initialBound l s).toNat + 16 := by
  have enough := ((setupShape l s).mp valid).2.2.2.2.2
  have sub := BitVec.toNat_sub_of_le enough
  change (arenaExtentWord l s).toNat = (arenaExtentWord l s - 16).toNat + 16
  change 16 ≤ (arenaExtentWord l s).toNat at enough
  change (arenaExtentWord l s - 16).toNat = (arenaExtentWord l s).toNat - 16 at sub
  omega

theorem dstStart (l : Load .linuxRV) (s : Guest) (fit : destinationFits (key l s).values) :
    initialDst l s = (destination (key l s)).base := by
  have region : destination (key l s) =
      ⟨address (key l s).dst (key l s).values.destinationStart, (key l s).values.count⟩ := if_pos fit
  rw [region]
  change (key l s).dst + capacityStart l s = address (key l s).dst (capacityStart l s).toNat
  simp [address]

theorem setupCursor {l : Load .linuxRV} {s : Guest} {m : RAMMachine}
    (setup : SetupResult l s m) (valid : setupValid l s) :
    Cursor l s m (initialBound l s) (initialRemaining l s) (headWord l s)
      (initialDst l s) (initialSkip l s) (capacityCount l s) := by
  refine ⟨setup.info, ?_, setup.arena valid, ?_, setupBound l s valid, ?_, setup.head valid,
    setup.dst valid, ?_, setup.count valid⟩
  · simpa only [if_pos valid] using setup.pc
  · simpa only [initialBound, arenaExtentWord, address_zero] using setup.bound valid
  · simpa only [initialRemaining, offsetWord, highWord, lowWord, address_zero] using setup.remaining valid
  · simpa only [initialSkip, offsetWord, lowWord, address_zero] using setup.skip valid

def invocationTrace (l : Load .linuxRV) (s : Guest) : List Access :=
  let k := key l s
  capacityTrace l s ++
    if ¬ destinationFits k.values then retTrace l.actualEntry 184
    else if k.values.count = 0 then retTrace l.actualEntry 188
    else setupTrace l s ++
      if setupValid l s then
        loopTrace l s (initialBound l s) (initialRemaining l s) (headWord l s)
          (initialDst l s) (initialSkip l s) (capacityCount l s)
      else retTrace l.actualEntry 180

end Quic.StreamRead.RISCV64
