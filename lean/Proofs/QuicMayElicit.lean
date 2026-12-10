import Expected.QuicMayElicit

namespace Quic.MayElicit

def flagWord (flag : Bool) : Word := if flag then 1 else 0

/-- On x86-64 and ARM64 the carry comes from the 65th sum bit. -/
def flagsWindow (flight window : Word) : Bool :=
  let carry := decide (2^64 ≤ flight.toNat + 1200)
  !carry && (flight + 1200).ule window

/-- RV64GC computes the wrapped sum and detects wrap with SLTU. -/
def riscvWindow (flight window : Word) : Bool :=
  let sum := flight + 1200
  !(sum.ult flight || window.ult sum)

def x86Gate (input : Input) (ring : Word) : Word :=
  let refs := flagWord (input.referenceCount.toBitVec.ult 6) |||
    flagWord (input.needsReference.toBitVec == 0)
  let already := flagWord ((input.packetFlags.toBitVec &&& 2#64) != 0)
  let probe := flagWord ((input.spaceFlags.toBitVec &&& 8#64) != 0)
  let room := flagWord (flagsWindow input.inFlight.toBitVec input.congestionWindow.toBitVec)
  (refs &&& (already ||| probe ||| room)) &&& ring

def armGate (input : Input) (ring : Word) : Word :=
  let refs := flagWord (input.referenceCount.toBitVec.ult 6) |||
    flagWord (input.needsReference.toBitVec == 0)
  let already := flagWord ((input.packetFlags.toBitVec &&& 2#64) != 0)
  let probe := flagWord ((input.spaceFlags.toBitVec &&& 8#64) != 0)
  let room := flagWord (flagsWindow input.inFlight.toBitVec input.congestionWindow.toBitVec)
  ((already ||| probe ||| room) &&& refs) &&& ring

def riscvGate (input : Input) (ring : Word) : Word :=
  let refs := flagWord (input.referenceCount.toBitVec.ult 6) |||
    flagWord (input.needsReference.toBitVec == 0)
  let bypass := flagWord (((input.packetFlags.toBitVec &&& 2#64) |||
    (input.spaceFlags.toBitVec &&& 8#64)) != 0)
  let room := flagWord (riscvWindow input.inFlight.toBitVec input.congestionWindow.toBitVec)
  (refs &&& (bypass ||| room)) &&& ring

private theorem wrappedNat (flight : Word) :
    (flight + 1200).toNat = (flight.toNat + 1200) % 2^64 := by
  simp [BitVec.toNat_add]

private theorem riscvWindow_eq (flight window : Word) :
    riscvWindow flight window = decide (flight.toNat + 1200 ≤ window.toNat) := by
  rw [riscvWindow, BitVec.ult, BitVec.ult, wrappedNat]
  have hf := flight.isLt
  have hw := window.isLt
  by_cases h : flight.toNat + 1200 < 2^64
  · rw [Nat.mod_eq_of_lt h]
    have nowrap : ¬flight.toNat + 1200 < flight.toNat := by omega
    simp only [nowrap, decide_false, Bool.false_or, Bool.not_eq_eq_eq_not]
    simp [← decide_not]
  · have hm : (flight.toNat + 1200) % 2^64 = flight.toNat + 1200 - 2^64 := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have overflow : (flight.toNat + 1200) % 2^64 < flight.toNat := by omega
    have tooLarge : ¬ flight.toNat + 1200 ≤ window.toNat := by omega
    simp [overflow, tooLarge]

private theorem flagsWindow_same (flight window : Word) :
    flagsWindow flight window = riscvWindow flight window := by
  rw [riscvWindow_eq, flagsWindow, BitVec.ule, wrappedNat]
  have hw := window.isLt
  by_cases h : flight.toNat + 1200 < 2^64
  · have carry : ¬2^64 ≤ flight.toNat + 1200 := by omega
    simp [carry, Nat.mod_eq_of_lt h]
  · have carry : 2^64 ≤ flight.toNat + 1200 := by omega
    have tooLarge : ¬flight.toNat + 1200 ≤ window.toNat := by omega
    simp [carry, tooLarge]

private theorem bitwiseGate_correct (input : Input) (ring : Word) (h : RingCutpoint input ring) :
    x86Gate input ring = (decisionWord input).toBitVec := by
  have hw := (flagsWindow_same input.inFlight.toBitVec input.congestionWindow.toBitVec).trans
    (riscvWindow_eq input.inFlight.toBitVec input.congestionWindow.toBitVec)
  unfold RingCutpoint at h
  rw [x86Gate, hw, h]
  unfold decisionWord allowed Quic.RingFree.available
  have noRefEq : input.needsReference.toBitVec = 0#64 ↔ input.needsReference = 0 :=
    UInt64.toBitVec_inj
  have packetEq : input.packetFlags.toBitVec &&& 2#64 = 0#64 ↔ input.packetFlags &&& 2 = 0 :=
    UInt64.toBitVec_inj
  have probeEq : input.spaceFlags.toBitVec &&& 8#64 = 0#64 ↔ input.spaceFlags &&& 8 = 0 :=
    UInt64.toBitVec_inj
  by_cases ringFree : input.sentCount.toNat < input.sentCapacity.toNat <;>
    by_cases noReference : input.needsReference = 0 <;>
    by_cases refFree : input.referenceCount.toNat < 6 <;>
    by_cases already : input.packetFlags &&& 2 = 0 <;>
    by_cases probe : input.spaceFlags &&& 8 = 0 <;>
    by_cases room : input.inFlight.toNat + 1200 ≤ input.congestionWindow.toNat <;>
    simp [BitVec.ult, flagWord, ringFree, noReference, refFree, already, probe, room,
      noRefEq, packetEq, probeEq]

theorem x86_dataflow : Expected x86Gate := bitwiseGate_correct

theorem arm_dataflow : Expected armGate := by
  intro input ring cut
  have same : armGate input ring = x86Gate input ring := by
    simp [armGate, x86Gate, BitVec.and_comm]
  exact same.trans (x86_dataflow input ring cut)

theorem riscv_dataflow : Expected riscvGate := by
  intro input ring cut
  have same : riscvGate input ring = x86Gate input ring := by
    simp only [riscvGate, x86Gate, flagsWindow_same]
    have bypass : flagWord (((input.packetFlags.toBitVec &&& 2#64) |||
      (input.spaceFlags.toBitVec &&& 8#64)) != 0) =
      flagWord ((input.packetFlags.toBitVec &&& 2#64) != 0) |||
      flagWord ((input.spaceFlags.toBitVec &&& 8#64) != 0) := by
      have zero := BitVec.or_eq_zero_iff (x := input.packetFlags.toBitVec &&& 2#64)
        (y := input.spaceFlags.toBitVec &&& 8#64)
      unfold flagWord
      by_cases ha : (input.packetFlags.toBitVec &&& 2#64) = 0#64 <;>
        by_cases hb : (input.spaceFlags.toBitVec &&& 8#64) = 0#64 <;> simp [zero, ha, hb]
    rw [bypass]
  exact same.trans (x86_dataflow input ring cut)

#print axioms x86_dataflow
#print axioms arm_dataflow
#print axioms riscv_dataflow

end Quic.MayElicit
