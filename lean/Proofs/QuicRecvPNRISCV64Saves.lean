import Proofs.QuicRecvPNRISCV64One
import Proofs.QuicRecvPNRISCV64Layout

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

def spilled : Nat → GPR
  | 0 => x1
  | 1 => x8
  | 2 => x9
  | 3 => x18
  | 4 => x19
  | 5 => x20
  | 6 => x21
  | 7 => x22
  | 8 => x23
  | 9 => x24
  | 10 => x25
  | 11 => x26
  | _ => x27

theorem spillCases {i : Nat} (bound : i < 13) :
    i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 := by omega

theorem spillPresent {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) (i : Nat) (bound : i < 13) :
    ∃ v, (spilled i).has g.machine v := by
  rcases spillCases bound with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Linked.retPC l, loaded.atLink⟩
  all_goals first
    | exact loaded.savedRegisters .x8 (by decide)
    | exact loaded.savedRegisters .x9 (by decide)
    | exact loaded.savedRegisters .x18 (by decide)
    | exact loaded.savedRegisters .x19 (by decide)
    | exact loaded.savedRegisters .x20 (by decide)
    | exact loaded.savedRegisters .x21 (by decide)
    | exact loaded.savedRegisters .x22 (by decide)
    | exact loaded.savedRegisters .x23 (by decide)
    | exact loaded.savedRegisters .x24 (by decide)
    | exact loaded.savedRegisters .x25 (by decide)
    | exact loaded.savedRegisters .x26 (by decide)
    | exact loaded.savedRegisters .x27 (by decide)

theorem spillOrdinary (i : Nat) (bound : i < 13) :
    (spilled i).reg ≠ .PC ∧ (spilled i).reg ≠ .nextPC ∧ (spilled i).reg ≠ .x2 := by
  rcases spillCases bound with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem spillDecode (i : Nat) (bound : i < 13) :
    2 + 2 * i ∈ Image.receiver.code.starts ∧
    Image.receiver.atInstruction (2 + 2 * i) =
      some (2, .STORE (BitVec.ofNat 12 (8 * i), (spilled i).number, x2.number, 8)) ∧
    ∀ a : Address, a + sign_extend (BitVec.ofNat 12 (8 * i)) = addr a (8 * i) := by
  rcases spillCases bound with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide,rfl,fun _ => rfl⟩

def wordSaved (g : Guest) (s : RAMMachine) (j : Nat) : Prop :=
  ∀ v, (spilled j).has g.machine v → liveWord g s (frameSlot g (8 * j)) = v

def outsideFrame (g : Guest) (s : RAMMachine) : Prop :=
  ∀ a, ¬ (localStack .linuxRV g.stack).Contains a →
    liveByte g s a = liveByte g g.machine a

structure SpillHead (l : Load .linuxRV) (g : Guest) (i : Nat) (s : RAMMachine) : Prop where
  atSite : AtSite l g .receiver (2 + 2 * i) s
  atFrame : x2.has s (frameBase g)
  entryRegs : ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x2 →
    s.regs.get? r = g.machine.regs.get? r
  saved : ∀ j < i, wordSaved g s j
  outside : outsideFrame g s

def spillEvents (l : Load .linuxRV) (g : Guest) (i : Nat) : List Access :=
  (List.range i).map fun j => event (addr l.actualEntry (2 + 2 * j)) 2 none (some (frameSlot g (8 * j),8))

theorem startSpills {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) :
    ∃ s, Fragment l g g.machine [event l.actualEntry 2] [] s ∧ SpillHead l g 0 s := by
  have head : AtSite l g .receiver 0 g.machine := by
    refine ⟨frameRefl g, ?_⟩
    simpa [Image.base, addr] using loaded.atPC
  have run := addiAt (off := 0) (width := 2) loaded head x2 x2 (-128) g.stack loaded.atStack
    (by decide) (by decide) (by decide) rfl
  have regEq : (g.stack + sign_extend (m := 64) (-128 : BitVec 12)) = frameBase g := by
    change g.stack + (-128#64) = g.stack - 128#64
    bv_omega
  rw [regEq] at run
  let s := afterRegister x2 g.machine (addr l.actualEntry 0) 2 (frameBase g)
  refine ⟨s, ?_, ⟨head.afterRegister (width := 2) x2 _ (by simp [x2, Transient]), ?_, ?_, ?_, ?_⟩⟩
  · simpa [s, Image.base, addr] using run
  · exact afterRegisterKnown _ _ _ _ _ (by decide)
  · intro r pc np sp
    unfold s afterRegister GPR.set stage
    have stackReg : r ≠ x2.reg := sp
    rw [read_put_other _ _ _ _ pc, read_put_other _ _ _ _ stackReg, read_put_other _ _ _ _ np]
  · intro j impossible
    omega
  · intro a _
    rfl

theorem saveOne {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} {s : RAMMachine} (bound : i < 13) (head : SpillHead l g i s) :
    ∃ t, Fragment l g s [event (addr l.actualEntry (2 + 2 * i)) 2 none (some (frameSlot g (8 * i),8))] [] t ∧
      SpillHead l g (i + 1) t := by
  obtain ⟨value, original⟩ := spillPresent loaded i bound
  obtain ⟨pc, next, sp⟩ := spillOrdinary i bound
  have known : (spilled i).has s value := (head.entryRegs _ pc next sp).trans original
  obtain ⟨site, row, ptr⟩ := spillDecode i bound
  have grant := frameWrite loaded (8 * i) (by omega) (by omega)
  have address : frameBase g + sign_extend (BitVec.ofNat 12 (8 * i)) = frameSlot g (8 * i) := ptr _
  have run := storeAt loaded head.atSite x2 (spilled i) (BitVec.ofNat 12 (8 * i)) (frameBase g) value
    head.atFrame known (by decide) next site row (by rw [address]; exact grant)
  rw [address] at run
  let t := afterStore g s (addr l.actualEntry (2 + 2 * i)) 2 (frameSlot g (8 * i)) value
  have future := head.atSite.afterStore (width := 2) loaded (frameSlot g (8 * i)) value grant
  rw [show 2 + 2 * i + 2 = 2 + 2*(i + 1) by omega] at future
  refine ⟨t, run, ⟨future, afterStoreKnown _ _ _ _ _ _ _ _ (by decide) (by decide) head.atFrame, ?_, ?_, ?_⟩⟩
  · intro r atPC nextPC stack
    change (put (stage s (addr l.actualEntry (2 + 2 * i)) 2) .PC (addr (addr l.actualEntry (2 + 2 * i)) 2)).regs.get? r = _
    rw [read_put_other _ _ _ _ atPC, stage, read_put_other _ _ _ _ nextPC]
    exact head.entryRegs r atPC nextPC stack
  · intro j older v save
    by_cases last : j = i
    · subst j
      have same : value = v := by
        have both := Option.some.inj (original.symm.trans save)
        rcases spillCases bound with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact both
      change liveWord g (patchWord (stage s (addr l.actualEntry (2 + 2 * i)) 2) (g.physicalAt (frameSlot g (8 * i))) value) (frameSlot g (8 * i)) = v
      rw [patchWordOn loaded _ grant, same]
    · change liveWord g (patchWord (stage s _ _) (g.physicalAt _) value) _ = _
      rw [patchWordOff loaded _ grant _ (frameSlotsApart loaded _ _ (by omega) (by omega) (by omega))]
      exact head.saved j (by omega) v save
  · intro a outside
    change liveByte g (patchWord (stage s (addr l.actualEntry (2 + 2 * i)) 2) (g.physicalAt (frameSlot g (8 * i))) value) a = _
    rw [patchByteOutside loaded _ grant]
    · exact head.outside a outside
    · intro j lane eq
      exact outside (eq.symm ▸ frameSlotMember loaded _ (by omega) j lane)

theorem saveThrough {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) (n : Nat) (bound : n ≤ 13)
    {s : RAMMachine} (start : SpillHead l g 0 s) :
    ∃ t, Fragment l g s (spillEvents l g n) [] t ∧ SpillHead l g n t := by
  induction n with
  | zero => exact ⟨s, .nil s, start⟩
  | succ n ih =>
    obtain ⟨q, earlierSteps, head⟩ := ih (by omega)
    obtain ⟨t, step, past⟩ := saveOne loaded (by omega) head
    refine ⟨t, ?_, past⟩
    simpa only [spillEvents, List.range_succ, List.map_append, List.map_cons, List.map_nil]
      using earlierSteps.append step

end Quic.RecvPN.RISCV64
