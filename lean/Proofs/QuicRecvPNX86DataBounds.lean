import Proofs.QuicRecvPNX86Public
import Proofs.QuicRecvPNX86ABI
import Proofs.QuicRecvPNX86FetchBounds
import Proofs.QuicRecvPNX86Classify

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

def dataRead {os : OS} (g : Guest) : Option (Address × Nat) → Prop
  | none => True
  | some (p,n) =>
    Fits (stackRegion os.profile g.machine.regs.rsp) p n ∨ Fits g.layout.packetRegion p n ∨
    Fits (countRegion g.layout) p n ∨
    ((machineCount g).toNat ≤ capacity ∧ Fits (rangeRegion g.layout (machineCount g).toNat) p n)

def dataWrite {os : OS} (g : Guest) (publish mutate : Bool) (slots : Nat) : Option (Address × Nat) → Prop
  | none => True
  | some (p,n) =>
    Fits (localStack os.profile g.machine.regs.rsp) p n ∨
    (publish = true ∧ Fits g.layout.seenRegion p n) ∨
    (mutate = true ∧ (Fits (countRegion g.layout) p n ∨ Fits (rangeRegion g.layout slots) p n))

def dataBounds {os : OS} (g : Guest) (publish mutate : Bool) (slots : Nat) (es : List Access) : Prop :=
  ∀ e ∈ es, dataRead (os := os) g e.read ∧ dataWrite (os := os) g publish mutate slots e.write

theorem dataAppend {os : OS} {g : Guest} {publish mutate : Bool} {slots : Nat} {a b : List Access}
    (left : dataBounds (os := os) g publish mutate slots a)
    (right : dataBounds (os := os) g publish mutate slots b) :
    dataBounds (os := os) g publish mutate slots (a++b) := by
  intro e mem
  exact (List.mem_append.mp mem).elim (left e) (right e)

theorem localFit {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {off : Nat} (bound : off+8 ≤ 96) :
    Fits (localStack os.profile g.machine.regs.rsp) (addr (frame g.machine) off) 8 := by
  rw [frameLocal]
  exact frameWordAddress loaded off bound

theorem asStackRead {os : OS} {g : Guest} {p : Address} {n : Nat}
    (fit : Fits (localStack os.profile g.machine.regs.rsp) p n) :
    dataRead (os := os) g (some (p,n)) := by
  left
  exact ⟨fit.1, Nat.le_trans fit.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩

theorem bodyFit {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {off : Nat} (bound : off+16 ≤ 96) :
    Fits (localStack os.profile g.machine.regs.rsp) (addr (bodyStack g) off) 8 := by
  rw [bodyStack, address_add]
  exact localFit loaded (by omega)

theorem slotFitFor {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {n i h : Nat} (small : n ≤ 12) (within : i < n) (half : h ≤ 8) :
    Fits (rangeRegion g.layout n) (addr (slot g i) h) 8 := by
  have lim := spaceRegionValid loaded
  change g.layout.space.base.toNat + 496 ≤ 2^64 at lim
  unfold rangeRegion slot rangesOffset
  rw [address_add, address_add]
  change (addr g.layout.space.base 80).toNat ≤ (addr g.layout.space.base (80 + (16*i + h))).toNat ∧
    (addr g.layout.space.base (80+(16*i+h))).toNat + 8 ≤ (addr g.layout.space.base 80).toNat + 16*n
  rw [addrValue _ _ (by omega), addrValue _ _ (by omega)]
  omega

theorem slotZeroFitFor {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {n i : Nat} (small : n ≤ 12) (within : i < n) :
    Fits (rangeRegion g.layout n) (slot g i) 8 := by
  simpa only [zeroAddress] using slotFitFor loaded small within (h := 0) (by decide)

theorem spillFit {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {n : Nat} (above : 0 < n) (bound : n ≤ 6) :
    Fits (localStack os.profile g.machine.regs.rsp) (spill g.machine n) 8 := by
  rw [spillLocation _ (by omega : n ≤ 12)]
  exact localFit loaded (by omega)

theorem returnFit {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g) :
    Fits (stackRegion os.profile g.machine.regs.rsp) g.machine.regs.rsp 8 := by
  have base := loaded.geom.stackBase
  rw [frameBytes] at base
  have size : os.profile.stack = 8 := by cases os <;> rfl
  unfold Fits stackRegion
  rw [frameBytes, size]
  change (frame g.machine).toNat ≤ g.machine.regs.rsp.toNat ∧
    g.machine.regs.rsp.toNat + 8 ≤ (frame g.machine).toNat + (96+8)
  rw [frameNatural loaded]
  omega

set_option hygiene false in
macro "bounds_vector" : tactic => `(tactic| (
  simp only [dataBounds, List.mem_cons, List.not_mem_nil, or_false]
  intro event member
  repeat' first | subst event | rcases member with member | member
  all_goals simp only [instruction, readWordEvent, writeWordEvent, updateWordEvent, wrapperEvent, dataRead, dataWrite,
    true_and, and_true]))

theorem pushData {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    (publish mutate : Bool) (slots n : Nat) (bound : n ≤ 6) :
    dataBounds (os := os) g publish mutate slots (pushEvents l.actualEntry g.machine n) := by
  induction n with
  | zero => simp [dataBounds, pushEvents]
  | succ n ih =>
    simp only [pushEvents]
    apply dataAppend (ih (by omega))
    bounds_vector
    exact Or.inl (spillFit loaded (by omega) bound)

theorem countData {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    (publish mutate : Bool) (slots : Nat) :
    dataBounds (os := os) g publish mutate slots (countEvents l.actualEntry g) := by
  unfold countEvents entryEvents
  apply dataAppend _ (by bounds_vector)
  apply dataAppend (pushData loaded _ _ _ _ (by decide))
  bounds_vector
  · exact Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)
  · rw [address_add]
    exact Or.inl (localFit loaded (off := 40) (by decide))
  · exact Or.inl (localFit loaded (off := 8) (by decide))
  · exact Or.inr (Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩))

theorem startData {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    (publish mutate : Bool) (slots : Nat) :
    dataBounds (os := os) g publish mutate slots (startEvents l.actualEntry g) := by
  unfold startEvents
  apply dataAppend (countData loaded _ _ _)
  bounds_vector
  · exact Or.inl (bodyFit loaded (off := 8) (by decide))
  · exact Or.inl (bodyFit loaded (off := 16) (by decide))

theorem exitData {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    (publish mutate : Bool) (slots : Nat) :
    dataBounds (os := os) g publish mutate slots (exitEvents l.actualEntry g.machine) := by
  have pops (n : Nat) (bound : n ≤ 6) :
      dataBounds (os := os) g publish mutate slots (popEvents l.actualEntry g.machine n) := by
    induction n with
    | zero => simp only [popEvents]; bounds_vector
    | succ n ih =>
      simp only [popEvents]
      apply dataAppend (ih (by omega))
      bounds_vector
      exact asStackRead (spillFit loaded (by omega) (by omega))
  unfold exitEvents
  apply dataAppend (pops 6 (by decide))
  bounds_vector
  exact Or.inl (returnFit loaded)

theorem publishData {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    (mutate : Bool) (slots : Nat) (seen : Bool) :
    dataBounds (os := os) g true mutate slots (publishEvents l.actualEntry (bodyStack g) g.layout.seen.base seen) := by
  unfold publishEvents
  apply dataAppend
  · cases seen <;> simp only [resultEvents, Bool.false_eq_true, if_false, if_true] <;> bounds_vector
  · bounds_vector
    · exact asStackRead (bodyFit loaded (off := 32) (by decide))
    · exact Or.inr (Or.inl (seenWordFits g))

theorem scanData {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    (publish mutate : Bool) (slots : Nat) (legal : (machineCount g).toNat ≤ capacity)
    (i fuel : Nat) (bound : i + fuel ≤ (machineCount g).toNat) :
    dataBounds (os := os) g publish mutate slots (scanEvents l.actualEntry g i fuel) := by
  have guard : dataBounds (os := os) g publish mutate slots (guardEvents l.actualEntry (bodyStack g)) := by
    unfold guardEvents
    bounds_vector
    · exact asStackRead (bodyFit loaded (off := 16) (by decide))
    · exact asStackRead (bodyFit loaded (off := 8) (by decide))
  induction fuel generalizing i with
  | zero => exact guard
  | succ n ih =>
    simp only [scanEvents]
    apply dataAppend _ _
    · apply dataAppend _ _
      · apply dataAppend guard
        unfold endpointEvents
        bounds_vector
        · rw [← zeroAddress (bodyStack g)]
          exact asStackRead (bodyFit loaded (off := 0) (by decide))
        · exact Or.inr (Or.inr (Or.inr ⟨legal, slotZeroFitFor loaded legal (by omega)⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨legal, slotFitFor loaded legal (by omega) (by decide)⟩))
      · unfold classificationEvents
        apply dataAppend
        · simp only [upperEvents]; bounds_vector
        · split
          · simp only [adjacentHighEvents]; bounds_vector
          · apply dataAppend
            · simp only [compareLowerEvents]; bounds_vector
            · split
              · simp [dataBounds]
              · simp only [adjacentLowEvents]; bounds_vector
    · split
      · apply dataAppend _ (ih (i+1) (by omega))
        unfold cursorEvents
        bounds_vector
        exact ⟨asStackRead (bodyFit loaded (off := 16) (by decide)),
          Or.inl (bodyFit loaded (off := 16) (by decide))⟩
      · simp [dataBounds]

end Quic.RecvPN.X86_64
