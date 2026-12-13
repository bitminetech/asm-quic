import Proofs.QuicRecvPNARM64Observations

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

def ReadAllowed (os : OS) (s : Guest) (a : Address) (n : Nat) : Prop :=
  Fits (stackRegion os.profile s.machine.sp) a n ∨ Fits s.layout.packetRegion a n ∨
    Fits (countRegion s.layout) a n ∨ ((machineCount s).toNat ≤ capacity ∧
      Fits (rangeRegion s.layout (machineCount s).toNat) a n)

def WriteAllowed (os : OS) (s : Guest) (a : Address) (n : Nat) : Prop :=
  Fits (localStack os.profile s.machine.sp) a n ∨ Fits s.layout.seenRegion a n ∨
    Fits (countRegion s.layout) a n ∨ Fits (rangeRegion s.layout capacity) a n

def DataAllowed (os : OS) (s : Guest) (e : Access) : Prop :=
  (match e.read with | none => True | some (a, n) => ReadAllowed os s a n) ∧
  (match e.write with | none => True | some (a, n) => WriteAllowed os s a n)

def DataAllowedOn (os : OS) (s : Guest) (es : List Access) : Prop :=
  ∀ e ∈ es, DataAllowed os s e

theorem dataAppend {os : OS} {s : Guest} {es fs : List Access} :
    DataAllowedOn os s (es ++ fs) ↔ DataAllowedOn os s es ∧ DataAllowedOn os s fs := by
  simp only [DataAllowedOn, List.mem_append, or_imp, forall_and]

theorem dataPlain (os : OS) (s : Guest) (base : Address) (off : Nat) :
    DataAllowed os s (plain base off) := ⟨trivial, trivial⟩

theorem dataEmpty (os : OS) (s : Guest) : DataAllowedOn os s [] := by simp [DataAllowedOn]

theorem dataCons {os : OS} {s : Guest} {e : Access} {es : List Access} :
    DataAllowedOn os s (e :: es) ↔ DataAllowed os s e ∧ DataAllowedOn os s es := by
  simp only [DataAllowedOn, List.mem_cons, or_imp, forall_and]
  constructor
  · intro h
    exact ⟨h.1 e rfl, h.2⟩
  · intro h
    exact ⟨fun x eq => eq.symm ▸ h.1, h.2⟩

theorem dataRead8 {os : OS} {s : Guest} (base : Address) (off : Nat) {p : Address}
    (allowed : ReadAllowed os s p 8) : DataAllowed os s (wordRead base off p) :=
  ⟨allowed, trivial⟩

theorem dataRead16 {os : OS} {s : Guest} (base : Address) (off : Nat) {p : Address}
    (allowed : ReadAllowed os s p 16) : DataAllowed os s (pairRead base off p) :=
  ⟨allowed, trivial⟩

theorem dataWrite8 {os : OS} {s : Guest} (pc : Address) {p : Address}
    (allowed : WriteAllowed os s p 8) : DataAllowed os s (storedWord pc p) :=
  ⟨trivial, allowed⟩

private theorem dataWrite16 {os : OS} {s : Guest} (base fp : Address) (off slot : Nat)
    (allowed : WriteAllowed os s (addr fp slot) 16) :
    DataAllowed os s (stackSaveEvent base fp off slot) :=
  ⟨trivial, allowed⟩

theorem stackRead {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) (off n : Nat) (positive : 0 < n) (small : off + n ≤ 112) :
    ReadAllowed os s (addr (localStack os.profile s.machine.sp).base off) n := by
  apply Or.inl
  apply fitsAt (loaded.geom.valid _ (by simp)) positive
  change off + n ≤ privateStackSize os.profile + os.profile.stack
  rw [frameBytes]
  omega

theorem stackWrite {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) (off n : Nat) (positive : 0 < n) (small : off + n ≤ 112) :
    WriteAllowed os s (addr (localStack os.profile s.machine.sp).base off) n :=
  Or.inl (stackPayloadFits loaded.geom positive (by rw [frameBytes]; exact small))

theorem packetRead (os : OS) (s : Guest) : ReadAllowed os s s.layout.packet.base 8 :=
  Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)

theorem countRead (os : OS) (s : Guest) : ReadAllowed os s (s.layout.space.base + 72#64) 8 :=
  Or.inr (Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩))

theorem countWrite (os : OS) (s : Guest) : WriteAllowed os s (s.layout.space.base + 72#64) 8 :=
  Or.inr (Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩))

theorem seenWrite (os : OS) (s : Guest) : WriteAllowed os s s.layout.seen.base 8 :=
  Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)

theorem rangeSpan {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    {count i off n : Nat} (limit : count ≤ capacity) (inside : i < count) (within : off + n ≤ 16)
    (positive : 0 < n) :
    Fits (rangeRegion s.layout count) (addr (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base i) off) n := by
  have valid := spaceValid loaded.geom
  have base : (rangeRegion s.layout count).base.toNat = s.layout.space.base.toNat + 80 :=
    addrNat (r := s.layout.spaceRegion) valid (show rangesOffset < spaceSize by decide)
  have rangesValid : (rangeRegion s.layout count).Valid := by
    have scale : spaceSize = 496 := rfl
    have cap : capacity = 12 := rfl
    unfold Region.Valid at *
    rw [base]
    change s.layout.space.base.toNat + spaceSize ≤ 2^64 at valid
    change s.layout.space.base.toNat + 80 + 16 * count ≤ 2^64
    omega
  have location : Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base i =
      addr (rangeRegion s.layout count).base (16*i) := rfl
  rw [location, adjacentAdd]
  exact fitsAt rangesValid positive (by
    change 16*i + off + n ≤ 16*count
    omega)

theorem rangeRead {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    {i off n : Nat} (legal : (machineCount s).toNat ≤ capacity)
    (inside : i < (machineCount s).toNat) (within : off + n ≤ 16) (positive : 0 < n) :
    ReadAllowed os s (addr (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base i) off) n :=
  Or.inr (Or.inr (Or.inr ⟨legal, rangeSpan loaded legal inside within positive⟩))

theorem rangeWrite {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    {i off n : Nat} (inside : i < capacity) (within : off + n ≤ 16) (positive : 0 < n) :
    WriteAllowed os s (addr (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base i) off) n :=
  Or.inr (Or.inr (Or.inr (rangeSpan loaded (Nat.le_refl _) inside within positive)))

theorem startAllowed {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s) :
    DataAllowedOn os s (baseEvents l s) := by
  unfold baseEvents entryEvents prologueEvents bodyStartEvents
  simp only [dataAppend, dataCons, dataPlain, dataEmpty, and_true, true_and]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · exact dataWrite16 _ _ _ _ (stackWrite loaded 0 16 (by decide) (by decide))
  · exact dataWrite16 _ _ _ _ (stackWrite loaded 16 16 (by decide) (by decide))
  · exact dataWrite16 _ _ _ _ (stackWrite loaded 32 16 (by decide) (by decide))
  · exact dataWrite16 _ _ _ _ (stackWrite loaded 48 16 (by decide) (by decide))
  · exact dataWrite16 _ _ _ _ (stackWrite loaded 64 16 (by decide) (by decide))
  · exact dataWrite16 _ _ _ _ (stackWrite loaded 80 16 (by decide) (by decide))
  · exact dataRead8 _ _ (packetRead os s)
  · exact dataRead8 _ _ (countRead os s)
  · split <;> simp only [dataPlain, dataCons, dataEmpty, and_self]

theorem returnAllowed {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s) :
    DataAllowedOn os s (returnEvents l s) := by
  unfold returnEvents epilogueEvents
  simp only [dataCons, dataPlain, dataEmpty, and_true]
  exact ⟨dataRead16 _ _ (stackRead loaded 80 16 (by decide) (by decide)),
    dataRead16 _ _ (stackRead loaded 64 16 (by decide) (by decide)),
    dataRead16 _ _ (stackRead loaded 48 16 (by decide) (by decide)),
    dataRead16 _ _ (stackRead loaded 32 16 (by decide) (by decide)),
    dataRead16 _ _ (stackRead loaded 16 16 (by decide) (by decide)),
    dataRead16 _ _ (by simpa [addr] using stackRead loaded 0 16 (by decide) (by decide))⟩

theorem publishingAllowed (os : OS) (s : Guest) (base : Address) (duplicate : Bool) :
    DataAllowedOn os s (publishEvents base s.layout.seen.base duplicate) := by
  cases duplicate <;> simp [publishEvents, dataCons, dataPlain, dataEmpty] <;>
    exact dataWrite8 _ (seenWrite os s)

theorem scanningAllowed {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    (legal : (machineCount s).toNat ≤ 12) :
    DataAllowedOn os s (recvWalkEvents l s) := by
  have entire (i : Nat) (rs : List (Word × Word)) (fit : i + rs.length ≤ (machineCount s).toNat) :
      DataAllowedOn os s (walkEvents l.actualEntry (s.layout.space.base + 80) (machinePacket s) i rs) := by
    induction rs generalizing i with
    | nil => simp [walkEvents, dataCons, dataPlain, dataEmpty]
    | cons pair rest ih =>
      rcases pair with ⟨lo, hi⟩
      simp only [walkEvents, dataAppend]
      constructor
      · unfold iterationEvents walkTests
        simp only [dataAppend, dataCons, dataPlain, dataEmpty, true_and]
        constructor
        · rw [slotAtEq]
          have step := rangeRead loaded legal (i := i) (off := 0) (n := 16)
            (by simp only [List.length_cons] at fit; omega) (by decide) (by decide)
          exact ⟨dataRead16 _ _ (by simpa [addr] using step), trivial⟩
        · split
          · simp only [dataCons, dataPlain, dataEmpty, and_self]
          · simp only [dataAppend, dataCons, dataPlain, dataEmpty, and_self, true_and]
            split <;> simp only [dataCons, dataPlain, dataEmpty, and_self]
      · split
        · simp only [dataAppend, dataCons, dataPlain, dataEmpty, and_self, true_and]
          apply ih
          simp only [List.length_cons] at fit
          omega
        · exact dataEmpty _ _
  apply entire
  simp [rangeLength]

end Quic.RecvPN.ARM64
