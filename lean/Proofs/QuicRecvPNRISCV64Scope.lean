import Proofs.QuicRecvPNRISCV64Ranges

noncomputable section
namespace Quic.RecvPN.RISCV64
open Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 450000
set_option maxRecDepth 12000

def readScope (g : Guest) : Option (Address × Nat) → Prop
  | none => True
  | some (p,n) =>
    Fits (stackRegion .linuxRV g.stack) p n ∨ Fits g.layout.packetRegion p n ∨
    Fits (countRegion g.layout) p n ∨
    ((machineCount g).toNat ≤ capacity ∧ Fits (rangeRegion g.layout (machineCount g).toNat) p n)

def writeScope (g : Guest) (publish mutate : Bool) (slots : Nat) : Option (Address × Nat) → Prop
  | none => True
  | some (p,n) =>
    Fits (localStack .linuxRV g.stack) p n ∨
    (publish = true ∧ Fits g.layout.seenRegion p n) ∨
    (mutate = true ∧ (Fits (countRegion g.layout) p n ∨ Fits (rangeRegion g.layout slots) p n))

def fetchScope (l : Load .linuxRV) (e : Access) : Prop :=
  ∃ r ∈ codeRegions l, Fits r e.fetch e.fetchWidth ∧ r.Contains e.pc

def Scope (l : Load .linuxRV) (g : Guest) (publish mutate : Bool) (slots : Nat) (es : List Access) : Prop :=
  ∀ e ∈ es, fetchScope l e ∧ readScope g e.read ∧ writeScope g publish mutate slots e.write

theorem scopeAppend {l : Load .linuxRV} {g : Guest} {publish mutate : Bool} {slots : Nat} {a b : List Access}
    (left : Scope l g publish mutate slots a) (right : Scope l g publish mutate slots b) :
    Scope l g publish mutate slots (a ++ b) := by
  intro e mem
  exact (List.mem_append.mp mem).elim (left e) (right e)

theorem scopeEmpty (l : Load .linuxRV) (g : Guest) (publish mutate : Bool) (slots : Nat) :
    Scope l g publish mutate slots [] := by simp [Scope]

theorem siteExtent {im : Image} {off : Nat} (on : off ∈ im.code.starts) : off + 4 ≤ im.code.bytes.length := by
  have all (i : Image) : i.code.starts.all (fun n => decide (n + 4 ≤ i.code.bytes.length)) = true := by
    cases i <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp (all im) off on)

theorem fetchSite {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) (im : Image) (off width : Nat)
    (on : off ∈ im.code.starts) (small : width ≤ 4) (rd wr : Option (Address × Nat)) :
    fetchScope l (event (addr (im.base l) off) width rd wr) := by
  have valid := loaded.geom.valid (im.region l) (List.mem_append.mpr (Or.inr (im.regionMem l)))
  change (im.base l).toNat + im.code.bytes.length ≤ 2^64 at valid
  have ext := siteExtent on
  have q := addrNat (im.base l) off (by omega)
  refine ⟨im.region l,im.regionMem l, ?_, ?_⟩
  · change (im.base l).toNat ≤ (addr (im.base l) off).toNat ∧
      (addr (im.base l) off).toNat + (if (addr (im.base l) off).toNat % 4 = 0 then 4 else width) ≤
        (im.base l).toNat + im.code.bytes.length
    rw [q]
    split <;> omega
  · change (im.base l).toNat ≤ (addr (im.base l) off).toNat ∧ (addr (im.base l) off).toNat <
      (im.base l).toNat + im.code.bytes.length
    rw [q]
    omega

theorem slotFitFor {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {n i h : Nat} (small : n ≤ 12) (within : i < n) (half : h ≤ 8) :
    Fits (rangeRegion g.layout n) (addr (slot g i) h) 8 := by
  have limit := spaceSizeBound loaded
  change g.layout.space.base.toNat + 496 ≤ 2^64 at limit
  have base := addrNat g.layout.space.base 80 (by omega)
  unfold Fits rangeRegion
  rw [show rangesOffset = 80 from rfl, base, slotsAddress loaded i h (by omega) half]
  simp only [slotAddress, rangesOffset] at *
  omega

theorem slotFitLow {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {n i : Nat} (small : n ≤ 12) (within : i < n) : Fits (rangeRegion g.layout n) (slot g i) 8 := by
  simpa only [addr,BitVec.add_zero] using slotFitFor loaded small within (h := 0) (by decide)

theorem readSlotLow {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} (legal : (machineCount g).toNat ≤ 12) (active : i < (machineCount g).toNat) :
    readScope g (some (slot g i,8)) :=
  Or.inr (Or.inr (Or.inr ⟨legal,slotFitLow loaded legal active⟩))

theorem readSlotHigh {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} (legal : (machineCount g).toNat ≤ 12) (active : i < (machineCount g).toNat) :
    readScope g (some (addr (slot g i) 8,8)) :=
  Or.inr (Or.inr (Or.inr ⟨legal,slotFitFor loaded legal active (by decide)⟩))

theorem writeSlotLow {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) (publish : Bool)
    {n i : Nat} (legal : n ≤ 12) (active : i < n) :
    writeScope g publish true n (some (slot g i,8)) :=
  Or.inr (Or.inr ⟨rfl,Or.inr (slotFitLow loaded legal active)⟩)

theorem writeSlotHigh {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) (publish : Bool)
    {n i : Nat} (legal : n ≤ 12) (active : i < n) :
    writeScope g publish true n (some (addr (slot g i) 8,8)) :=
  Or.inr (Or.inr ⟨rfl,Or.inr (slotFitFor loaded legal active (by decide))⟩)

theorem readLocal {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) (off : Nat) (bound : off + 8 ≤ 128) :
    readScope g (some (frameSlot g off,8)) :=
  Or.inl (frameSlotFits loaded off bound)

theorem writeLocal {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (publish mutate : Bool) (slots off : Nat) (bound : off + 8 ≤ 128) :
    writeScope g publish mutate slots (some (frameSlot g off,8)) :=
  Or.inl (frameSlotFits loaded off bound)

theorem readCount (g : Guest) : readScope g (some (addr g.layout.space.base countOffset,8)) :=
  Or.inr (Or.inr (Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩))

theorem writeCount (g : Guest) (publish : Bool) (slots : Nat) :
    writeScope g publish true slots (some (addr g.layout.space.base countOffset,8)) :=
  Or.inr (Or.inr ⟨rfl,Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩⟩)

theorem readPacket (g : Guest) : readScope g (some (g.layout.packet.base,8)) :=
  Or.inr (Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)

theorem writeSeen (g : Guest) (mutate : Bool) (slots : Nat) :
    writeScope g true mutate slots (some (g.layout.seen.base,8)) :=
  Or.inr (Or.inl ⟨rfl, ⟨Nat.le_refl _,Nat.le_refl _⟩⟩)

set_option hygiene false in
macro "scope_vector" : tactic => `(tactic| (
  simp only [Scope, List.mem_cons, List.not_mem_nil, or_false]
  intro observed member
  repeat' first | subst observed | rcases member with member | member
  all_goals apply And.intro
  all_goals first
  | exact fetchSite loaded .receiver _ _ (by decide) (by decide) _ _
  | exact fetchSite loaded .insert _ _ (by decide) (by decide) _ _
  | exact fetchSite loaded .remove _ _ (by decide) (by decide) _ _
  | apply And.intro
  all_goals first
  | exact True.intro
  | exact readLocal loaded _ (by omega)
  | exact writeLocal loaded _ _ _ _ (by omega)
  | exact readCount _
  | exact writeCount _ _ _
  | exact readPacket _
  | exact writeSeen _ _ _
  | exact readSlotLow loaded (by omega) (by omega)
  | exact readSlotHigh loaded (by omega) (by omega)
  | exact writeSlotLow loaded _ (by omega) (by omega)
  | exact writeSlotHigh loaded _ (by omega) (by omega)))

end Quic.RecvPN.RISCV64
