import Proofs.QuicInitialInstallRISCV64Slots

noncomputable section
namespace Quic.InitialInstall.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

variable {i j : Nat} {v : Address}

def number (i : Nat) := ([1,8,9,18,19,20,21,22,23,24,25,26,27] : List Nat)[i]!

theorem indices (hi : i < 13) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by
  omega

theorem numValid (hi : i < 13) : ValidReg (number i) := by
  rcases indices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply valid <;> decide

theorem numSP (hi : i < 13) : xreg (number i) ≠ xreg 2 := by
  rcases indices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem numNe (hi : i < 13) (hj : j < 13) (diff : i ≠ j) :
    xreg (number i) ≠ xreg (number j) := by
  have all : ∀ i j : Fin 13, i ≠ j → xreg (number i.val) ≠ xreg (number j.val) := by decide +kernel
  exact all ⟨i,hi⟩ ⟨j,hj⟩ (fun h => diff (congrArg Fin.val h))

theorem hasSaved (hi : i < 13) :
    HasWord t (number i) v ↔ savedGpr t i = some v := by
  rcases indices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem initializedSaved (h : Native.Initialized t) (hi : i < 13) :
    savedGpr t i = some (snapshot t i) := by
  have ex : ∃ v, savedGpr t i = some v := by
    rcases indices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h .x1 (by decide) (by decide) (by decide)
    · exact h .x8 (by decide) (by decide) (by decide)
    · exact h .x9 (by decide) (by decide) (by decide)
    · exact h .x18 (by decide) (by decide) (by decide)
    · exact h .x19 (by decide) (by decide) (by decide)
    · exact h .x20 (by decide) (by decide) (by decide)
    · exact h .x21 (by decide) (by decide) (by decide)
    · exact h .x22 (by decide) (by decide) (by decide)
    · exact h .x23 (by decide) (by decide) (by decide)
    · exact h .x24 (by decide) (by decide) (by decide)
    · exact h .x25 (by decide) (by decide) (by decide)
    · exact h .x26 (by decide) (by decide) (by decide)
    · exact h .x27 (by decide) (by decide) (by decide)
  obtain ⟨x,hx⟩ := ex
  simp [snapshot,hx]

theorem slotOffset (s : RAMMachine) (hi : i < 13) :
    stack s + sign_extend (m:=64) (BitVec.ofNat 12 (8 * i)) = slot s i := by
  rcases indices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem reg2 (h : HasWord t 2 v) : reg t .x2 = v := by
  change t.regs.get? .x2 = some v at h
  simp [reg,h]

theorem reg10 (h : HasWord t 10 v) : reg t .x10 = v := by
  change t.regs.get? .x10 = some v at h
  simp [reg,h]

theorem reg11 (h : HasWord t 11 v) : reg t .x11 = v := by
  change t.regs.get? .x11 = some v at h
  simp [reg,h]

theorem reg18 (h : HasWord t 18 v) : reg t .x18 = v := by
  change t.regs.get? .x18 = some v at h
  simp [reg,h]

def quiet (base : Address) (off : Nat) : Event :=
  ⟨offset base off,fetchWidth (offset base off) off,[]⟩

theorem spillSite (hi : i < 13) :
    Certified (2+2 * i) 2 (.STORE (BitVec.ofNat 12 (8 * i),rx (number i),rx 2,8)) := by
  rcases indices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site2
  · exact site4
  · exact site6
  · exact site8
  · exact site10
  · exact site12
  · exact site14
  · exact site16
  · exact site18
  · exact site20
  · exact site22
  · exact site24
  · exact site26

def spillEvent (base sp : Address) (i : Nat) : Event :=
  let off := 2+2 * i
  ⟨offset base off,fetchWidth (offset base off) off,[(.write,offset sp (8 * i),8)]⟩

theorem spillObs (base : Address) (sp : HasWord t 2 v) (hi : i < 13) :
    observe (offset base (2+2 * i)) (2+2 * i) t = spillEvent base v i := by
  rw [← reg2 sp]
  rcases indices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | simp [observe,spillEvent,offset]

theorem loadSite (hi : i < 13) :
    Certified (240+2 * i) 2 (.LOAD (BitVec.ofNat 12 (8 * i),rx 2,rx (number i),false,8)) := by
  rcases indices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site240
  · exact site242
  · exact site244
  · exact site246
  · exact site248
  · exact site250
  · exact site252
  · exact site254
  · exact site256
  · exact site258
  · exact site260
  · exact site262
  · exact site264

def loadEvent (base sp : Address) (i : Nat) : Event :=
  let off := 240+2 * i
  ⟨offset base off,fetchWidth (offset base off) off,[(.read,offset sp (8 * i),8)]⟩

theorem loadObs (base : Address) (sp : HasWord t 2 v) (hi : i < 13) :
    observe (offset base (240+2 * i)) (240+2 * i) t = loadEvent base v i := by
  rw [← reg2 sp]
  rcases indices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | simp [observe,loadEvent,offset]

end Quic.InitialInstall.RISCV64
