import Proofs.QuicTPWriteRISCV64Local

noncomputable section
namespace Quic.TPWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Baseline (Region)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.TPInt.RISCV64.RegisteredTarget (body width writer)
open EthLib.Networking.Quic (Varint)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : Varint}

open Quic.TPInt.RISCV64
open Quic.CloseTimer.RISCV64 (wordRegs)

def savedWords (s : RAMMachine) : Nat → Address
  | 0 => reg s .x1
  | 1 => reg s .x8
  | 2 => reg s .x9
  | 3 => reg s .x18
  | 4 => reg s .x19
  | 5 => reg s .x20
  | 6 => reg s .x21
  | 7 => reg s .x22
  | 8 => reg s .x23
  | 9 => reg s .x24
  | 10 => reg s .x25
  | 11 => reg s .x26
  | 12 => reg s .x27
  | _ => 0

def saveAddr (a : Invocation) (n : Nat) := a.physical (temp a.b (8*n))

def savedState (a : Invocation) (s : RAMMachine) (n : Nat) :=
  saveState s (a.b.child .integer) (a.b.childSP .linuxRV) (saveAddr a) (savedWords s) n

theorem Prepared.savedAt (h : Prepared a k key v s) (i : Fin 13) :
    s.regs.get? (restoreRegister i) = some (restoreValue i (savedWords s i.val)) := by
  have someValue := h.saved i
  rcases i with ⟨n, hn⟩
  have hits : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
  rcases hits with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨v,eq⟩ := Option.isSome_iff_exists.mp someValue
    change s.regs.get? .x1 = some (reg s .x1)
    change s.regs.get? .x1 = some v at eq
    unfold reg
    rw [eq]; rfl
  · obtain ⟨v,eq⟩ := Option.isSome_iff_exists.mp someValue
    change s.regs.get? .x8 = some (reg s .x8)
    change s.regs.get? .x8 = some v at eq
    unfold reg
    rw [eq]; rfl
  · obtain ⟨v,eq⟩ := Option.isSome_iff_exists.mp someValue
    change s.regs.get? .x9 = some (reg s .x9)
    change s.regs.get? .x9 = some v at eq
    unfold reg
    rw [eq]; rfl
  · obtain ⟨v,eq⟩ := Option.isSome_iff_exists.mp someValue
    change s.regs.get? .x18 = some (reg s .x18)
    change s.regs.get? .x18 = some v at eq
    unfold reg
    rw [eq]; rfl
  · obtain ⟨v,eq⟩ := Option.isSome_iff_exists.mp someValue
    change s.regs.get? .x19 = some (reg s .x19)
    change s.regs.get? .x19 = some v at eq
    unfold reg
    rw [eq]; rfl
  · obtain ⟨v,eq⟩ := Option.isSome_iff_exists.mp someValue
    change s.regs.get? .x20 = some (reg s .x20)
    change s.regs.get? .x20 = some v at eq
    unfold reg
    rw [eq]; rfl
  · obtain ⟨v,eq⟩ := Option.isSome_iff_exists.mp someValue
    change s.regs.get? .x21 = some (reg s .x21)
    change s.regs.get? .x21 = some v at eq
    unfold reg
    rw [eq]; rfl
  · obtain ⟨v,eq⟩ := Option.isSome_iff_exists.mp someValue
    change s.regs.get? .x22 = some (reg s .x22)
    change s.regs.get? .x22 = some v at eq
    unfold reg
    rw [eq]; rfl
  · obtain ⟨v,eq⟩ := Option.isSome_iff_exists.mp someValue
    change s.regs.get? .x23 = some (reg s .x23)
    change s.regs.get? .x23 = some v at eq
    unfold reg
    rw [eq]; rfl
  · obtain ⟨v,eq⟩ := Option.isSome_iff_exists.mp someValue
    change s.regs.get? .x24 = some (reg s .x24)
    change s.regs.get? .x24 = some v at eq
    unfold reg
    rw [eq]; rfl
  · obtain ⟨v,eq⟩ := Option.isSome_iff_exists.mp someValue
    change s.regs.get? .x25 = some (reg s .x25)
    change s.regs.get? .x25 = some v at eq
    unfold reg
    rw [eq]; rfl
  · obtain ⟨v,eq⟩ := Option.isSome_iff_exists.mp someValue
    change s.regs.get? .x26 = some (reg s .x26)
    change s.regs.get? .x26 = some v at eq
    unfold reg
    rw [eq]; rfl
  · obtain ⟨v,eq⟩ := Option.isSome_iff_exists.mp someValue
    change s.regs.get? .x27 = some (reg s .x27)
    change s.regs.get? .x27 = some v at eq
    unfold reg
    rw [eq]; rfl

theorem Prepared.savedLink (h : Prepared a k key v s) :
    savedWords s 0 = continuation (a.calls k) := by
  change (s.regs.get? .x1).getD _ = _
  rw [h.link]; rfl

theorem readSaved (i : Fin 13) (s : RAMMachine) (v : Address)
    (h : s.regs.get? (restoreRegister i) = some (restoreValue i v)) :
    (rX_bits (.Regidx (saveRegister i))).run s = .ok v s := by
  rcases i with ⟨n, hn⟩
  have hits : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
  rcases hits with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact xregRead s 1 (by simp [ValidReg]) v h
  · exact xregRead s 8 (by simp [ValidReg]) v h
  · exact xregRead s 9 (by simp [ValidReg]) v h
  · exact xregRead s 18 (by simp [ValidReg]) v h
  · exact xregRead s 19 (by simp [ValidReg]) v h
  · exact xregRead s 20 (by simp [ValidReg]) v h
  · exact xregRead s 21 (by simp [ValidReg]) v h
  · exact xregRead s 22 (by simp [ValidReg]) v h
  · exact xregRead s 23 (by simp [ValidReg]) v h
  · exact xregRead s 24 (by simp [ValidReg]) v h
  · exact xregRead s 25 (by simp [ValidReg]) v h
  · exact xregRead s 26 (by simp [ValidReg]) v h
  · exact xregRead s 27 (by simp [ValidReg]) v h

theorem savedOther (a : Invocation) (s : RAMMachine) (n : Nat) (r : Register)
    (pc : r ≠ .PC) (np : r ≠ .nextPC) (sp : r ≠ .x2) :
    (savedState a s n).regs.get? r = s.regs.get? r := by
  unfold savedState
  induction n with
  | zero => simp only [saveState,afterAllocation,read_put_other _ _ _ _ pc,
      read_put_other _ _ _ _ np,read_put_other _ _ _ _ sp]
  | succ n ih => simp only [saveState,afterSave,read_put_other _ _ _ _ pc,
      read_put_other _ _ _ _ np,wordRegs,ih]

theorem Prepared.savedFrame (h : Prepared a k key v s) (e : Loaded l a)
    (n : Nat) (hn : n ≤ 13) : PlatformFrame a (savedState a s n) := by
  induction n with
  | zero =>
    exact ((h.framed.platform.next _).change .x2 _ (by simp [platformReg])).pc _
  | succ n ih =>
    have valid := e.localSlot (j := 8*n) (by omega) (by omega)
    exact (((ih (by omega)).next _).word e valid _).pc _

theorem Prepared.prologue (h : Prepared a k key v s) (e : Loaded l a) (z : Environment a) :
    SaveChainEntry s (a.b.child .integer) (a.b.childSP .linuxRV) (saveAddr a) (savedWords s) := by
  obtain ⟨_,_,_,_,zca,land⟩ := e.live s h.framed.platform
  have ev := halfword_aligned_of_toNat (a.b.child .integer) (by have := z.aligned; omega)
  refine ⟨h.sp,h.pc,ev,zca,land,?_,?_⟩
  · simpa using z.fetch (off := 0) h.framed.platform (by decide) (by decide)
  intro i
  have f := h.savedFrame e i.val (by omega)
  obtain ⟨_,_,_,_,enabled,disabled⟩ := e.live _ f
  have wordAt := e.localSlot (j := 8 * i.val) (by omega) (by omega)
  have d : saveSlot (frameStack (a.b.childSP .linuxRV)) i = temp a.b (8 * i.val) := by
    rw [saveSlot,e.childBase]; rfl
  dsimp only
  rw [d]
  refine ⟨z.even (off := 2+2 * i.val) (by omega),enabled,disabled,
    z.fetch (off := 2+2 * i.val) f (by omega) (by omega),?_,wordAt.aligned,
    e.words _ (f.next _) _ wordAt.write⟩
  apply readSaved
  have distinct : ∀ j : Fin 13, restoreRegister j ≠ .PC ∧ restoreRegister j ≠ .nextPC ∧
      restoreRegister j ≠ .x2 := by decide +kernel
  obtain ⟨pc,np,sp⟩ := distinct i
  rw [read_put_other _ _ _ _ np]
  exact (savedOther a s i.val _ pc np sp).trans (h.savedAt i)

end Quic.TPWrite.RISCV64
