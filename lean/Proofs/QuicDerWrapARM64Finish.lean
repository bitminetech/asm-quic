import Proofs.QuicDerWrapARM64Header

namespace Quic.DerWrap.ARM64

open Arm64 Quic.Baseline

set_option linter.unusedSimpArgs false

local notation "⟦" n "⟧" => instructions[n]

theorem wordRoundtrip (m : Memory) (a v : Word) : (m.write64 a v).read64 a = v := by
  simp [Memory.write64, Memory.read64, Memory.write8, Memory.read8]
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 56 = 48 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 48 = 40 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 40 = 32 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 32 = 24 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8), BitVec.extractLsb'_eq_self]

theorem wordOther (m : Memory) (p q v : Word)
    (outside : ∀ i < 8, q ≠ atOffset p i) : (m.write64 p v).read8 q = m.read8 q := by
  have h₀ := outside 0 (by decide)
  have h₁ := outside 1 (by decide)
  have h₂ := outside 2 (by decide)
  have h₃ := outside 3 (by decide)
  have h₄ := outside 4 (by decide)
  have h₅ := outside 5 (by decide)
  have h₆ := outside 6 (by decide)
  have h₇ := outside 7 (by decide)
  simp [atOffset] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp [Memory.write64, Memory.write8, Memory.read8, h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇]

theorem wordPerm (m : Memory) (p v : Word) : (m.write64 p v).perm = m.perm := by
  funext a
  simp only [Memory.write64, permUnchanged]

theorem wordReadPerm (m : Memory) (p v q : Word) (n : Nat)
    (h : m.canRead q n = true) : (m.write64 p v).canRead q n = true := by
  simp only [Memory.write64, BitVec.add_zero]
  repeat apply readPermPreserved
  exact h

theorem spanReadPerm (m : Memory) (p q : Word) (xs : List UInt8) (n : Nat)
    (h : m.canRead q n = true) : (writeSpan m p xs).canRead q n = true := by
  induction xs generalizing m p with
  | nil => exact h
  | cons x xs ih =>
    exact ih _ _ (readPermPreserved _ _ _ _ _ h)

def countTrace (base written : Word) : List Access :=
  [plain base 20, plain base 21, writeEvent base 22 written 8, plain base 23]

def afterCount (base : Word) (s : CPU) : CPU :=
  let value := reg s 2 - reg s 6 + reg s 4
  ((s.setMem (s.mem.write64 (reg s 3) value)).writeReg64 (g 6) value).setPC
    (site base (if reg s 4 = 0 then 28 else 24))

theorem countFrame (base : Word) (s : CPU) : CoreFrame s (afterCount base s) :=
  (frameMem _ _).trans <| (frameReg _ 6 _ (by decide)).trans <| framePC _ _

theorem publishCount (pc : s.pc = site base 20) (away : ∀ i < 30, site base i ≠ resume)
    (img : Image base s.mem) (live : s.status = .Running)
    (permit : s.mem.canWrite (reg s 3) 8 = true)
    (apart : ∀ i < 8, ∀ j < 120, atOffset (reg s 3) i ≠ atOffset base j) :
    Segment base resume s (countTrace base (reg s 3)) (afterCount base s) := by
  let difference := reg s 2 - reg s 6
  let value := difference + reg s 4
  let a := (s.writeReg64 (g 6) difference).setPC (site base 21)
  let b := (a.writeReg64 (g 6) value).setPC (site base 22)
  let c := (b.setMem (s.mem.write64 (reg s 3) value)).setPC (site base 23)
  have sub : (program base).evalInst ⟦20⟧ s = a := by
    change (program base).evalInst (.addSubShift .W64 .SUB (g 6) (g 2) (g 6) .LSL 0) s = _
    rw [subWord]
    exact nextSite base 20 _ pc
  have add : (program base).evalInst ⟦21⟧ a = b := by
    change (program base).evalInst (.addSubShift .W64 .ADD (g 6) (g 6) (g 4) .LSL 0) a = _
    rw [addWord]
    exact nextSite base 21 _ rfl
  have st : (program base).evalInst ⟦22⟧ b = c := by
    have p : s.mem.canWrite (s.regs.regs 3#5) 8 = true := permit
    simp [instructions, Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, Memory.writeSized, p, nextSite base 22 b rfl, c,
      b, a, State.advancePC, State.setMem, State.setPC, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write, pcAdvance]
  have branch : (program base).evalInst ⟦23⟧ c = afterCount base s := by
    change (program base).evalInst (.cbz .W64 false (g 4) 20) c = _
    rw [compareOffset _ _ 23 28 20 4 rfl (by decide)]
    simp [c, b, a, afterCount, State.setPC, State.setMem, State.writeReg64, value, difference,
      State.readReg64, RegFile.read, RegFile.write]
    funext i
    by_cases h : i = 6#5 <;> simp [h]
  have loadedAfter : Image base c.mem := preserveImage64 img apart _
  unfold countTrace
  refine advance ⟨20, by decide⟩ pc (away 20 (by decide)) live img sub ?_ <|
    advance ⟨21, by decide⟩ rfl (away 21 (by decide)) live img add rfl <|
    advance ⟨22, by decide⟩ rfl (away 22 (by decide)) live img st ?_ <|
    advance ⟨23, by decide⟩ rfl (away 23 (by decide)) live loadedAfter branch rfl <| .atEnd _
  · simp [observe, instructions, pc, plain]
  · simp [observe, instructions, evalAddrMode, writeEvent, b, a, State.setPC,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write]

def returned (resume : Word) (s : CPU) : CPU := (s.writeReg64 (g 0) 0).setPC resume

theorem finish (pc : s.pc = site base 28) (away : ∀ i < 30, site base i ≠ resume)
    (img : Image base s.mem) (live : s.status = .Running) (link : reg s 30 = resume) :
    Steps base resume s [plain base 28, plain base 29] (returned resume s) := by
  let a := (s.writeReg64 (g 0) 0).setPC (site base 29)
  have op₁ : (program base).evalInst ⟦28⟧ s = a := by
    simp [instructions, Program.evalInst, execInstWithSvc, execMoveWide, a, pc,
      State.advancePC, State.writeReg, State.writeReg64, State.setPC, pcAdvance]
  have op₂ : (program base).evalInst ⟦29⟧ a = returned resume s := by
    simp [instructions, Program.evalInst, execInstWithSvc, a, returned, State.setPC,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
    exact link
  have observed : observe ⟦28⟧ s = plain base 28 := by
    simp [observe, instructions, pc, plain]
  have f₁ := fetchImage img ⟨28, by decide⟩
  have f₂ := fetchImage img ⟨29, by decide⟩
  change (program base).fetchMem a.mem a.pc = some ⟦29⟧ at f₂
  rw [← observed]
  rw [← pc] at f₁
  refine Steps.step (pc ▸ away 28 (by decide)) live f₁ ?_
  rw [op₁]
  change Steps base resume a [observe ⟦29⟧ a] (returned resume s)
  refine Steps.step (away 29 (by decide)) live f₂ ?_
  rw [op₂]
  exact Steps.returned _ rfl live

end Quic.DerWrap.ARM64
