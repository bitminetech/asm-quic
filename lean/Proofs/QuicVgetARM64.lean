import Requirements.QuicVgetARM64
import Proofs.QuicVgetReference

namespace Quic.Vget.ARM64
open Arm64

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 5) (.Offset (.gpr 1) 0),
   .cbz .W64 false (.gpr 5) 76,
   .ldr .W32 .B8 false (.gpr 3) (.Offset (.gpr 0) 0),
   .bitfield .W64 .UBFM (.gpr 6) (.gpr 3) 6 63,
   .moveWide .W64 .MOVZ (.gpr 4) 1 0,
   .dataProc2 .W64 .LSLV (.gpr 4) (.gpr 4) (.gpr 6),
   .addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 4) .LSL 0,
   .bCond .CC 52,
   .str .X64 (.gpr 4) (.Offset (.gpr 2) 0),
   .logicalImm .W64 .AND (.gpr 6) (.gpr 3) 63,
   .moveWide .W64 .MOVZ (.gpr 7) 1 0,
   .addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 4) .LSL 0,
   .bCond .CS 20,
   .ldr .W32 .B8 false (.gpr 3) (.RegOffset (.gpr 0) (.gpr 7) .UXTX 0),
   .logicalShift .W64 .ORR (.gpr 6) (.gpr 3) (.gpr 6) .LSL 8,
   .addSubImm .W64 .ADD (.gpr 7) (.gpr 7) 1 false,
   .b (-20),
   .str .X64 (.gpr 6) (.Offset (.gpr 2) 8),
   .moveWide .W64 .MOVZ (.gpr 0) 0 0,
   .ret (.gpr 30),
   .moveWide .W64 .MOVZ (.gpr 0) 2 0,
   .ret (.gpr 30)]

theorem image_decodes : words.map decode = instructions.map some := by decide +kernel

theorem stableCell (m : Memory) (p a value : Word)
    (apart : ∀ i, i < 8 → a ≠ p + BitVec.ofNat 64 i) :
    (m.write64 p value).cells a = m.cells a := by
  have h0 := apart 0 (by decide)
  have h1 := apart 1 (by decide)
  have h2 := apart 2 (by decide)
  have h3 := apart 3 (by decide)
  have h4 := apart 4 (by decide)
  have h5 := apart 5 (by decide)
  have h6 := apart 6 (by decide)
  have h7 := apart 7 (by decide)
  simp only [Memory.write64, Memory.write8, h0, h1, h2, h3, h4, h5, h6, h7, if_false]

theorem stableAll {m n : Memory} (a : Word) (width : Nat)
    (cells : ∀ i, i < width → m.cells (a + BitVec.ofNat 64 i) = n.cells (a + BitVec.ofNat 64 i)) :
    (∀ p, m.allPerm p a width = n.allPerm p a width) ∧
    m.allNoLazyFree a width = n.allNoLazyFree a width := by
  induction width generalizing a with
  | zero => simp [Memory.allPerm, Memory.allNoLazyFree]
  | succ width ih =>
    have head := cells 0 (by omega)
    change m.cells (a + 0#64) = n.cells (a + 0#64) at head
    simp only [BitVec.add_zero] at head
    have tail : ∀ i, i < width → m.cells (a + 1#64 + BitVec.ofNat 64 i) =
        n.cells (a + 1#64 + BitVec.ofNat 64 i) := by
      intro i hi
      simpa only [instructions, BitVec.add_assoc, ← BitVec.ofNat_add] using cells (1 + i) (by omega)
    have ⟨perm, lazy⟩ := ih (a + 1#64) tail
    simp only [Memory.allPerm, Memory.allNoLazyFree, Memory.perm, Memory.isLazyFree, head, perm, lazy,
      and_self, implies_true]

def compareFlags (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

theorem compareCarry (a b : Word) : (compareFlags a b).c = decide (b.toNat ≤ a.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem fetchInstruction {base : Word} {m : Memory} (loaded : HasImage base m)
    (i : Fin words.length) :
    (program base).fetchMem m (relativeAddress base (4 * i.val)) =
      some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) image_decodes
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  simp only [program, Program.fetchMem, relativeAddress, aligned, executable, word, decodes, Bool.not_true]
  rfl

theorem stableImage (base p : Word) (m : Memory) (value : Word) (loaded : HasImage base m)
    (apart : Apart base imageBytes.length p 8) : HasImage base (m.write64 p value) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let a := relativeAddress base (4 * i.val)
  have cells (j : Nat) (hj : j < 4) : (m.write64 p value).cells (a + BitVec.ofNat 64 j) =
      m.cells (a + BitVec.ofNat 64 j) := by
    apply stableCell
    intro k hk
    unfold a relativeAddress
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h : i.val < 22 := i.isLt
    exact apart (4 * i.val + j) (by change 4 * i.val + j < 88; omega) k hk
  have ⟨perm, _⟩ := stableAll a 4 cells
  change a.toNat % 4 = 0 ∧ (m.write64 p value).canExec a 4 = true ∧ (m.write64 p value).read32 a = _
  refine ⟨align, ?_, ?_⟩
  · simpa only [Memory.canExec, perm] using executable
  · change m.read32 a = _ at word
    rw [← word]
    simp only [Memory.read32, Memory.read8, cells 0 (by decide), cells 1 (by decide),
      cells 2 (by decide), cells 3 (by decide)]

theorem wordLoad (base : Word) (s : State) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canRead (s.readReg64 (.gpr b) + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) off)) s =
      (s.writeReg64 (.gpr d) (s.mem.read64 (s.readReg64 (.gpr b) + off))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed, State.writeReg]

theorem wordStore (base : Word) (s : State) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canWrite (s.readReg64 (.gpr b) + off) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr d) (.Offset (.gpr b) off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr b) + off) (s.readReg64 (.gpr d)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, allowed]


private theorem byteLoad (base : Word) (s : State) (d : BitVec 5) (off : Word)
    (allowed : s.mem.canRead (s.readReg64 (.gpr 0) + off) 1 = true) :
    (program base).evalInst (.ldr .W32 .B8 false (.gpr d) (.Offset (.gpr 0) off)) s =
      (s.writeReg64 (.gpr d) ((s.mem.read8 (s.readReg64 (.gpr 0) + off)).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.regs.read 0#5 + off) 1 = true at allowed
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, allowed,
    State.readReg64, State.writeReg, State.writeReg64, State.advancePC]

private theorem fetchedAt {base : Word} {s t u : State} {trace : List Quic.Vget.TraceEvent}
    {event : Quic.Vget.TraceEvent} (i : Fin words.length)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = relativeAddress base (4 * i.val))
    (seen : observeStep s (instructions[i.val]'(by exact i.isLt)) = event)
    (next : (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = t)
    (tail : Fetched (program base) t trace u) :
    Fetched (program base) s (event :: trace) u := by
  rw [← seen]
  apply Fetched.next running
  · rw [pc]
    exact fetchInstruction loaded i
  · rw [next]
    exact tail

#print axioms image_decodes
end Quic.Vget.ARM64
