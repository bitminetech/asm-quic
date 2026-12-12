import Expected.QuicConnFindARM64
import Proofs.QuicPut24Contract
import Proofs.QuicRd8ARM64
import Proofs.QuicPersistentCongestionARM64Steps

namespace Quic.ConnFind.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract Registered
open Quic.Rd8.ARM64 (stableCell stableAll)
open Quic.PersistentCongestion.ARM64 (load_word store_word compare_inst compare_carry cmpFlags)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 1048576
set_option maxHeartbeats 7000000

private def instructions : List Instr :=
  [.ldr .W64 .X64 false (g 4) (.Offset (g 1) 0),
   .addSubImm .W64 .SUBS .xzr (g 4) 8 false,
   .bCond .NE 76,
   .ldr .W64 .X64 false (g 4) (.Offset (g 0) 0),
   .logicalImm .W64 .AND (g 5) (g 4) 65535,
   .ldr .W64 .X64 false (g 6) (.Offset (g 2) 920),
   .addSubShift .W64 .SUBS .xzr (g 5) (g 6) .LSL 0,
   .bCond .CS 56,
   .ldr .W64 .X64 false (g 6) (.Offset (g 2) 912),
   .moveWide .W64 .MOVZ (g 7) 2520 0,
   .dataProc3 .W64 .MADD (g 5) (g 5) (g 7) (g 6),
   .addSubShift .W64 .ADD (g 6) (g 2) (g 5) .LSL 0,
   .ldr .W32 .W32 false (g 7) (.Offset (g 6) 4),
   .cbz .W32 false (g 7) 32,
   .ldr .W64 .X64 false (g 7) (.Offset (g 6) 96),
   .addSubShift .W64 .SUBS .xzr (g 7) (g 4) .LSL 0,
   .bCond .NE 20,
   .ldr .W64 .X64 false (g 7) (.Offset (g 6) 8),
   .addSubImm .W64 .SUBS .xzr (g 7) 5 false,
   .bCond .EQ 8,
   .b 8,
   .moveWide .W64 .MOVZ (g 5) 0 0,
   .str .X64 (g 5) (.Offset (g 3) 0),
   .moveWide .W64 .MOVZ (g 0) 0 0,
   .ret (g 30)]

theorem image_decodes : words.map decode = instructions.map some := by decide +kernel

theorem image_matches (os : OS) : (words.flatMap Program.wordToBytesLE).map UInt8.ofBitVec = image os.profile := by
  cases os <;> decide +kernel

theorem fetchedAt {base target : Word} {s t u : State} {events : List Registered.TraceEvent}
    {event : Registered.TraceEvent} (i : Fin words.length) (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (notReturn : base + BitVec.ofNat 64 (4 * i.val) ≠ target)
    (seen : observe s (instructions[i.val]'(by exact i.isLt)) = event)
    (next : (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = t)
    (tail : Fetched (program base) target t events u) :
    Fetched (program base) target s (event :: events) u := by
  rw [← seen]
  apply Fetched.next running (by simpa [pc] using notReturn)
  · rw [pc]
    obtain ⟨aligned, executable, word⟩ := loaded i
    have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
      have atSite := congrArg (fun l : List (Option Instr) => l[i.val]?) image_decodes
      dsimp only at atSite
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
        List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
      exact Option.some.inj atSite
    simp only [program, Program.fetchMem, aligned, executable, word, decodes, Bool.not_true]
    rfl
  · rw [next]
    exact tail

theorem stableImage {base p : Address} {m : Memory} (value : Address) (loaded : HasImage base m)
    (apart : ∀ i j, i < 100 → j < 8 → base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) : HasImage base (m.write64 p value) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let a := base + BitVec.ofNat 64 (4 * i.val)
  have cells (j : Nat) (hj : j < 4) : (m.write64 p value).cells (a + BitVec.ofNat 64 j) =
      m.cells (a + BitVec.ofNat 64 j) := by
    apply stableCell
    intro k hk
    unfold a
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h : i.val < 25 := i.isLt
    exact apart (4 * i.val + j) k (by omega) hk
  have ⟨perm, _⟩ := stableAll a 4 cells
  change a.toNat % 4 = 0 ∧ (m.write64 p value).canExec a 4 = true ∧ (m.write64 p value).read32 a = _
  refine ⟨align, ?_, ?_⟩
  · simpa only [Memory.canExec, perm] using executable
  · change m.read32 a = _ at word
    rw [← word]
    simp only [Memory.read32, Memory.read8, cells 0 (by decide), cells 1 (by decide),
      cells 2 (by decide), cells 3 (by decide)]

end Quic.ConnFind.ARM64
