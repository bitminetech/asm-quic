import Proofs.QuicCidPutARM64Memory

namespace Quic.CidPut.ARM64

open Arm64 Contract Quic.Baseline
open Quic.Copy (address Inside)
open Quic.Put24.Contract (Load)

def setupMemory (s : State) (words : Nat) : Memory :=
  match words with
  | 0 => s.mem
  | words + 1 =>
    (setupMemory s words).write64 (address (s.readReg64 .x2) (words * 8))
      (if words = 0 then s.mem.read64 (s.readReg64 .x1) else 0)

def setupState (s : State) (n : Nat) : State :=
  if n = 0 then s
  else
    let t := s.writeReg64 .x3 (s.mem.read64 (s.readReg64 .x1))
    let t := if n = 6 then t.writeReg64 .x2 (address (s.readReg64 .x2) 8) else t
    (t.setMem (setupMemory s (min (n - 1) 4))).setPC (site s.pc n)

theorem setupRegFrame {s : State} {n : Nat} {r : BitVec 5}
    (two : r ≠ 2#5) (three : r ≠ 3#5) :
    (setupState s n).regs.regs r = s.regs.regs r := by
  by_cases zero : n = 0
  · simp [setupState, zero]
  · by_cases finish : n = 6 <;>
      simp [setupState, zero, finish, State.setMem, State.setPC, State.writeReg64, RegFile.write, two, three]

theorem setupPerm (s : State) (n : Nat) (p : BitVec 64) :
    (setupMemory s n).perm p = s.mem.perm p := by
  induction n with
  | zero => rfl
  | succ n ih => simp [setupMemory, unchangedPerm64, ih]

theorem setupFrame (s : State) (n : Nat) (p : BitVec 64)
    (apart : ∀ i, i < n * 8 → p ≠ address (s.readReg64 .x2) i) :
    (setupMemory s n).read8 p = s.mem.read8 p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold setupMemory
    rw [wordFrame, ih]
    · exact fun i hi => apart i (by omega)
    · intro i hi
      rw [addressOf]
      exact apart _ (by omega)

theorem initializedByte (s : State) (valid : (s.readReg64 .x2).toNat + 32 ≤ 2^64)
    (words i : Nat) (bound : words ≤ 4) (hi : i < words * 8) :
    (setupMemory s words).read8 (address (s.readReg64 .x2) i) =
      if i < 8 then ((s.mem.read64 (s.readReg64 .x1) >>> (8 * i)).setWidth 8) else 0 := by
  induction words with
  | zero => omega
  | succ words ih =>
    by_cases old : i < words * 8
    · unfold setupMemory
      rw [wordFrame, ih (by omega) old]
      intro j hj same
      rw [addressOf] at same
      have x := Quic.Copy.address_toNat (s.readReg64 .x2) i (by omega)
      have y := Quic.Copy.address_toNat (s.readReg64 .x2) (words * 8 + j) (by omega)
      have e := congrArg BitVec.toNat same
      omega
    · have jsmall : i - words * 8 < 8 := by omega
      have idx : words * 8 + (i - words * 8) = i := by omega
      unfold setupMemory
      rw [← idx, ← addressOf, wordRead _ _ _ _ jsmall]
      by_cases wordZero : words = 0
      · subst words
        simp [show i < 8 by omega]
      · have large : ¬ i < 8 := by omega
        simp [wordZero, idx, large]

theorem setupLoaded {os : OS} {load : Load os.profile} {s : State} (h : Entry load s)
    (n : Nat) (bound : n ≤ 4) : HasImage load.actualEntry (setupMemory s n) := by
  induction n with
  | zero => exact h.loaded
  | succ n ih =>
    unfold setupMemory
    apply preserveImage64 (ih (by omega))
    intro i hi j hj same
    change address (address (s.readReg64 .x2) (n * 8)) i = address load.actualEntry j at same
    rw [addressOf] at same
    have written : (region (key load s).dst 32).Contains (address load.actualEntry j) :=
      same ▸ insideOf h.geometry.dstValid (show n * 8 + i < 32 by omega)
    have code : (region (key load s).entry
      (imageSize os.profile + if os.profile = .linuxRV then 2 else 0)).Contains
        (address load.actualEntry j) := by
      apply insideOf h.geometry.codeValid
      cases os <;> exact hj
    exact h.geometry.separatedImage _ written code

set_option linter.unusedSimpArgs false in
theorem setupExec {os : OS} {load : Load os.profile} {s : State} (h : Entry load s)
    {es : List Access} {out : State} (tail : Executes load.actualEntry es (setupState s 6) out) :
    Executes load.actualEntry (setupTrace (key load s) ++ es) s out := by
  let base := load.actualEntry
  have pc0 : s.pc = site base 0 := by simpa [site, address] using h.pc
  have atPC (n : Nat) (positive : n ≠ 0) : (setupState s n).pc = site base n := by
    simp [setupState, positive, State.setMem, State.setPC, h.pc, base]
  have live (n : Nat) : (setupState s n).status = .Running := by
    by_cases zero : n = 0 <;> by_cases endSetup : n = 6 <;>
      simp [setupState, zero, endSetup, State.writeReg64, State.setMem, State.setPC, h.running]
  have writable (n : Nat) (hn : n < 4) :
      (setupMemory s n).canWrite (address (s.readReg64 .x2) (n*8)) 8 = true := by
    unfold Memory.canWrite
    rw [allPermCongr (setupPerm s n)]
    simpa [Nat.mul_comm] using h.writableWords n hn
  have w0 : s.mem.canWrite (s.regs.regs 2#5) 8 = true := by
    simpa [State.readReg64, RegFile.read, address] using writable 0 (by decide)
  have w1 : (setupMemory s 1).canWrite (s.regs.regs 2#5 + 8) 8 = true := writable 1 (by decide)
  have w2 : (setupMemory s 2).canWrite (s.regs.regs 2#5 + 16) 8 = true := writable 2 (by decide)
  have w3 : (setupMemory s 3).canWrite (s.regs.regs 2#5 + 24) 8 = true := writable 3 (by decide)
  have read : s.mem.canRead (s.regs.regs 1#5) 8 = true := h.readableCount
  have add8 (v : BitVec 64) : (AddWithCarry64 v 8#64 false).1 = v + 8#64 :=
    Quic.Copy.ARM64.noCarryAdd v 8
  simp [setupMemory, State.readReg64, RegFile.read, address] at w1 w2 w3
  have step (n : Fin 6) :
      (program base).evalInst instructions[n.val]! (setupState s n.val) = setupState s (n.val + 1) := by
    have choices : n.val = 0 ∨ n.val = 1 ∨ n.val = 2 ∨ n.val = 3 ∨ n.val = 4 ∨ n.val = 5 := by
      have := n.isLt
      omega
    obtain ⟨n, _⟩ := n
    dsimp only at choices ⊢
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [instructions, setupState, setupMemory, Program.evalInst, execInstWithSvc, evalAddrMode,
        checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized,
        evalAddSub, State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC,
        State.setPC, State.setMem, RegFile.write, RegFile.read, h.pc, base, pcAdvance, site, address,
        BitVec.add_assoc, read, w0, w1, w2, w3, add8]
  have run (n : Fin 6) {rest : List Access}
      (next : Executes base rest (setupState s (n.val + 1)) out) :
      Executes base (observation instructions[n.val]! (setupState s n.val) :: rest)
        (setupState s n.val) out := by
    have pc : (setupState s n.val).pc = site base n.val := by
      by_cases zero : n.val = 0
      · rw [zero]; exact pc0
      · exact atPC _ zero
    have img : HasImage base (setupState s n.val).mem := by
      by_cases zero : n.val = 0
      · rw [zero]; exact h.loaded
      · simpa [setupState, zero, State.setMem, State.setPC] using
          setupLoaded h (min (n.val - 1) 4) (Nat.min_le_right _ _)
    have idx : n.val < words.length := by have := n.isLt; change n.val < 13; omega
    have get : instructions[n.val]! = instructions[n.val]'(by exact idx) := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by exact idx)]
      rfl
    have fetch := fetchImage base _ img ⟨n.val, idx⟩
    rw [← pc, ← get] at fetch
    exact .next (live _) fetch (step n ▸ next)
  have steps := run ⟨0, by decide⟩ (run ⟨1, by decide⟩ (run ⟨2, by decide⟩
    (run ⟨3, by decide⟩ (run ⟨4, by decide⟩ (run ⟨5, by decide⟩ tail)))))
  simpa [setupTrace, key, setupState, instructions, observation, evalAddrMode, State.setPC,
    State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, h.pc, base,
    site, address] using steps

end Quic.CidPut.ARM64
