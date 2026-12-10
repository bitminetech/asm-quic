import Proofs.QuicNonceRISCV64Memory

noncomputable section
namespace Quic.Nonce.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def pcTrace (states : List RAMMachine) := states.map (fun m => m.regs.get? .PC)
def visit15 (states : List RAMMachine) (n : Nat) := states[n]?.bind (fun m => m.regs.get? .x15)

structure Walk (c : Context) (i n : Nat) (s : RAMMachine) (states : List RAMMachine)
    (t : RAMMachine) : Prop where
  path : Path s states t
  ready : LoopReady c (i + n) t
  pcs : pcTrace states = ((List.replicate n loopOffsets).flatten).map (fun off => some (pcAt c off))
  load : ∀ j, j < n → visit15 states (2 + 9 * j) = some (outputAt c (4 + (i + j)))
  store : ∀ j, j < n → visit15 states (5 + 9 * j) = some (outputAt c (4 + (i + j)))
  bytes : ∀ j, j < 16 → t.mem[(physicalAt c j).toNat]? = some (desired c (i + n) j)
  frame : ∀ a : Nat, (∀ j, j < 16 → a ≠ (physicalAt c j).toNat) → t.mem[a]? = s.mem[a]?

private theorem loopWalk (c : Context) (n i : Nat) (bound : i + n ≤ 8) (s : RAMMachine)
    (ready : LoopReady c i s)
    (memory : ∀ j, j < 16 → s.mem[(physicalAt c j).toNat]? = some (desired c i j)) :
    ∃ states t, Walk c i n s states t := by
  induction n generalizing i s with
  | zero =>
    exact ⟨[], s, .nil _, ready, rfl, (fun _ h => by omega),
      (fun _ h => by omega), memory, (fun _ _ => rfl)⟩
  | succ n ih =>
    have hi : i < 8 := by omega
    obtain ⟨states, t, run, next, pcs, load, store, mem⟩ := iteration c i hi ready
    have bytes : ∀ j, j < 16 → t.mem[(physicalAt c j).toNat]? = some (desired c (i + 1) j) := by
      intro j hj
      rw [mem]
      exact desiredStep c s i hi memory j hj
    obtain ⟨rest, u, tail⟩ := ih (i + 1) (by omega) t next bytes
    have len : states.length = 9 := by
      have lengths := congrArg List.length pcs
      simpa [loopOffsets] using lengths
    have index : i + 1 + n = i + (n + 1) := by omega
    refine ⟨states++rest, u, run.append tail.path, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [index] using tail.ready
    · change pcTrace (states ++ rest) = _
      rw [show pcTrace (states ++ rest) = pcTrace states ++ pcTrace rest from List.map_append]
      rw [show pcTrace states = _ from pcs, tail.pcs]
      simp only [List.replicate_succ, List.flatten_cons, List.map_append]
    · intro j hj
      cases j with
      | zero =>
        simpa [visit15, List.getElem?_append_left (by omega : 2 < states.length)] using load
      | succ j =>
        have h := tail.load j (by omega)
        have off : 2 + 9 * (j + 1) - states.length = 2 + 9 * j := by omega
        simp only [visit15, List.getElem?_append_right (by omega : states.length ≤ 2 + 9 * (j + 1)), off]
        simpa [visit15, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
    · intro j hj
      cases j with
      | zero =>
        simpa [visit15, List.getElem?_append_left (by omega : 5 < states.length)] using store
      | succ j =>
        have h := tail.store j (by omega)
        have off : 5 + 9 * (j + 1) - states.length = 5 + 9 * j := by omega
        simp only [visit15, List.getElem?_append_right (by omega : states.length ≤ 5 + 9 * (j + 1)), off]
        simpa [visit15, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
    · simpa only [index] using tail.bytes
    · intro a apart
      rw [tail.frame a apart, mem, iterationMem]
      exact patchRAM_outside _ _ _ _ (apart (4 + i) (by omega))

private theorem pcsInitial (c : Context) : pcTrace (initialStates c) =
    [0,2,6,10,12,14,18,20].map (fun off => some (pcAt c off)) := by
  have pc : c.p.entry.regs.get? .PC = some (pcAt c 0) := by simpa [pcAt] using c.pc
  simp [pcTrace, initialStates, initial0, initial1, initial2, initial3, initial4,
    initial5, initial6, initial7, pc]

private theorem pcAfterAt (c : Context) {states t} (path : Path c.p.entry states t)
    (i : Nat) (hi : i < states.length) :
    pcAfter c i = states[i].regs.get? .PC := by simp only [pcAfter, path.prefix i hi]

private theorem regAfterAt (c : Context) {states t} (path : Path c.p.entry states t)
    (i : Nat) (hi : i < states.length) (r : Register) :
    regAfter c i r = states[i]?.bind (fun m => m.regs.get? r) := by
  simp only [regAfter, path.prefix i hi, List.getElem?_eq_getElem hi, Option.bind_some]

private theorem tracePCs (c : Context) {states t} (path : Path c.p.entry states t)
    (pcs : pcTrace states = traceOffsets.map (fun off => some (pcAt c off))) :
    (traceOffsets.zipIdx |>.map fun (_, n) => pcAfter c n) = pcTrace states := by
  have len : traceOffsets.length = states.length := by
    simpa [pcTrace] using (congrArg List.length pcs).symm
  apply List.ext_getElem
  · simp [pcTrace, len]
  · intro n hl hr
    have hn : n < states.length := by simpa [pcTrace] using hr
    simp [List.getElem_zipIdx, pcTrace, pcAfterAt c path n hn]

theorem runContract : RunContract := by
  intro c
  obtain ⟨loops, s, walk⟩ := loopWalk c 8 0 (by decide) (initial8 c) (loopInitial c) (initialDesired c)
  let s1 := advance s (pcAt c 56) .x10 0
  let t := afterWrite s1 c.p.target
  have f1 : footprint c s1 := frameAdvance c walk.ready.stable _ _ _ (by simp [ScratchRegister])
  have f2 : footprint c t := frameAfterWrite c f1 _
  have suffix : Path s [s,s1] t := by
    refine .cons (retire_clearStatus c walk.ready.stable (by simpa using walk.ready.pc)) ?_
    exact .cons (retire_return c f1 (by simp)) (.nil _)
  let states := initialStates c ++ (loops ++ [s,s1])
  have path : Path c.p.entry states t := (initialPath c).1.append (walk.path.append suffix)
  have pcs : pcTrace states = traceOffsets.map (fun off => some (pcAt c off)) := by
    have appended (a b : List RAMMachine) : pcTrace (a ++ b) = pcTrace a ++ pcTrace b :=
      List.map_append
    dsimp only [states]
    rw [appended, appended]
    have tailPC : s.regs.get? .PC = some (pcAt c 54) := by simpa using walk.ready.pc
    rw [pcsInitial, walk.pcs]
    simp [pcTrace, traceOffsets, tailPC, s1]
  have len : states.length = 82 := by
    have h := congrArg List.length pcs
    simpa [pcTrace, show traceOffsets.length = 82 by decide] using h
  have loopLen : loops.length = 72 := by
    have h := congrArg List.length walk.pcs
    simpa [pcTrace, show ((List.replicate 8 loopOffsets).flatten).length = 72 by decide] using h
  have actual : (retireSteps 82).run c.p.entry = .ok true t := by simpa only [len] using path.run
  have initialReg (i : Nat) (hi : i < 8) (r : Register) :
      regAfter c i r = (initialStates c)[i]?.bind (fun m => m.regs.get? r) := by
    rw [regAfterAt c path i (by omega)]
    unfold states
    rw [List.getElem?_append_left (by simpa [initialStates] using hi)]
  have loopReg (i : Nat) (hi : i < 72) : regAfter c (8 + i) .x15 = visit15 loops i := by
    rw [regAfterAt c path (8 + i) (by omega)]
    unfold states visit15
    rw [List.getElem?_append_right (by simp [initialStates]), List.getElem?_append_left]
    · congr 2
      simp [initialStates]
    · simp [initialStates, loopLen, hi]
  refine ⟨t, actual, by simp [t,s1], by simp [t], f2.1, ?_, ?_, ?_⟩
  · intro i
    change t.mem[(physicalAt c i.val).toNat]? = _
    rw [show t.mem = s.mem by rfl, walk.bytes _ i.isLt, desiredFinal]
  · intro a apart
    rw [show t.mem = s.mem by rfl, walk.frame a apart]
    exact initialFrame c a apart
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (tracePCs c path pcs).trans pcs
    · simp [initialReg 0 (by decide), initialStates, initial0, c.keysReg]
    · simp [initialReg 1 (by decide), initialStates, initial1, initial0, c.keysReg]
    · simp [initialReg 2 (by decide), initialStates, initial2, initial1, initial0, c.numberReg]
    · simp [initialReg 3 (by decide), initialStates, initial3, initial2, initial1, initial0, c.outputReg]
    · simp [initialReg 4 (by decide), initialStates, initial4, initial3, initial2, initial1, initial0, c.outputReg]
    · simp [initialReg 5 (by decide), initialStates, initial5, initial4, initial3, initial2, initial1, initial0,
        c.outputReg]
    · intro i hi
      have load := walk.load i hi
      have store := walk.store i hi
      simp only [Nat.zero_add] at load store
      refine ⟨?_, ?_⟩
      · rw [show 10 + 9 * i = 8 + (2 + 9 * i) by omega]
        exact (loopReg (2 + 9 * i) (by omega)).trans load
      · rw [show 13 + 9 * i = 8 + (5 + 9 * i) by omega]
        exact (loopReg (5 + 9 * i) (by omega)).trans store

private theorem completeProof : completes := by
  intro c
  obtain ⟨t, h, z, pc, frame, _⟩ := runContract c
  exact ⟨t, h, z, pc, frame⟩

private theorem outputProof : correctOutput := by
  intro c
  obtain ⟨t, h, _, _, _, result, _⟩ := runContract c
  exact ⟨t, h, result⟩

private theorem frameProof : memoryFrame := by
  intro c
  obtain ⟨t, h, _, _, _, _, frame, _⟩ := runContract c
  exact ⟨t, h, frame⟩

private theorem traceProof : traceAgreement := by
  intro c
  obtain ⟨_, _, _, _, _, _, _, trace⟩ := runContract c
  exact trace

private theorem priorProof : priorIndependent := by
  intro c d iv pn
  obtain ⟨t, hc, cf⟩ := outputProof c
  obtain ⟨u, hd, df⟩ := outputProof d
  exact ⟨t, u, hc, hd, fun i => by rw [cf i, df i, iv, pn]⟩

theorem equal : EqualExpected := by
  unfold EqualExpected
  constructor <;> first
    | exact completeProof
    | exact outputProof
    | exact frameProof
    | exact traceProof
    | exact priorProof
    | exact ⟨traceProof, frameProof⟩
    | exact ⟨outputProof, frameProof⟩

end Quic.Nonce.RISCV64

#print axioms Quic.Nonce.RISCV64.equal
