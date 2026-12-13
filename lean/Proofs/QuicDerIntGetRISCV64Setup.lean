import Proofs.QuicDerIntGetRISCV64Memory
import Proofs.QuicDerIntGetRISCV64Values

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerIntGet.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def setupTrace (p : Public) : List Access :=
  [event p.entry 136, event p.entry 140, writeAt p.entry 144 p.next 8,
   event p.entry 148, event p.entry 152] ++
  (if p.lengthOctet = 33 then [event p.entry 156, event p.entry 160] else []) ++
  [event p.entry 164, event p.entry 168, event p.entry 172]

def zeroEntry (p : Public) : Nat := if p.zeroCount = 0 then 192 else 176

theorem overrideControl {a b c : RAMMachine}
    (x : {b with regs := a.regs, mem := a.mem} = a)
    (y : {c with regs := b.regs, mem := b.mem} = b) :
    {c with regs := a.regs, mem := a.mem} = a :=
  (congrArg (fun t : RAMMachine => {t with regs := a.regs, mem := a.mem}) y).trans x

theorem length_small {p : Public} {sgn : Bool} (ok : path p = .accepted sgn) :
    0 < p.lengthOctet ∧ p.lengthOctet ≤ 33 := by
  obtain ⟨_, _, pos, upper, _, _, _⟩ := path_accept p sgn ok
  unfold Public.copyCount Public.skip at pos upper
  split at pos <;> split at upper <;> omega

theorem zeroBranch {z : Nat} (small : z < 2^64) :
    (if branchTest .BEQ (BitVec.ofNat 64 z) 0 then 192 else 172+4) =
      (if z = 0 then 192 else 176) := by
  by_cases eq : z = 0 <;> simp [branchEq, wordNat small, eq]

theorem setup {l s m f} (h : Loaded l s) (a : Located l s m 136 f)
    (p := key l s) (same : p = key l s := by rfl)
    (sgn : Bool) (accept : path p = .accepted sgn)
    (x10 : f .x10 = address p.input (p.start+2)) (x12 : f .x12 = p.next)
    (x13 : f .x13 = p.magnitude) (x14 : f .x14 = BitVec.ofNat 64 p.start)
    (x16 : f .x16 = BitVec.ofNat 64 p.lengthOctet) :
    ∃ t q, Executes (setupTrace p) m t ∧ Located l s t (zeroEntry p) q ∧
      q .x10 = address p.input p.copyOffset ∧ q .x13 = p.magnitude ∧
      q .x15 = BitVec.ofNat 64 p.zeroCount ∧ q .x16 = BitVec.ofNat 64 p.copyCount ∧
      liveByte s t = liveByte s (patchNext l s m (BitVec.ofNat 64 p.endOffset)) ∧
      {t with regs := m.regs, mem := m.mem} = m := by
  subst p
  obtain ⟨cap, _, _, copyBound, _, _, _⟩ := path_accept (key l s) sgn accept
  obtain ⟨lenPos, lenBound⟩ := length_small accept
  have capFit := Nat.le_trans cap h.geometry.declaredNext
  have immTwo : sign_extend (m := 64) (2#12) = 2#64 := by decide
  have immOne : sign_extend (m := 64) (1#12) = 1#64 := by decide
  have immNeg : sign_extend (m := 64) (-1#12) = -1#64 := by decide
  have imm32 : sign_extend (m := 64) (32#12) = 32#64 := by decide
  have imm33 : sign_extend (m := 64) (33#12) = 33#64 := by decide
  have e0 := (a.math h .x14 .x14 .x16 .ADD .i136 (by decide)).append fun b =>
    b.add h .x14 (some .x14) 2 .i140 (by decide)
  obtain ⟨m144, to144, a144, mem144, c144⟩ := e0.finished
  let first := f.set .x14 (mathResult .ADD (f .x14) (f .x16))
  let second := first.set .x14 (rvOperand first (some .x14) + sign_extend (m := 64) (2#12))
  have eEnd : rvOperand second (some .x14) = BitVec.ofNat 64 (key l s).endOffset := by
    simp [first, second, Assignment.set, rvOperand, mathResult, x14, x16, Public.endOffset, immTwo,
      BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm]
  obtain ⟨m148, store, a148, written, c148⟩ := (a144.storeNext h (some .x14) .success capFit
    (by simpa [Assignment.set] using x12)).finished
  have afterStore : liveByte s m148 = liveByte s (patchNext l s m (BitVec.ofNat 64 (key l s).endOffset)) := by
    rw [written]
    change liveByte s (patchNext l s m144 (rvOperand second (some .x14))) = _
    rw [eEnd]
    unfold liveByte patchNext
    rw [patchWord_mem_congr mem144]
  have e1 := a148.add h .x5 none 33 .i148 (by decide)
  have btest (j : Nat) (goal : (if (key l s).lengthOctet ≠ 33 then 164 else 156) = j) :
      (if branchTest .BNE (f .x16) (0#64 + sign_extend (m := 64) (33#12))
        then 164 else 156) = j := by
    have u : (key l s).lengthOctet < 2^64 := by omega
    simpa [branchNe, imm33, x16, wordNat u, ne_comm] using goal
  have suffix {w : RAMMachine} {r : Assignment} (aw : Located l s w 164 r)
      (r10 : r .x10 = address (key l s).input (key l s).copyOffset) (r13 : r .x13 = (key l s).magnitude)
      (r16 : r .x16 = BitVec.ofNat 64 (key l s).copyCount) :
      ∃ u q, Executes [event (key l s).entry 164, event (key l s).entry 168, event (key l s).entry 172] w u ∧
        Located l s u (zeroEntry (key l s)) q ∧
        q .x10 = address (key l s).input (key l s).copyOffset ∧ q .x13 = (key l s).magnitude ∧
        q .x15 = BitVec.ofNat 64 (key l s).zeroCount ∧ q .x16 = BitVec.ofNat 64 (key l s).copyCount ∧
        u.mem = w.mem ∧ {u with regs := w.regs, mem := w.mem} = w := by
    have pre := (aw.add h .x15 none 32 .i164 (by decide)).append fun c =>
      c.math h .x15 .x15 .x16 .SUB .i168 (by decide)
    have natZero : 32#64 - BitVec.ofNat 64 (key l s).copyCount = BitVec.ofNat 64 (key l s).zeroCount :=
      wordSub (by decide) copyBound
    have done := pre.append fun c => c.branch h (some .x15) none .BEQ
      (j := zeroEntry (key l s)) .i172 (by
        simp [Assignment.set, rvOperand, mathResult, imm32, r16, natZero]
        exact zeroBranch (by unfold Public.zeroCount; omega))
    obtain ⟨u, exec, loc, mem, ctrl⟩ := done.finished
    exact ⟨u, _, exec, loc, by simpa [Assignment.set] using r10,
      by simpa [Assignment.set] using r13,
      by simp [Assignment.set, rvOperand, mathResult, imm32, r16, natZero],
      by simpa [Assignment.set] using r16, mem, ctrl⟩
  by_cases pad : (key l s).lengthOctet = 33
  · have b156 := e1.append fun b => b.branch h (some .x16) (some .x5) .BNE (dest := 164) (j := 156) .i152
        (by simpa [Assignment.set, rvOperand] using btest 156 (by simp [pad]))
    have e_pad := (b156.append fun b => b.add h .x10 (some .x10) 1 .i156 (by decide)).append fun b =>
      b.add h .x16 (some .x16) (-1) .i160 (by decide)
    obtain ⟨w, rw, aw, mw, cw⟩ := e_pad.finished
    obtain ⟨u, q, ru, au, u10, u13, u15, u16, mu, cu⟩ := suffix aw
      (by simp [Assignment.set, rvOperand, x10, Public.copyOffset, Public.skip, pad, immOne, nextAddress])
      (by simpa [Assignment.set] using x13)
      (by simp [Assignment.set, rvOperand, x16, Public.copyCount, Public.skip, pad, immNeg] <;> decide)
    refine ⟨u, q, ?_, au, u10, u13, u15, u16, ?_, overrideControl c144 (overrideControl c148 (overrideControl cw cu))⟩
    · simpa [setupTrace, pad, List.append_assoc] using to144.append (store.append (rw.append ru))
    · unfold liveByte at *
      rw [mu, mw]
      exact afterStore
  · have b164 := e1.append fun b => b.branch h (some .x16) (some .x5) .BNE (dest := 164) (j := 164) .i152
        (by simpa [Assignment.set, rvOperand] using btest 164 (by simp [pad]))
    obtain ⟨w, rw, aw, mw, cw⟩ := b164.finished
    obtain ⟨u, q, ru, au, u10, u13, u15, u16, mu, cu⟩ := suffix aw
      (by simpa [Assignment.set, Public.copyOffset, Public.skip, pad] using x10)
      (by simpa [Assignment.set] using x13)
      (by simpa [Assignment.set, Public.copyCount, Public.skip, pad] using x16)
    refine ⟨u, q, ?_, au, u10, u13, u15, u16, ?_, overrideControl c144 (overrideControl c148 (overrideControl cw cu))⟩
    · simpa [setupTrace, pad, List.append_assoc] using to144.append (store.append (rw.append ru))
    · unfold liveByte at *
      rw [mu, mw]
      exact afterStore

end Quic.DerIntGet.RISCV64
