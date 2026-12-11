import Proofs.QuicCrxTouchesRISCV64Run
import Std.Tactic.BVDecide

namespace Quic.CrxTouches.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Reference.CrxTouches (result)

private theorem offsetAdd (p : Address) (i j : Nat) :
    p + BitVec.ofNat 64 i + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (i + j) := by
  simp only [BitVec.ofNat_add, BitVec.add_assoc]

theorem wordRead (mapping : LinuxMapping) (p : Address) : word mapping p = Registered.read64 mapping.byteAt p := by
  simp only [word, mappedBytes, BitVec.add_assoc]
  unfold Registered.read64
  simp only [show List.range 8 = [0,1,2,3,4,5,6,7] by decide, List.foldl_cons, List.foldl_nil]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append]
  simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  change i < 64 at hi
  simp only [Nat.sub_sub, show 8+8=16 by decide, show 8+16=24 by decide,
    show 8+24=32 by decide, show 8+32=40 by decide, show 8+40=48 by decide,
    show 8+48=56 by decide]
  have bands : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨
      (24 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨
      (48 ≤ i ∧ i < 56) ∨ 56 ≤ i := by omega
  rcases bands with h | ⟨lo, hi'⟩ | ⟨lo, hi'⟩ | ⟨lo, hi'⟩ | ⟨lo, hi'⟩ |
      ⟨lo, hi'⟩ | ⟨lo, hi'⟩ | lo <;>
    simp (disch := omega) only [if_pos, if_neg, decide_eq_true, decide_eq_false,
      BitVec.getLsbD_of_ge, Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false,
      Bool.not_true, Bool.not_false]

private theorem getPair (mapping : LinuxMapping) (p : Address) (n i : Nat)
    (h : i < (pairsFrom mapping p n).length) :
    (pairsFrom mapping p n)[i] = pairAt mapping (p + BitVec.ofNat 64 (16 * i)) := by
  induction n generalizing p i with
  | zero => simp [pairsFrom] at h
  | succ n ih =>
    cases i with
    | zero => simp [pairsFrom]
    | succ i =>
      have next : i < (pairsFrom mapping (p+16) n).length := by
        rw [pairsFrom_length] at h ⊢
        omega
      simp only [pairsFrom, List.getElem_cons_succ]
      rw [ih (p+16) i next]
      congr 1
      rw [show 16 * (i+1) = 16 + 16 * i by omega, BitVec.ofNat_add, BitVec.add_assoc]
      rfl

theorem layout (mapping : LinuxMapping) (ranges query : Address) :
    pairAt mapping query = Registered.interval mapping.byteAt query ∧
    pairsFrom mapping (ranges+8) (word mapping ranges).toNat =
      Registered.received mapping.byteAt ranges := by
  constructor
  · simp [pairAt, Registered.interval, wordRead]
  · unfold Registered.received
    rw [← wordRead]
    apply List.ext_getElem
    · simp [pairsFrom_length]
    · intro i hi hj
      rw [getPair mapping (ranges+8) _ i hi, List.getElem_map, List.getElem_range]
      erw [offsetAdd ranges 8 (16 * i)]
      simp [pairAt, Registered.interval, wordRead]

/-- Coherent projection of the virtual loans onto distinct ordinary RAM.
    Unmapped addresses have the same default byte before and after execution. -/
structure OutputProjection (mapping : LinuxMapping) (initial : RAMMachine)
    (output physical : Address) where
  translate : Address → Option Address
  initialView : ∀ a, mapping.byteAt a =
    ((translate a).bind fun p => initial.mem[p.toNat]?).getD 0
  outputView : ∀ i, i < 8 →
    translate (output + BitVec.ofNat 64 i) = some (physical + BitVec.ofNat 64 i)
  noAlias : ∀ a p, translate a = some p → ∀ i, i < 8 →
    p = physical + BitVec.ofNat 64 i → a = output + BitVec.ofNat 64 i

def OutputProjection.bytes {mapping : LinuxMapping} {initial : RAMMachine}
    {output physical : Address} (view : OutputProjection mapping initial output physical)
    (s : RAMMachine) : Registered.Bytes :=
  fun a => ((view.translate a).bind fun p => s.mem[p.toNat]?).getD 0

private theorem writeProjection (mapping : LinuxMapping) (initial : RAMMachine)
    (output physical value : Address) (view : OutputProjection mapping initial output physical) :
    view.bytes (patchWord initial physical value) =
      Registered.write64 mapping.byteAt output value := by
  funext a
  unfold OutputProjection.bytes Registered.write64
  by_cases inside : (a-output).toNat < 8
  · rw [if_pos inside]
    let i := (a-output).toNat
    have addr : a = output + BitVec.ofNat 64 i := by
      unfold i
      rw [BitVec.ofNat_toNat]
      bv_omega
    change _ = (value >>> (8 * i)).truncate 8
    rw [addr, view.outputView i inside]
    simp only [Option.bind_some]
    rw [patchWord_byte initial physical value i inside]
    rfl
  · rw [if_neg inside, view.initialView]
    cases h : view.translate a with
    | none => rfl
    | some p =>
      simp only [Option.bind_some]
      rw [patchWord_outside]
      intro i hi equal
      apply inside
      have atOutput := view.noAlias a p h i hi (BitVec.eq_of_toNat_eq equal)
      have diff : a-output = BitVec.ofNat 64 i := by rw [atOutput]; bv_omega
      rw [diff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hi

theorem fetchedByteExecution (mapping : LinuxMapping) (base : Address) (s : RAMMachine)
    (runtime : Runtime mapping base s)
    (ranges query output physical target : Address) (input : Inputs s ranges query output)
    (pc : At base 0 s) (link : s.regs.get? .x1 = some target)
    (retAligned : Sail.BitVec.access target 0 = 0#1)
    (readCount : ∀ stage, SameEnvironment s stage → LoadRAM mapping stage ranges)
    (readQuery : ReadPair mapping s query)
    (limit : (word mapping ranges).toNat ≤ 4)
    (readWindow : ReadWindow mapping s (ranges+8) (word mapping ranges).toNat)
    (write : OutputRAM mapping base s output physical)
    (view : OutputProjection mapping s output physical) :
    let args : Registered.Inputs := ⟨ranges, query, output⟩
    let sites := [0,2,4,6,8] ++
      path (scan (Registered.interval mapping.byteAt query)
        (Registered.received mapping.byteAt ranges)).1 ++ [34,36,38]
    ∃ t, Steps base sites s t ∧
      view.bytes t = Registered.resultBytes mapping.byteAt args ∧
      t.regs.get? .PC = some target ∧ Arg.a0.has t 0 ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → (∀ a : Arg, r ≠ a.reg) →
        t.regs.get? r = s.regs.get? r) ∧
      sites.length ≤ 8 * ((word mapping ranges).toNat + 1) + 8 := by
  have ⟨queryLayout, receivedLayout⟩ := layout mapping ranges query
  obtain ⟨t, steps, frame, targetPC, status, bound⟩ :=
    fetchedExecution mapping base s runtime ranges query output physical target input pc link
      retAligned readCount readQuery limit readWindow write
  dsimp only at steps ⊢
  rw [queryLayout, receivedLayout] at steps frame
  refine ⟨t, steps, ?_, targetPC, status, ?_, ?_⟩
  · unfold OutputProjection.bytes
    rw [frame.1]
    exact writeProjection _ _ _ _ _ view
  · intro r np nn na
    rw [frame.2 r np nn na]
    exact congrArg (fun (regs : _) => regs.get? r) (wordPatchRegs _ _ _)
  · rw [← queryLayout, ← receivedLayout]
    exact bound

end Quic.CrxTouches.RISCV64
