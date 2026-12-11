import Expected.QuicSetLossTimerRISCV64ABI
import Proofs.QuicSetLossTimerRISCV64Bytes

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

private theorem savedRegUnchanged (s : RAMMachine) (base sp : Word)
    (values physical : Nat → Word) (r : Register)
    (notPC : r ≠ .PC) (notNext : r ≠ .nextPC) (notSP : r ≠ .x2) (n : Nat) :
    (stageAt (entrySaved base sp s values physical n) base off).regs.get? r = s.regs.get? r := by
  induction n with
  | zero =>
    simp only [entrySaved, registerAt, setPC, stageAt, read_put_other _ _ _ _ notPC,
      read_put_other _ _ _ _ notNext, read_put_other _ _ _ _ notSP]
  | succ n ih =>
    simp only [entrySaved, setPC, stageAt, Quic.CloseTimer.RISCV64.wordRegs,
      read_put_other _ _ _ _ notNext, read_put_other _ _ _ _ notPC] at ih ⊢
    exact ih

private theorem finFive (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
  rcases cases with h | h | h | h | h <;> first
    | exact Or.inl (Fin.ext h)
    | exact Or.inr (Or.inl (Fin.ext h))
    | exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))

private theorem savedValue (entry : ABIExecutionAccess base stack conn clock r s) (i : Fin 5) :
    readSavedRegister s i = some (entry.prologue.values i) := by
  let p := entry.prologue
  let sp := stack - 64
  let staged := stageAt (entrySaved base sp s p.values p.physical i.val) base (saveOffset i + 2)
  have ran := (p.spill i).2.1
  change (rX_bits (.Regidx (savedRegister i))).run staged = .ok (p.values i) staged at ran
  obtain ⟨v, original⟩ := entry.initialized i
  have atStage (reg : Register) (a : reg ≠ .PC) (b : reg ≠ .nextPC) (c : reg ≠ .x2) :
      staged.regs.get? reg = s.regs.get? reg :=
    savedRegUnchanged s base sp p.values p.physical reg a b c i.val
  rw [original]
  suffices (rX_bits (.Regidx (savedRegister i))).run staged = .ok v staged by
    rw [ran] at this
    cases this
    rfl
  rcases finFive i with rfl | rfl | rfl | rfl | rfl
  · simpa [savedRegister, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read staged .x1 v ((atStage _ (by decide) (by decide) (by decide)).trans original)
  · simpa [savedRegister, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read staged .x18 v ((atStage _ (by decide) (by decide) (by decide)).trans original)
  · simpa [savedRegister, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read staged .x19 v ((atStage _ (by decide) (by decide) (by decide)).trans original)
  · simpa [savedRegister, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read staged .x20 v ((atStage _ (by decide) (by decide) (by decide)).trans original)
  · simpa [savedRegister, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read staged .x9 v ((atStage _ (by decide) (by decide) (by decide)).trans original)

private theorem spilledByte (base sp : Word) (s : RAMMachine)
    (values physical : Nat → Word) (clockPhysical : Word)
    (layout : SavedLayout sp physical clockPhysical) (i : Fin 5) (j : Nat) (within : j < 8)
    (n : Nat) (after : i.val < n) (bound : n ≤ 5) :
    (entrySaved base sp s values physical n).mem[ByteAddress (physical i) j]? =
      some (((values i) >>> (8 * j)).setWidth 8) := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (patchWord (entrySaved base sp s values physical n) (physical n) (values n)).mem[
      ByteAddress (physical i) j]? = _
    by_cases last : i.val = n
    · simpa only [ByteAddress, last] using
        patchWord_byte (entrySaved base sp s values physical n) (physical n) (values n) j within
    · rw [patchWord_outside]
      · exact ih (by omega) (by omega)
      · intro k hk
        let slot : Fin 5 := ⟨n, by omega⟩
        exact layout.distinct i slot (fun eq => last (congrArg Fin.val eq)) j k within hk

private theorem mappedBit (m : LinuxMapping) (p : Word) (n byte i : Nat)
    (within : byte < n) (bit : i < 8) :
    (mappedBytes m p n).getLsbD (8 * byte + i) = (m.byteAt (p + BitVec.ofNat 64 byte)).getLsbD i := by
  induction n generalizing p byte with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have first : byte = 0 := by omega
      subst byte
      simp [mappedBytes]
    | succ n =>
      change (mappedBytes m (p + 1#64) (n + 1) ++ m.byteAt p).getLsbD (8 * byte + i) = _
      rw [BitVec.getLsbD_append]
      cases byte with
      | zero => simp [bit]
      | succ byte =>
        have above : ¬8 * (byte + 1) + i < 8 := by omega
        have left : 8 * (byte + 1) + i - 8 = 8 * byte + i := by omega
        simp only [above, if_false, left]
        rw [ih _ _ (by omega), BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, Nat.add_comm 1 byte]

private theorem mappedWord (m : LinuxMapping) (p value : Word)
    (bytes : ∀ j < 8, m.byteAt (p + BitVec.ofNat 64 j) = (value >>> (8 * j)).setWidth 8) :
    mappedBytes m p 8 = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have idx : 8 * (i / 8) + i % 8 = i := by omega
  have byte : i / 8 < 8 := by omega
  have bit : i % 8 < 8 := by omega
  conv => lhs; rw [← idx, mappedBit m p 8 _ _ byte bit]
  rw [bytes _ byte]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, bit, decide_true, Bool.true_and]
  rw [idx]

private theorem restoreFromLayout (entry : ABIExecutionAccess base stack conn clock r s)
    (pc : s.regs.get? .PC = some base) (sp : s.regs.get? .x2 = some stack)
    (con : s.regs.get? .x10 = some conn) (time : s.regs.get? .x11 = some clock)
    (fetched : Fetched base s (entryTrace base (stack - 64)) entered)
    (dispatch : DispatchAccess base (stack - 64) conn clock r entered)
    (body : DispatchFetched base (stack - 64) conn clock r entered ready dispatch)
    (exit : EpilogueAccess base conn (stack - 64) (choose r) ready)
    (readback : ReturnReadback base conn (stack - 64) (choose r) ready entry.prologue.physical exit) :
    RestoredFrame exit.mapping (stack - 64) s := by
  let p := entry.prologue
  let stackFrame := stack - 64
  let saved := entrySaved base stackFrame s p.values p.physical 5
  have setup := p.setup
  obtain ⟨execution, _, _, _, _, _, mem⟩ :=
    entry_equal p.mapping base stack conn clock p.clockPhysical s p.values p.physical
      pc sp con time p.allocate p.spill setup.1 setup.2.1 setup.2.2.1 setup.2.2.2.1
      setup.2.2.2.2.1 setup.2.2.2.2.2
  have enteredMem : entered.mem = (patchWord saved p.clockPhysical clock).mem := by
    rw [fetchedDeterministic fetched execution]
    exact mem
  have scratch := dispatchFrame entry.layout.stores body
  have sameValue (i : Fin 5) :
      readSavedRegister s i = some (mappedBytes exit.mapping (stackSlot stackFrame i) 8) := by
    rw [savedValue entry]
    symm
    congr 1
    apply mappedWord
    intro j bound
    apply Option.some.inj
    rw [← readback.mapping i j bound, patchWord_outside _ _ _ _
      (fun k hk => readback.separateOutput i j k bound hk)]
    have kept := scratch (ByteAddress (p.physical i) j) (entry.layout.separateScratch i j bound)
    rw [kept, enteredMem, patchWord_outside _ _ _ _
      (fun k hk => entry.layout.separateClock i j k bound hk)]
    exact spilledByte base stackFrame s p.values p.physical p.clockPhysical entry.layout i j bound 5 i.isLt (by decide)
  exact ⟨sameValue 0, sameValue 1, sameValue 2, sameValue 3, sameValue 4⟩

theorem timer_abi_equal : TimerABIExpected := by
  intro base stack conn clock r s pc sp con time entry
  let access : ExecutionAccess base stack conn clock r s :=
    ⟨entry.prologue, entry.body, by
      intro entered ready dispatch fetched body
      obtain ⟨exit, visible⟩ := entry.finish entered ready dispatch fetched body
      exact ⟨exit, restoreFromLayout entry pc sp con time fetched dispatch body exit visible⟩⟩
  obtain ⟨entered, ready, t, dispatch, exit, fetched, body, tail, finalPC, ra, finalSP, status,
      x18, x19, x20, x9, mem⟩ :=
    timer_execution_equal base stack conn clock r s pc sp con time access
  refine ⟨entered, ready, t, dispatch, exit, fetched, body, tail, finalPC, finalSP, status, ?_, mem⟩
  intro i
  rcases finFive i with rfl | rfl | rfl | rfl | rfl
  · exact ra
  · exact x18
  · exact x19
  · exact x20
  · exact x9

end Quic.SetLossTimer.RISCV64
