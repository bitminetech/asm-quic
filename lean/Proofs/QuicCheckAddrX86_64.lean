import Requirements.QuicCheckAddrX86_64Equal
import Proofs.QuicCheckAddrReference
import Proofs.QuicCheckAddrContract

namespace Quic.CheckAddr.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered

set_option maxHeartbeats 250000
set_option maxRecDepth 3500
set_option linter.unusedSimpArgs false

theorem decoded_image : offsets.map (fun offset => decode (byteImage.drop offset)) =
    instructions.map some := by decide +kernel

private theorem masked (x : Val) : x.toNat &&& 18446744073709551615 = x.toNat := by
  change x.toNat &&& (2 ^ 64 - 1) = x.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]

private theorem full (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes

private theorem prefix_result (s : Cpu) (live : s.ms = none) :
    (executePrefix s 8).regs.rax = word (family s) (port s) := by
  simp [executePrefix, instructions, familyInput, familyMask, familyCheck, portInput,
    portCheck, zero, combine, selectValid, family, port, step, Cpu.stopped, live,
    Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Ea.addr, Ea.offset, Regs.get, Regs.set, Flags.logic, Flags.fromResult, Value.uval,
    Value.trunc, Value.writeView, Value.zext, Size.mask, Cc.eval, masked, full,
    Flags.shiftCount, Value.isZero]
  change _ = word (family s) (port s)
  rw [← value_of_mask (family s) (port s)]
  simp [family, port]
  split <;> decide

private theorem offsets_valid :
    (instructions.map Instr.len).scanl Nat.add 0 = offsets ++ [byteImage.length] :=
  by decide +kernel

private theorem prefix_next (s : Cpu) (n : Nat) (hn : n < 11) :
    executePrefix s (n + 1) = step instructions[n]! (executePrefix s n) := by
  have hn₀ : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases hn₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem one_frame (s : Cpu) (live : s.ms = none) (n : Nat) (hn : n < 10) :
    let t := step instructions[n]! s
    t.ms = none ∧ t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧
    t.regs.rsi = s.regs.rsi ∧ t.regs.rsp = s.regs.rsp ∧
    t.rip = s.rip + BitVec.ofNat 64 (instructions[n]!).len ∧
    nonvolatile t = nonvolatile s ∧ ambient t = ambient s := by
  have cases₀ : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases cases₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [instructions, familyInput, familyMask, familyCheck, portInput, portCheck, zero, combine, selectValid, store, status, step, Cpu.stopped, live, Op.lockIllegal,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand,
    Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Ea.addr, Ea.offset, Regs.get, Regs.set, Flags.sub, Flags.logic,
    Flags.fromResult, Value.uval, Value.trunc, Value.writeView, Value.zext, Size.mask,
    Cc.eval, Flags.shiftCount, nonvolatile, ambient]
  all_goals try split <;> simp
  all_goals rfl

private theorem offset_next (n : Nat) (hn : n < 10) :
    BitVec.ofNat 64 offsets[n]! + BitVec.ofNat 64 instructions[n]!.len =
      BitVec.ofNat 64 offsets[n + 1]! := by
  have cases₀ : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases cases₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem prefix_frame (s : Cpu) (live : s.ms = none) (n : Nat) (hn : n < 11) :
    let t := executePrefix s n
    t.ms = none ∧ t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧
    t.regs.rsi = s.regs.rsi ∧ t.regs.rsp = s.regs.rsp ∧
    t.rip = s.rip + BitVec.ofNat 64 offsets[n]! ∧
    nonvolatile t = nonvolatile s ∧ ambient t = ambient s := by
  induction n with
  | zero => exact ⟨live, rfl, rfl, rfl, rfl, (BitVec.add_zero _).symm, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨live', a, r, o, sp, ip, nv, env⟩ := ih (by omega)
    have next := one_frame (executePrefix s n) live' n (by omega)
    dsimp only at next ⊢
    rw [prefix_next s n (by omega)]
    obtain ⟨live'', a', r', o', sp', ip', nv', env'⟩ := next
    refine ⟨live'', a'.trans a, r'.trans r, o'.trans o, sp'.trans sp, ?_, nv'.trans nv, env'.trans env⟩
    rw [ip', ip, BitVec.add_assoc, offset_next n (by omega)]

private theorem one_memory (s : Cpu) (live : s.ms = none) (n : Nat) (hn : n < 8) :
    (step instructions[n]! s).mem = s.mem := by
  have cases₀ : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases cases₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [instructions, familyInput, familyMask, familyCheck, portInput, portCheck, zero, combine, selectValid, step, Cpu.stopped, live, Op.lockIllegal,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Ea.addr, Ea.offset, Regs.get, Regs.set, Flags.sub, Flags.logic,
    Flags.fromResult, Value.uval, Value.trunc, Value.writeView, Value.zext, Size.mask, Flags.shiftCount,
    Cc.eval]
  all_goals try split <;> simp

private theorem before_store (s : Cpu) (live : s.ms = none) (n : Nat) (hn : n ≤ 8) :
    (executePrefix s n).mem = s.mem := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefix_next s n (by omega), one_memory _ (prefix_frame s live n (by omega)).1 n
      (by omega), ih (by omega)]

private theorem stored_memory (os : OS) (load : Load os.profile) (s : Cpu)
    (h : Entry os load s) (n : Nat) (hn : n = 9 ∨ n = 10) :
    (executePrefix s n).mem = s.mem.writeSize .q s.regs.rsi (word (family s) (port s)) := by
  let t := executePrefix s 8
  have frame := prefix_frame s h.running 8 (by decide)
  have value := prefix_result s h.running
  change t.regs.rax = _ at value
  have mem := before_store s h.running 8 (by decide)
  have storeEffect : (executePrefix s 9).mem =
      s.mem.writeSize .q s.regs.rsi (word (family s) (port s)) := by
    change (step store t).mem = _
    simp [store, step, Cpu.stopped, frame.1, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get,
      Ea.addr, Ea.offset, Value.trunc, Size.mask, frame.2.2.2.1, full, value, mem, t]
  rcases hn with rfl | rfl
  · exact storeEffect
  · change (step status (executePrefix s 9)).mem = _
    have live := (prefix_frame s h.running 9 (by decide)).1
    simp [status, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags,
      Cpu.setRip, Cpu.undefBit, Regs.get, Regs.set, storeEffect]

private theorem writeN_frame (m : Mem) (base address value : Val) (n : Nat)
    (outside : ∀ i, i < n → address ≠ base + BitVec.ofNat 64 i) :
    (m.writeN base value n).read address = m.read address := by
  induction n generalizing m base value with
  | zero => rfl
  | succ n ih =>
    have h0 : address ≠ base := by simpa using outside 0 (by omega)
    have hs : ∀ i, i < n → address ≠ (base + 1) + BitVec.ofNat 64 i := by
      intro i hi
      have h := outside (i + 1) (by omega)
      have he : BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 i + 1 := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, Nat.add_mod]
      rw [he] at h
      have hc : base + (BitVec.ofNat 64 i + 1) = (base + 1) + BitVec.ofNat 64 i := by
        ac_rfl
      rwa [hc] at h
    simp only [Mem.writeN]
    rw [ih _ _ _ hs, Mem.read_write_ne _ _ _ _ h0]

/-- The output store leaves every byte outside its eight-byte region unchanged. -/
theorem writeOutput_frame (m : Mem) (output address value : Val)
    (outside : ∀ i, i < 8 → address ≠ output + BitVec.ofNat 64 i) :
    (m.writeSize .q output value).read address = m.read address := by
  exact writeN_frame m output address value 8 outside

/-- A disjoint output cannot alter the return address on the stack. -/
theorem output_preserves_return (m : Mem) (output stack value : Val)
    (disjoint : ∀ i j, i < 8 → j < 8 →
      stack + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) :
    (m.writeSize .q output value).readSize .q stack = m.readSize .q stack := by
  apply Mem.readN_congr
  intro i hi
  exact writeOutput_frame m output _ value (fun j hj => disjoint i j hi hj)

private theorem roundtrip_writeN_in (m : Mem) : ∀ (n : Nat) (a v : BitVec 64) (k : Nat), k < n → n ≤ 8 →
    (m.writeN a v n).read (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8
  | 0, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, a, v, k, hk, hn => by
    show ((m.write a (v.setWidth 8)).writeN (a + 1) (v >>> 8) n).read (a + BitVec.ofNat 64 k) = _
    cases k with
    | zero =>
      rw [writeN_frame _ (a + 1) _ (v >>> 8) n (fun j hj e => by bv_omega),
        show a + BitVec.ofNat 64 0 = a by simp, Mem.read_write_same]
      simp
    | succ k =>
      rw [show a + BitVec.ofNat 64 (k + 1) = a + 1 + BitVec.ofNat 64 k by bv_omega,
        roundtrip_writeN_in _ n (a + 1) (v >>> 8) k (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2; omega


private theorem ready (os : OS) (load : Load os.profile) (s : Cpu) (h : Entry os load s)
    (n : Nat) (hn : n < 11) :
    fetch load.actualEntry (executePrefix s n) = some instructions[n]! := by
  have frame := prefix_frame s h.running n hn
  have image : memoryImage load.actualEntry (executePrefix s n).mem = byteImage := by
    by_cases early : n ≤ 8
    · rw [before_store s h.running n early, h.code]
    · rw [stored_memory os load s h n (by omega), ← h.code]
      apply List.map_congr_left
      intro i hi
      exact congrArg UInt8.ofBitVec (writeOutput_frame _ _ _ _ (fun j hj =>
        h.outputCode i j (List.mem_range.mp hi) hj))
  rw [fetch, image, frame.2.2.2.2.2.1, h.ip]
  rw [show load.actualEntry + BitVec.ofNat 64 offsets[n]! - load.actualEntry =
    BitVec.ofNat 64 offsets[n]! by bv_omega]
  have cases₀ : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases cases₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem replay (os : OS) (load : Load os.profile) (s : Cpu) (h : Entry os load s)
    (n : Nat) (hn : n ≤ 11) :
    runFetched load.actualEntry s n = some (executePrefix s n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have fetchOne := ready os load s h n (by omega)
    rw [runFetched, ih (by omega)]
    simp [Bind.bind, Option.bind, fetchOne, prefix_next s n (by omega)]

private theorem finish (os : OS) (load : Load os.profile) (s : Cpu) (h : Entry os load s) :
    ((registered os).Output s (executePrefix s 11)) ∧
      ((registered os).returned load s (executePrefix s 11)) ∧
      ((registered os).status (executePrefix s 11) = some 0) := by
  let t := executePrefix s 10
  have frame := prefix_frame s h.running 10 (by decide)
  have ran := stored_memory os load s h 10 (Or.inr rfl)
  have returnRead : t.mem.readSize .q t.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    change (executePrefix s 10).mem.readSize .q (executePrefix s 10).regs.rsp = _
    rw [ran, frame.2.2.2.2.1]
    exact output_preserves_return _ _ _ _ h.outputStack
  have live : t.ms = none := frame.1
  have canonicalRet : canonical (t.mem.readSize .q t.regs.rsp) = true := by
    rw [returnRead]
    exact h.canonicalReturn
  have ret :
      executePrefix s 11 = { t with
        rip := s.mem.readSize .q s.regs.rsp
        regs := {t.regs with rsp := t.regs.rsp + 8} } := by
    change step returnInst t = _
    simp [returnInst, step, Cpu.stopped, Op.lockIllegal, live, Cpu.setReg, Cpu.setRip,
      Cpu.readMem, Regs.get, Regs.set, canonicalRet, returnRead, h.canonicalReturn, Value.writeView]
  have cleared : t.regs.rax = 0 := by
    change (step status (executePrefix s 9)).regs.rax = _
    have live7 := (prefix_frame s h.running 9 (by decide)).1
    simp [status, step, Cpu.stopped, live7, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags,
      Cpu.setRip, Cpu.undefBit, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask]
  rw [ret]
  refine ⟨⟨ran, ?_⟩, ⟨h.link, ?_, live, ?_, ?_⟩, congrArg some cleared⟩
  · intro i hi
    change some (t.mem.read (s.regs.rsi + BitVec.ofNat 64 i)) = _
    have memory : t.mem = _ := ran
    rw [memory]
    exact congrArg some (roundtrip_writeN_in _ 8 _ _ i hi (by decide))
  · exact congrArg (· + 8) frame.2.2.2.2.1
  · exact frame.2.2.2.2.2.2.1
  · exact frame.2.2.2.2.2.2.2

def fixedTrace (k : Key) : List TraceEvent :=
  [(k.entry, some (k.input, 8), none),
   (k.entry + 3, none, none),
   (k.entry + 7, none, none),
   (k.entry + 11, some (k.input + 8, 8), none),
   (k.entry + 15, none, none),
   (k.entry + 19, none, none),
   (k.entry + 21, none, none),
   (k.entry + 24, none, none),
   (k.entry + 27, none, some (k.output, 8)),
   (k.entry + 30, none, none),
   (k.entry + 32, some (k.stack, 8), none)]

private theorem trace_fixed (os : OS) (load : Load os.profile) (s : Cpu) (h : Entry os load s) :
    trace s = fixedTrace ((registered os).publicKey load s) := by
  have ip (n : Nat) (hn : n < 11) := (prefix_frame s h.running n hn).2.2.2.2.2.1
  have addr (n : Nat) (hn : n < 11) := (prefix_frame s h.running n hn).2.1
  have out (n : Nat) (hn : n < 11) := (prefix_frame s h.running n hn).2.2.1
  have stack (n : Nat) (hn : n < 11) := (prefix_frame s h.running n hn).2.2.2.2.1
  simp [trace, instructions, observe, List.range_succ, familyInput, familyMask, familyCheck, portInput, portCheck, zero, combine, selectValid,
    store, status, returnInst, offsets, fixedTrace, registered,
    Ea.addr, Ea.offset, Regs.get, Size.bytes,
    ip 0 (by decide), ip 1 (by decide), ip 2 (by decide), ip 3 (by decide), ip 4 (by decide), ip 5 (by decide), ip 6 (by decide), ip 7 (by decide), ip 8 (by decide), ip 9 (by decide), ip 10 (by decide),
    addr 0 (by decide), addr 3 (by decide), out 8 (by decide), stack 10 (by decide), h.ip]

private theorem access (os : OS) (load : Load os.profile) (s : Cpu) (h : Entry os load s) :
    (registered os).Access load s (trace s) := by
  rw [trace_fixed os load s h]
  change _ ∧ _ ∧ _
  constructor
  · cases os <;> rfl
  constructor
  · rfl
  · have bound : load.actualEntry.toNat + 33 ≤ 2 ^ 64 := h.codeExtent
    have address (n : Nat) (hn : n < 33) :
        (load.actualEntry + BitVec.ofNat 64 n).toNat = load.actualEntry.toNat + n := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
      exact Nat.mod_eq_of_lt (by omega)
    have fits (n width : Nat) (hn : n < 33) (limit : n + width ≤ 33) :
        Fits ⟨load.actualEntry, 33⟩ ⟨.fetch, load.actualEntry + BitVec.ofNat 64 n, width⟩ := by
      simp only [Fits, address n hn]
      omega
    intro event member
    simp only [registered, fixedTrace, instructions, familyInput, familyMask, familyCheck, portInput, portCheck, zero, combine, selectValid,
      store, status, returnInst, List.zip_cons_cons, List.zip_nil_left,
      List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using fits 0 3 (by decide) (by decide)
    · exact fits 3 4 (by decide) (by decide)
    · exact fits 7 4 (by decide) (by decide)
    · exact fits 11 4 (by decide) (by decide)
    · exact fits 15 4 (by decide) (by decide)
    · exact fits 19 2 (by decide) (by decide)
    · exact fits 21 3 (by decide) (by decide)
    · exact fits 24 3 (by decide) (by decide)
    · exact fits 27 3 (by decide) (by decide)
    · exact fits 30 2 (by decide) (by decide)
    · exact fits 32 1 (by decide) (by decide)

private theorem target (os : OS) : Equal (registered os).Requirements := by
  apply equal_of_execution
  · constructor
    · intro load s e
      obtain ⟨h⟩ := e
      exact ⟨trace s, executePrefix s 11, replay os load s h 11 (by decide), rfl⟩
    · intro load s events t e fetched
      obtain ⟨h⟩ := e
      rw [fetched.2, trace_fixed os load s h]
      change 11 ≤ 12
      decide
  · intro load s events t e fetched
    obtain ⟨h⟩ := e
    obtain rfl : executePrefix s 11 = t := Option.some.inj
      ((replay os load s h 11 (by decide)).symm.trans fetched.1)
    exact (finish os load s h).2.2
  · intro load s events t e fetched
    obtain ⟨h⟩ := e
    obtain rfl : executePrefix s 11 = t := Option.some.inj
      ((replay os load s h 11 (by decide)).symm.trans fetched.1)
    exact (finish os load s h).1
  · intro load s events t e fetched
    obtain ⟨h⟩ := e
    rw [fetched.2]
    exact access os load s h
  · intro load s events t e fetched
    obtain ⟨h⟩ := e
    obtain rfl : executePrefix s 11 = t := Option.some.inj
      ((replay os load s h 11 (by decide)).symm.trans fetched.1)
    exact (finish os load s h).2.1
  · intro load s alt es alternate t u e alternateEntry run alternateRun key
    obtain ⟨h⟩ := e
    obtain ⟨ha⟩ := alternateEntry
    have same : es = alternate := by
      rw [run.2, alternateRun.2, trace_fixed os load s h, trace_fixed os load alt ha, key]
    exact ⟨same, congrArg ((registered os).fetches load) same⟩

/-- The fetched trace and the postcondition refer to the same final state. -/
theorem fixedRun {os : OS} {load : Load os.profile} {s : Cpu}
    (h : Entry os load s) :
    ∃ t, (registered os).fetched load s (fixedTrace ((registered os).publicKey load s)) t ∧
      (registered os).Output s t ∧ (registered os).returned load s t ∧
      (registered os).status t = some 0 := by
  exact ⟨_,⟨replay os load s h 11 (by decide),(trace_fixed os load s h).symm⟩,finish os load s h⟩

theorem linux_equal : LinuxExpected := target .linux
theorem windows_equal : WindowsExpected := target .windows
theorem macos_equal : MacosExpected := target .macos

end Quic.CheckAddr.X86_64
