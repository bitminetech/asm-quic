import Expected.QuicWakeAtX86
import Proofs.QuicWakeAtContract
import Proofs.QuicRd8X86_64
import Std.Tactic.BVDecide

namespace Quic.WakeAt.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered
open Quic.Rd8.X86_64 (cleared clearRax ret writeN_frame writeOutput_frame output_preserves_return allOnes)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 7000000

private def loadInput : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩
private def compareWake : Instr := ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .rsi}), 3⟩
private def skipWrite : Instr := ⟨.jcc .ae 3, 2⟩
private def storeOutput : Instr := ⟨.mov .q (.mem {base := some .rsi}) (.reg .rdx), 3⟩

private theorem fetchedAt {base : Val} {s t u : Cpu} {events : List TraceEvent} {i : Instr}
    {event : TraceEvent} (n : Nat) (bounded : n < 14) (loaded : memoryImage base s.mem = image .linuxX86)
    (running : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 n)
    (decoded : decode ((image .linuxX86).drop n) = some i) (seen : observe s i = event)
    (next : step i s = t) (tail : Fetched base t events u) : Fetched base s (event :: events) u := by
  rw [← seen]
  apply Fetched.next running
  · unfold fetch
    rw [loaded, pc, BitVec.add_comm base, BitVec.add_sub_cancel]
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2^64 by omega)] using decoded
  · rw [next]
    exact tail

private theorem stableImage {base output value : Val} {m : Mem}
    (loaded : memoryImage base m = image .linuxX86)
    (apart : ∀ i j, i < 14 → j < 8 → base + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) :
    memoryImage base (m.writeSize .q output value) = image .linuxX86 := by
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  exact congrArg UInt8.ofBitVec (writeOutput_frame m output _ value (fun j hj => apart i j (List.mem_range.mp hi) hj))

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

/-- A read of `n` bytes from a memory whose byte at `a + k` is `v`'s byte `k`: `v`'s low `8n` bits. -/
private theorem roundtrip_readN_bytes (m : Mem) : ∀ (n : Nat) (a v : BitVec 64),
    (∀ k : Nat, k < n → m.read (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8) →
    ∀ i : Nat, (m.readN a n).getLsbD i = (decide (i < 8 * n) && v.getLsbD i)
  | 0, _, _, _, i => by simp [Mem.readN]
  | n + 1, a, v, h, i => by
    have h0 := h 0 (by omega)
    simp only [Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.add_zero] at h0
    have ih := roundtrip_readN_bytes m n (a + 1) (v >>> 8) (fun k hk => by
      rw [show a + 1 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) by bv_omega, h (k + 1) (by omega),
        ← BitVec.shiftRight_add]
      congr 2; omega)
    show (((m.readN (a + 1) n) <<< 8) ||| (m.read a).setWidth 64).getLsbD i = _
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, h0, BitVec.getLsbD_setWidth]
    by_cases hi : i < 8
    · simp [hi, show i < 64 by omega, show i < 8 * (n + 1) by omega]
    · rw [ih (i - 8), BitVec.getLsbD_ushiftRight, show 8 + (i - 8) = i by omega]
      by_cases h64 : i < 64
      · simp [hi, h64, show (i - 8 < 8 * n) ↔ (i < 8 * (n + 1)) by omega]
      · simp [hi, h64, BitVec.getLsbD_of_ge v i (by omega)]

private theorem roundtrip_readSize_writeSize_q (m : Mem) (a v : BitVec 64) : (m.writeSize .q a v).readSize .q a = v := by
  show (m.writeN a v 8).readN a 8 = v
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [roundtrip_readN_bytes _ 8 a v (fun k hk => roundtrip_writeN_in m 8 a v k hk (Nat.le_refl _)) i]
  simp [show i < 8 * 8 by omega]

private theorem unique {base : Val} {s a b : Cpu} {left right : List TraceEvent}
    (ha : Fetched base s left a) (hb : Fetched base s right b)
    (len : left.length = right.length) : a = b ∧ left = right := by
  induction ha generalizing right b with
  | done => cases hb <;> simp_all
  | next _ instruction _ ih =>
    cases hb with
    | done => simp at len
    | next _ other remaining =>
      cases Option.some.inj (instruction.symm.trans other)
      obtain ⟨rfl, rfl⟩ := ih remaining (Nat.succ.inj len)
      exact ⟨rfl, rfl⟩

private theorem load_effect (s : Cpu) (live : s.ms = none) :
    step loadInput s = {s with regs := {s.regs with rdx := input s}, rip := s.rip + 3} := by
  simp [loadInput, input, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes]

private theorem compare_effect (s : Cpu) (live : s.ms = none) :
    step compareWake s = {s with flags := Flags.sub .q s.regs.rdx (current s) s.flags, rip := s.rip + 3} := by
  simp [compareWake, current, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset,
    Regs.get, Value.trunc, Size.mask, allOnes]

private theorem carry (a b : Val) (f : Flags) :
    (Flags.sub .q a b f).cf = decide (a < b) := by
  have masked (x : Val) : x.toNat &&& 18446744073709551615 = x.toNat := by
    change x.toNat &&& (2 ^ 64 - 1) = x.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]
  simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval, Size.mask, masked, BitVec.lt_def]

private theorem branch_effect (s : Cpu) (a b : Val) (f : Flags) (live : s.ms = none)
    (flags : s.flags = Flags.sub .q a b f) (target : canonical (s.rip + 2 + 3) = true) :
    step skipWrite s = {s with rip := if a < b then s.rip + 2 else s.rip + 2 + 3} := by
  change canonical (s.rip + 2#64 + 3#64) = true at target
  unfold skipWrite
  simp only [step, Cpu.stopped, live, Op.lockIllegal]
  simp only [Cc.eval, flags, carry]
  by_cases h : a < b <;> simp [h, Cpu.setRip, Cpu.setRipChecked, flags, live, target]

private theorem store_effect (s : Cpu) (live : s.ms = none) :
    step storeOutput s = {s with mem := s.mem.writeSize .q s.regs.rsi s.regs.rdx, rip := s.rip + 3} := by
  simp [storeOutput, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, allOnes]

private theorem replay (os : OS) (load : Load os.profile) (s : Cpu) (e : Entry os load s) :
    ∃ t, (registered os).fetched load s (trace os.profile ((registered os).publicKey load s)) t ∧
      (registered os).Output s t ∧ (registered os).returned load s t ∧ (registered os).status t = some 0 := by
  let base := load.actualEntry
  let s1 := {s with regs := {s.regs with rdx := input s}, rip := base + 3}
  let s2 := {s1 with flags := Flags.sub .q (input s) (current s) s.flags, rip := base + 6}
  let writePC := {s2 with rip := base + 8}
  let mem := if input s < current s then s.mem.writeSize .q s.regs.rsi (input s) else s.mem
  let s4 := {s2 with mem := mem, rip := base + 11}
  let s5 := cleared s4
  let t := {s5 with regs := {s5.regs with rsp := s.regs.rsp + 8}, rip := load.actualCall + 5}
  have h0 : step loadInput s = s1 := by rw [load_effect s e.running]; simp [s1, base, e.pc]
  have h1 : step compareWake s1 = s2 := by
    rw [compare_effect s1 e.running]
    simp [s2, s1, current, BitVec.add_assoc]
  have h2 : step skipWrite s2 =
      if input s < current s then writePC else s4 := by
    rw [branch_effect s2 (input s) (current s) s.flags e.running rfl (by
      change canonical (base + 6#64 + 2#64 + 3#64) = true
      simpa [BitVec.add_assoc, base] using e.canonicalBranch)]
    by_cases early : input s < current s <;> simp [early, writePC, s4, s2, s1, mem, BitVec.add_assoc]
  have h3 (h : input s < current s) : step storeOutput writePC = s4 := by
    rw [store_effect writePC e.running]
    simp [writePC, s4, s2, s1, mem, h, BitVec.add_assoc]
  have h4 : step Quic.Rd8.X86_64.clearStatus s4 = s5 := clearRax s4 e.running
  have stack : mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    unfold mem
    split
    · exact output_preserves_return s.mem s.regs.rsi s.regs.rsp _ e.outputStack
    · rfl
  have canon : canonical (s5.mem.readSize .q s5.regs.rsp) = true := by
    change canonical (mem.readSize .q s.regs.rsp) = true
    rw [stack]
    exact e.canonicalReturn
  have h5 : step Quic.Rd8.X86_64.returnInstruction s5 = t := by
    rw [ret s5 e.running canon]
    change ({s5 with regs := {s5.regs with rsp := s.regs.rsp + 8}, rip := mem.readSize .q s.regs.rsp} : Cpu) = t
    rw [stack, e.link]
  have loaded : memoryImage base s.mem = image .linuxX86 := by cases os <;> exact e.code
  have imageOut : memoryImage base mem = image .linuxX86 := by
    unfold mem
    split
    · exact stableImage loaded e.outputCode
    · exact loaded
  have suffix : Fetched base s4
      [(base + 11, none, none), (base + 13, some (s.regs.rsp,8), none)] t := by
    refine fetchedAt 11 (by decide) imageOut e.running rfl (by decide +kernel) rfl h4 ?_
    refine fetchedAt 13 (by decide) imageOut e.running ?_ (by decide +kernel) ?_ h5 (.done _)
    · simp [s5, s4, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [s5, s4, s2, s1, cleared, Cpu.undefBit, BitVec.add_assoc, observe, Quic.Rd8.X86_64.returnInstruction]
  have traceEq : trace os.profile ((registered os).publicKey load s) =
      [(base, some (s.regs.rdi,8), none), (base + 3, some (s.regs.rsi,8), none), (base + 6, none, none)] ++
      (if input s < current s then [(base + 8, none, some (s.regs.rsi,8))] else []) ++
      [(base + 11, none, none), (base + 13, some (s.regs.rsp,8), none)] := by
    cases os <;> by_cases h : input s < current s <;> simp [trace, registered, OS.profile, base, h]
  refine ⟨t, ⟨?_, ?_⟩, ?_, ?_, rfl⟩
  · rw [traceEq]
    split <;> rfl
  · rw [traceEq]
    refine fetchedAt 0 (by decide) loaded e.running (by simpa using e.pc)
      (by decide +kernel) ?_ h0 ?_
    · simp [base, e.pc, loadInput, observe, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 3 (by decide) loaded e.running rfl (by decide +kernel) ?_ h1 ?_
    · simp [s1, compareWake, observe, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 6 (by decide) loaded e.running rfl (by decide +kernel) rfl h2 ?_
    by_cases early : input s < current s
    · simp only [if_pos early, List.singleton_append]
      refine fetchedAt 8 (by decide) loaded e.running rfl (by decide +kernel) ?_ (h3 early) suffix
      simp [writePC, s2, s1, storeOutput, observe, Ea.addr, Ea.offset, Regs.get]
    · simpa only [if_neg early, List.nil_append] using suffix
  · change mem = (if input s < current s then s.mem.writeSize .q s.regs.rsi (deadline (input s) (current s)) else s.mem) ∧
      (∀ a, (∀ i, i < 8 → a ≠ s.regs.rsi + BitVec.ofNat 64 i) → mem.read a = s.mem.read a) ∧
      mem.readSize .q s.regs.rsi = deadline (input s) (current s)
    rw [deadline_cases]
    by_cases early : input s < current s
    · simp only [early, if_true, mem]
      exact ⟨True.intro, fun a apart => writeOutput_frame s.mem s.regs.rsi a _ apart, roundtrip_readSize_writeSize_q _ _ _⟩
    · simp only [early, if_false, mem]
      exact ⟨True.intro, fun _ _ => True.intro, rfl⟩
  · simp [registered, t, s5, s4, s2, s1, cleared, Cpu.undefBit, e.running,
      nonvolatile, ambient, Flags.logic, Flags.sub, Flags.fromResult]

private theorem baseline (os : OS) : Equal (registered os).Requirements := by
  apply equal_from_fetched
  · intro load s ⟨entry⟩
    exact replay os load s entry
  · intro load s left right a b h₁ h₂
    exact (unique h₁.2 h₂.2 (h₁.1.trans h₂.1.symm)).1
  · intro load s events t ⟨entry⟩ actual
    obtain ⟨u, expected, _⟩ := replay os load s entry
    exact (unique actual.2 expected.2 (actual.1.trans expected.1.symm)).2
  · intro load s ⟨entry⟩
    apply Registered.footprint_from_extents
    cases os <;> exact entry.codeExtent

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.WakeAt.X86_64
