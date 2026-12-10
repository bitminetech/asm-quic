import Expected.QuicMaskHeaderX86_64
import Proofs.QuicMaskHeaderReference

namespace Quic.MaskHeader.X86_64
open X86

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

private def ops : List Instr :=
  [⟨.mov .q (.reg .r8) (.mem { base := some .rdi }), 3⟩,
   ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi }), 3⟩,
   ⟨.shift .shl .d (.reg .rcx) (.imm8 3), 3⟩,
   ⟨.mov .d (.reg .rax) (.imm 1), 5⟩,
   ⟨.shift .shl .q (.reg .rax) .cl, 3⟩,
   ⟨.bin .sub .q (.reg .rax) (.imm 1), 4⟩,
   ⟨.shift .shl .q (.reg .rax) (.imm8 8), 4⟩,
   ⟨.mov .d (.reg .r9) (.reg .r8), 3⟩,
   ⟨.shift .shr .d (.reg .r9) (.imm8 3), 4⟩,
   ⟨.bin .and .d (.reg .r9) (.imm 16), 4⟩,
   ⟨.bin .xor .d (.reg .r9) (.imm 31), 4⟩,
   ⟨.bin .or .q (.reg .rax) (.reg .r9), 3⟩,
   ⟨.bin .and .q (.reg .rax) (.mem { base := some .rdx }), 3⟩,
   ⟨.bin .xor .q (.reg .rax) (.reg .r8), 3⟩,
   ⟨.mov .q (.mem { base := some .rdi }) (.reg .rax), 3⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.ret, 1⟩]

private def pcAt (base : Val) (i : Nat) := base + BitVec.ofNat 64 (sites[i]!)

private theorem atInstruction (i : Fin 17) :
    (decodeInstruction (byteImage.drop (sites[i.val]!))) = some (ops[i.val]!) := by
  decide +revert +kernel

private theorem nextLocation (i : Fin 16) :
    sites[i.val + 1]! = sites[i.val]! + (ops[i.val]!).len := by
  decide +revert +kernel

private theorem offsetBound (i : Fin 17) : (sites[i.val]!) < 2^64 := by
  decide +revert +kernel

private theorem fetchedAt (base : Val) (s : Cpu) (i : Fin 17)
    (mem : memoryImage base s.mem = byteImage) (ip : s.rip = pcAt base i.val) :
    fetch base s = some (ops[i.val]!) := by
  have cancel : pcAt base i.val - base = BitVec.ofNat 64 (sites[i.val]!) := by
    unfold pcAt
    bv_omega
  unfold fetch
  rw [mem, ip, cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (offsetBound i)]
  exact atInstruction i

private theorem fetchedJoin {base : Val} {s t u : Cpu} {a b : List Event}
    (h : Fetched base s a t) (h' : Fetched base t b u) : Fetched base s (a ++ b) u := by
  induction h with
  | done => exact h'
  | next run fetch _ ih => exact .next run fetch (ih h')

private def loadAt (s : Cpu) (i : Nat) : Option (Val × Nat) :=
  match i with
  | 0 => some (s.regs.rdi, 8)
  | 1 => some (s.regs.rsi, 8)
  | 12 => some (s.regs.rdx, 8)
  | _ => none

private def RegisterFrame (s t : Cpu) (len : Nat) : Prop :=
  t.mem = s.mem ∧ t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 len ∧
  t.regs.rsp = s.regs.rsp ∧ t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧ t.regs.rdx = s.regs.rdx ∧
  nonvolatile t = nonvolatile s ∧ ambient t = ambient s

private theorem shiftDirection (k : ShiftKind) (sz : Size) (a result : Val) (n : Nat)
    (cf ofl af : Bool) (f : Flags) : (Flags.shiftFlags k sz a result n cf ofl af f).df = f.df := rfl

private theorem fullWord (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes

local macro "solve_frame" : tactic => `(tactic|
  (simp [RegisterFrame, observe, step, Cpu.stopped, *, Cpu.readOperand, Cpu.writeOperand,
    Cpu.readMem, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.get,
    Regs.set, Op.lockIllegal, wellFormed2, Operand.isMem, Flags.logic, shiftDirection,
    Flags.add, Flags.sub, Flags.fromResult, ambient, nonvolatile, loadAt, Ea.addr,
    Ea.offset, Size.bytes]
   <;> split <;> simp [Cpu.setFlags, Cpu.setRip, Cpu.setReg, Cpu.undefBit, Regs.set,
        ambient, nonvolatile, shiftDirection, Flags.fromResult, *]))

private theorem registerBody (s : Cpu) (live : s.ms = none) (i : Nat)
    (upper : i < 14) :
    let op := ops[i]!
    RegisterFrame s (step op s) op.len ∧ observe op s = (s.rip, loadAt s i, none) := by
  have sites : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases sites with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst i <;>
    simp only [ops, List.getElem!_cons_zero, List.getElem!_cons_succ] <;> solve_frame

private def coreTrace (base : Val) (s : Cpu) (i : Nat) : Nat → List Event
  | 0 => []
  | n + 1 => (pcAt base i, loadAt s i, none) :: coreTrace base s (i + 1) n

private def coreRun (s : Cpu) (i : Nat) : Nat → Cpu
  | 0 => s
  | n + 1 => coreRun (step (ops[i]!) s) (i + 1) n

private theorem fetchedCore (base : Val) (s : Cpu) (i n : Nat) (ub : i + n ≤ 14)
    (mem : memoryImage base s.mem = byteImage) (ip : s.rip = pcAt base i) (live : s.ms = none) :
    let t := coreRun s i n
    Fetched base s (coreTrace base s i n) t ∧ t.rip = pcAt base (i + n) ∧
    t.mem = s.mem ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧
    t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧ t.regs.rdx = s.regs.rdx ∧
    nonvolatile t = nonvolatile s ∧ ambient t = ambient s := by
  induction n generalizing s i with
  | zero => exact ⟨.done _, ip, rfl, live, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    let t := step (ops[i]!) s
    obtain ⟨⟨stable, running, pc, stack, h0, h1, h2, register, env⟩, event⟩ :=
      registerBody s live i (by omega)
    have nip : t.rip = pcAt base (i + 1) := by
      rw [pc, ip]
      dsimp [pcAt]
      rw [nextLocation ⟨i, by omega⟩, BitVec.ofNat_add, BitVec.add_assoc]
    obtain ⟨rest, finish, restMem, restLive, restStack, rest0, rest1, rest2, restRegs, restEnv⟩ :=
      ih t (i + 1) (by omega) (stable ▸ mem) nip running
    have scheduled (j : Nat) : loadAt t j = loadAt s j := by
      change t.regs.rdi = s.regs.rdi at h0
      change t.regs.rsi = s.regs.rsi at h1
      change t.regs.rdx = s.regs.rdx at h2
      simp [loadAt, h0, h1, h2]
    have trace (j k : Nat) : coreTrace base t j k = coreTrace base s j k := by
      induction k generalizing j with
      | zero => rfl
      | succ k ih => simp [coreTrace, scheduled, ih]
    rw [trace] at rest
    have exec := Fetched.next live (fetchedAt base s ⟨i, by omega⟩ mem ip) rest
    refine ⟨?_, ?_, restMem.trans stable, restLive, restStack.trans stack,
      rest0.trans h0, rest1.trans h1, rest2.trans h2, restRegs.trans register, restEnv.trans env⟩
    · simpa only [coreTrace, coreRun, event, ip] using exec
    · change (coreRun t (i + 1) n).rip = _
      rw [finish]
      congr 1 <;> omega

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
private theorem writeOutput_frame (m : Mem) (output address value : Val)
    (outside : ∀ i, i < 8 → address ≠ output + BitVec.ofNat 64 i) :
    (m.writeSize .q output value).read address = m.read address := by
  exact writeN_frame m output address value 8 outside

/-- A disjoint output cannot alter the return address on the stack. -/
private theorem output_preserves_return (m : Mem) (output stack value : Val)
    (disjoint : ∀ i j, i < 8 → j < 8 →
      stack + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) :
    (m.writeSize .q output value).readSize .q stack = m.readSize .q stack := by
  apply Mem.readN_congr
  intro i hi
  exact writeOutput_frame m output _ value (fun j hj => disjoint i j hi hj)

private theorem stableImage (base p value : Val) (m : Mem) (image : memoryImage base m = byteImage)
    (apart : separated base byteImage.length p 8) : memoryImage base (m.writeSize .q p value) = byteImage := by
  rw [← image]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  have bound := List.mem_range.mp hi
  exact congrArg UInt8.ofBitVec (writeOutput_frame m p _ value (fun j hj => apart i j bound hj))

private theorem fetchedSuffix (base : Val) (s : Cpu)
    (image : memoryImage base s.mem = byteImage) (ip : s.rip = pcAt base 14) (live : s.ms = none)
    (canonicalReturn : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (code : separated base byteImage.length s.regs.rdi 8)
    (stack : separated s.regs.rsp 8 s.regs.rdi 8) :
    ∃ t, Fetched base s [(pcAt base 14, none, some (s.regs.rdi, 8)),
      (pcAt base 15, none, none), (pcAt base 16, some (s.regs.rsp, 8), none)] t ∧
    t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.mem = s.mem.writeSize .q s.regs.rdi s.regs.rax ∧ t.regs.rax = 0 ∧
    t.ms = none ∧ nonvolatile t = nonvolatile s ∧ ambient t = ambient s := by
  let a := step (ops[14]!) s
  let b := step (ops[15]!) a
  let t := step (ops[16]!) b
  have allOnes (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  have effectsA : a = { s with
      mem := s.mem.writeSize .q s.regs.rdi s.regs.rax
      rip := pcAt base 15 } := by
    simp [a, ops, step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem,
      Cpu.writeMem, Cpu.getReg, Cpu.setRip, Regs.get, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Value.trunc, Size.mask, allOnes, ip, pcAt, sites, BitVec.add_assoc]
  have effectsB : b = { a with
      regs := { a.regs with rax := 0 }
      flags := Flags.logic .d 0 (a.undefBit.1) a.flags
      oracle := a.undefBit.2.oracle
      rip := pcAt base 16 } := by
    simp [b, ops, step, Cpu.stopped, effectsA, live, Cpu.readOperand, Cpu.writeOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.get, Regs.set, Op.lockIllegal,
      wellFormed2, Operand.isMem, Value.trunc, Value.zext, Value.writeView, Size.mask, pcAt,
      sites, BitVec.add_assoc, BitVec.and_assoc]
  have returnPreserved : b.mem.readSize .q b.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    rw [effectsB, effectsA]
    exact output_preserves_return _ _ _ _ stack
  have normal : b.ms = none := by simpa [effectsB, effectsA] using live
  have effectsT : t = { b with
      regs := { b.regs with rsp := b.regs.rsp + 8 }
      rip := b.mem.readSize .q b.regs.rsp } := by
    have allowed : canonical (b.mem.readSize .q b.regs.rsp) = true := returnPreserved ▸ canonicalReturn
    simp [t, ops, step, Cpu.stopped, normal, allowed, Cpu.readMem, Regs.get, Cpu.setReg,
      Regs.set, Value.writeView, Value.zext, Value.trunc, Size.mask, allOnes]
  have q0 := fetchedAt base s ⟨14, by decide⟩ image ip
  have q1 := fetchedAt base a ⟨15, by decide⟩
    (by rw [effectsA]; exact stableImage base _ _ _ image code) (by simp [effectsA])
  have q2 := fetchedAt base b ⟨16, by decide⟩
    (by rw [effectsB, effectsA]; exact stableImage base _ _ _ image code) (by simp [effectsB])
  have haltedA : a.ms = none := by simpa [effectsA] using live
  have fetched := Fetched.next live q0 (Fetched.next haltedA q1 (Fetched.next normal q2 (Fetched.done t)))
  have q0obs : observe (ops[14]!) s = (pcAt base 14, none, some (s.regs.rdi, 8)) := by
    simp [observe, ops, ip, Ea.addr, Ea.offset, Regs.get, Size.bytes]
  have q1obs : observe (ops[15]!) a = (pcAt base 15, none, none) := by simp [observe, ops, effectsA]
  have q2obs : observe (ops[16]!) b = (pcAt base 16, some (s.regs.rsp, 8), none) := by
    simp [observe, ops, effectsB, effectsA]
  refine ⟨t, ?_, ?_⟩
  · change Fetched base s [observe (ops[14]!) s, observe (ops[15]!) a, observe (ops[16]!) b] t at fetched
    rwa [q0obs, q1obs, q2obs] at fetched
  · rw [effectsT]
    change b.mem.readSize .q b.regs.rsp = _ ∧ _
    rw [returnPreserved]
    simp [effectsB, effectsA, live, nonvolatile, ambient, Flags.logic, Flags.fromResult]

private theorem lowFirstMask (word : BitVec 64) :
    (((word &&& (4294967295#64)) >>> (3 : Nat) &&& (4294967295#64 &&& (16#64 &&& 4294967295#64))) ^^^ 31) &&& 4294967295 =
      (((word >>> (3 : Nat)) &&& 16) ^^^ 31) := by
  apply BitVec.eq_of_getLsbD_eq
  repeat'
    rw [Nat.forall_lt_succ_right]
    constructor
  all_goals simp +decide [BitVec.getLsbD_ofNat, BitVec.getLsbD_ushiftRight]

private theorem coreResult (s : Cpu) (live : s.ms = none)
    (width : ValidWidth (readArgument s 1)) :
    (coreRun s 0 14).regs.rax =
      packedMask (readArgument s 0) (readArgument s 1) (readArgument s 2) := by
  change ValidWidth (s.mem.readSize .q s.regs.rsi) at width
  rcases width with h | h | h | h <;>
    simp [coreRun, ops, readArgument, argument, packedMask, step, Cpu.stopped, live,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg, Cpu.setReg, Cpu.setRip,
      Cpu.setFlags, Cpu.undefBit, Regs.get, Regs.set, Op.lockIllegal, wellFormed2,
      Operand.isMem, Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView,
      Size.mask, fullWord, Flags.shiftCount, Flags.subResult, h] <;>
    generalize s.mem.readSize .q s.regs.rdi = word at * <;>
    generalize s.mem.readSize .q s.regs.rdx = mask at * <;>
    simp only [BitVec.and_assoc, BitVec.and_self, lowFirstMask] <;>
    rw [BitVec.xor_comm _ word, BitVec.and_comm _ mask] <;>
    first
    | rw [lowFirstMask word]
    | exact congrArg (fun middle => word ^^^ (mask &&& (_ ||| middle))) (lowFirstMask word)
    | (congr 3 <;> exact lowFirstMask word)

private theorem executeFixed : Contract := by
  intro base s r w x e
  have ip : s.rip = pcAt base 0 := by simpa [pcAt, sites] using e.ip
  obtain ⟨front, pc, mem, live, stack, ptr, _, _, regs, env⟩ :=
    fetchedCore base s 0 14 (by decide) e.image ip e.running
  let middle := coreRun s 0 14
  have result := coreResult s e.running e.widthValid
  rw [← reference_eq_packedMask _ _ _ e.widthValid] at result
  obtain ⟨t, suffix, rip, sp, written, status, running, saved, ambientState⟩ :=
    fetchedSuffix base middle (mem ▸ e.image) pc live
      (by rw [mem, stack]; exact e.canonicalReturn)
      (by rw [ptr]; exact e.outputCode)
      (by rw [ptr, stack]; exact e.outputStack)
  rw [ptr, stack] at suffix
  have traced : coreTrace base s 0 14 ++
      [(pcAt base 14, none, some (s.regs.rdi, 8)), (pcAt base 15, none, none),
        (pcAt base 16, some (s.regs.rsp, 8), none)] = fixedTrace base s := by rfl
  exact ⟨t, traced ▸ fetchedJoin front suffix, by rw [written, mem, ptr, result]; rfl,
    status, by rwa [stack] at sp, by rwa [mem, stack] at rip, running,
    saved.trans regs, ambientState.trans env⟩

private theorem executePublicTrace : PublicTrace := by
  intro base s t r w x es et h
  obtain ⟨s', sr, _, sn⟩ := executeFixed base s r w x es
  obtain ⟨t', tr, _, tn⟩ := executeFixed base t r w x et
  have traceEq : fixedTrace base s = fixedTrace base t := by
    unfold fixedTrace
    apply List.map_congr_left
    intro i _
    simp [h.1 0, h.1 1, h.1 2, h.2.1]
  exact ⟨s', t', fixedTrace base s, sr, traceEq.symm ▸ tr, sn, tn⟩

theorem equal : Expected := ⟨executeFixed, executePublicTrace⟩

end Quic.MaskHeader.X86_64
