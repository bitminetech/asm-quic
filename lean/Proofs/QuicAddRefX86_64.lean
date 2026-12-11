import Models.QuicAddRefX86_64

namespace Quic.AddRef.X86_64
open X86

theorem decode_linked : offsets.map (fun offset => decode (byteImage.drop offset)) =
    instructions.map some := by decide +kernel


private theorem full (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes

private theorem shiftFrame (x y : Val) (c o a : Bool) (f : Flags) :
    (Flags.shiftFlags .shl .q x y 4 c o a f).df = f.df := by rfl

def advance (s : Cpu) (n : Nat) : Cpu := {s with rip := s.rip + BitVec.ofNat 64 n}

def put (s : Cpu) (r : GPR) (v : Val) : Cpu := {s with regs := s.regs.set r v}

def scaled (s : Cpu) : Cpu :=
  let old := s.regs.rdx
  let v := old <<< (4 : Nat)
  let (cf, t) := s.undefBit
  let (ofl, t) := t.undefBit
  let (af, t) := t.undefBit
  advance (put {t with flags := Flags.shiftFlags .shl .q old v 4 cf ofl af s.flags} .rdx v) 4

def cleared (s : Cpu) : Cpu :=
  let (af, t) := s.undefBit
  advance (put {t with flags := Flags.logic .d 0 af s.flags} .rax 0) 2

def normalStep (s : Cpu) : Nat → Cpu
  | 0 => advance (put s .rcx (used s)) 4
  | 1 => advance (put s .rdx s.regs.rcx) 3
  | 2 => scaled s
  | 3 => advance (put s .rdx (s.regs.rdi + s.regs.rdx + 64)) 5
  | 4 => advance (put s .r8 (lo s)) 3
  | 5 => advance (put s .r9 (hi s)) 4
  | 6 => advance {s with mem := s.mem.writeSize .q s.regs.rdx s.regs.r8} 3
  | 7 => advance {s with mem := s.mem.writeSize .q (s.regs.rdx + 8) s.regs.r9} 4
  | 8 => advance (put {s with flags := Flags.add .q s.regs.rcx 1 s.flags} .rcx (s.regs.rcx + 1)) 4
  | 9 => advance {s with mem := s.mem.writeSize .q (s.regs.rdi + 48) s.regs.rcx} 4
  | 10 => cleared s
  | _ => s

private theorem normal_live (s : Cpu) (n : Nat) (hn : n < 11) :
    (normalStep s n).ms = s.ms := by
  have cases₀ : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases cases₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

set_option linter.unusedSimpArgs false in
private theorem oneStep (s : Cpu) (live : s.ms = none) (n : Nat) (hn : n < 11) :
    step instructions[n]! s = normalStep s n := by
  have cases₀ : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases cases₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [instructions, readCount, copyCount, scaleSlot, slotAddress, readLow,
    readHigh, storeLow, storeHigh, increment, storeCount, success, normalStep, advance, put, scaled,
    cleared, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Cpu.undefBit, Ea.addr, Ea.offset, ea, Regs.get, Regs.set, Value.trunc,
    Value.writeView, Value.zext, Size.mask, full, Flags.shiftCount, Flags.addResult,
    Flags.logic, Flags.fromResult, Scale.toVal, used, lo, hi, packet, input]

private theorem prefix_next (s : Cpu) (n : Nat) (hn : n < 12) :
    executePrefix s (n + 1) = step instructions[n]! (executePrefix s n) := by
  have cases₀ : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
  rcases cases₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def normalPrefix (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => normalStep (normalPrefix s n) n

private theorem prefix_normal (s : Cpu) (live : s.ms = none) (n : Nat) (hn : n ≤ 11) :
    executePrefix s n = normalPrefix s n ∧ (normalPrefix s n).ms = none := by
  induction n with
  | zero => exact ⟨rfl, live⟩
  | succ n ih =>
    obtain ⟨eq, still⟩ := ih (by omega)
    rw [prefix_next s n (by omega), eq, oneStep _ still n (by omega)]
    exact ⟨rfl, (normal_live _ n (by omega)).trans still⟩

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 5000000 in
theorem computed (s : Cpu) (live : s.ms = none) :
    let t := executePrefix s 11
    t.mem = afterCount s ∧ t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp ∧
    t.rip = s.rip + 40 ∧ t.ms = none ∧ nonvolatile t = nonvolatile s ∧ ambient t = ambient s := by
  dsimp only
  rw [(prefix_normal s live 11 (by decide)).1]
  simp [normalPrefix, normalStep, scaled, cleared, advance, put, ambient, nonvolatile,
    Cpu.undefBit, Regs.set, afterCount, afterHigh, afterLow, packet, input, used, targetSlot, lo, hi,
    Flags.logic, Flags.fromResult, Flags.add, shiftFrame, BitVec.add_assoc, live]

def partialMemory (s : Cpu) (n : Nat) : Mem :=
  if 10 ≤ n then afterCount s
  else if 8 ≤ n then afterHigh s
  else if 7 ≤ n then afterLow s else s.mem

private theorem prefixFacts (s : Cpu) (live : s.ms = none) (n : Nat) (bound : n ≤ 11) :
    let t := executePrefix s n
    t.rip = s.rip + BitVec.ofNat 64 offsets[n]! ∧ t.mem = partialMemory s n := by
  dsimp only
  rw [(prefix_normal s live n bound).1]
  have cases₀ : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
  rcases cases₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [normalPrefix, normalStep, scaled, cleared, advance, put, Cpu.undefBit, Regs.set,
      partialMemory, afterCount, afterHigh, afterLow, packet, input, used, targetSlot, lo, hi,
      offsets, BitVec.add_assoc]

private theorem writeFrame (m : Mem) (p address value : Val) (n : Nat)
    (outside : ∀ i, i < n → address ≠ p + BitVec.ofNat 64 i) :
    (m.writeN p value n).read address = m.read address := by
  induction n generalizing m p value with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    rw [ih _ _ _ ?_, Mem.read_write_ne _ _ _ _ (by simpa using outside 0 (by omega))]
    intro i hi
    have equality : p + 1 + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i+1) := by
      rw [BitVec.ofNat_add]
      change p + 1 + BitVec.ofNat 64 i = p + (BitVec.ofNat 64 i + 1)
      ac_rfl
    rw [equality]
    exact outside (i+1) (by omega)

theorem writeSizeFrame (m : Mem) (p address value : Val)
    (outside : ∀ i, i < 8 → address ≠ p + BitVec.ofNat 64 i) :
    (m.writeSize .q p value).read address = m.read address :=
  writeFrame m p address value 8 outside

private theorem keepImage (base p value : Val) (m : Mem)
    (apart : ∀ i j, i < 41 → j < 8 →
      base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    memoryImage base (m.writeSize .q p value) = memoryImage base m := by
  apply List.map_congr_left
  intro i hi
  exact congrArg UInt8.ofBitVec (writeSizeFrame _ _ _ _ (fun j hj =>
    apart i j (List.mem_range.mp hi) hj))

structure SpanFrame (base : Val) (width : Nat) (s : Cpu) : Prop where
  low : ∀ i j, i < width → j < 8 → base + BitVec.ofNat 64 i ≠ targetSlot s + BitVec.ofNat 64 j
  high : ∀ i j, i < width → j < 8 → base + BitVec.ofNat 64 i ≠ targetSlot s + 8 + BitVec.ofNat 64 j
  count : ∀ i j, i < width → j < 8 → base + BitVec.ofNat 64 i ≠ packet s + 48 + BitVec.ofNat 64 j

private theorem ready (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base) (img : memoryImage base s.mem = byteImage) (frame : SpanFrame base 41 s)
    (n : Nat) (bound : n < 12) :
    fetch base (executePrefix s n) = some instructions[n]! := by
  obtain ⟨ip, mem⟩ := prefixFacts s live n (by omega)
  have image : memoryImage base (partialMemory s n) = byteImage := by
    unfold partialMemory
    split
    · rw [afterCount, keepImage _ _ _ _ frame.count, afterHigh, keepImage _ _ _ _ frame.high,
        afterLow, keepImage _ _ _ _ frame.low, img]
    split
    · rw [afterHigh, keepImage _ _ _ _ frame.high, afterLow, keepImage _ _ _ _ frame.low, img]
    split
    · rw [afterLow, keepImage _ _ _ _ frame.low, img]
    · exact img
  rw [fetch, mem, image, ip, pc]
  rw [show base + BitVec.ofNat 64 offsets[n]! - base = BitVec.ofNat 64 offsets[n]! by bv_omega]
  have cases₀ : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
  rcases cases₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem fetched_retirement (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base) (img : memoryImage base s.mem = byteImage) (frame : SpanFrame base 41 s)
    (n : Nat) (bound : n ≤ 12) :
    runFetched base s n = some (executePrefix s n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runFetched, ih (by omega)]
    simp [Bind.bind, Option.bind, ready base s live pc img frame n (by omega),
      prefix_next s n (by omega)]

set_option linter.unusedSimpArgs false in
theorem finish (s : Cpu) (live : s.ms = none)
    (stackApart : SpanFrame s.regs.rsp 8 s)
    (canonicalLink : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    let t := executePrefix s 12
    t.mem = afterCount s ∧ t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧ nonvolatile t = nonvolatile s ∧
    ambient t = ambient s := by
  let t := executePrefix s 11
  obtain ⟨mem, status, stack, _, still, nv, env⟩ := computed s live
  change t.mem = _ at mem
  change t.regs.rsp = _ at stack
  change t.ms = none at still
  have sameReturn : t.mem.readSize .q t.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    rw [mem, stack]
    apply Mem.readN_congr
    intro i hi
    unfold afterCount afterHigh afterLow
    rw [writeSizeFrame _ _ _ _ (fun j hj => stackApart.count i j hi hj),
      writeSizeFrame _ _ _ _ (fun j hj => stackApart.high i j hi hj),
      writeSizeFrame _ _ _ _ (fun j hj => stackApart.low i j hi hj)]
  have ret : executePrefix s 12 = {t with
      rip := s.mem.readSize .q s.regs.rsp
      regs := {t.regs with rsp := t.regs.rsp + 8}} := by
    change step returnInst t = _
    simp [returnInst, step, Cpu.stopped, Op.lockIllegal, still, Cpu.setReg, Cpu.setRip,
      Cpu.readMem, Regs.get, Regs.set, sameReturn, canonicalLink, Value.writeView]
  dsimp only
  rw [ret]
  exact ⟨mem, status, congrArg (· + 8) stack, rfl, still, nv, env⟩


set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
theorem fixed_trace (s : Cpu) (live : s.ms = none) :
    trace s = expectedTrace s := by
  change [observe instructions[0]! (executePrefix s 0),
    observe instructions[1]! (executePrefix s 1),
    observe instructions[2]! (executePrefix s 2),
    observe instructions[3]! (executePrefix s 3),
    observe instructions[4]! (executePrefix s 4),
    observe instructions[5]! (executePrefix s 5),
    observe instructions[6]! (executePrefix s 6),
    observe instructions[7]! (executePrefix s 7),
    observe instructions[8]! (executePrefix s 8),
    observe instructions[9]! (executePrefix s 9),
    observe instructions[10]! (executePrefix s 10),
    observe instructions[11]! (executePrefix s 11)] = _
  rw [(prefix_normal s live 11 (by decide)).1,
    (prefix_normal s live 10 (by decide)).1,
    (prefix_normal s live 9 (by decide)).1,
    (prefix_normal s live 8 (by decide)).1,
    (prefix_normal s live 7 (by decide)).1,
    (prefix_normal s live 6 (by decide)).1,
    (prefix_normal s live 5 (by decide)).1,
    (prefix_normal s live 4 (by decide)).1,
    (prefix_normal s live 3 (by decide)).1,
    (prefix_normal s live 2 (by decide)).1,
    (prefix_normal s live 1 (by decide)).1,
    (prefix_normal s live 0 (by decide)).1]
  simp [expectedTrace, observe, normalPrefix, normalStep, scaled, cleared, advance, put,
    Cpu.undefBit, Regs.set, instructions, readCount, copyCount, scaleSlot, slotAddress, readLow,
    readHigh, storeLow, storeHigh, increment, storeCount, success, returnInst, Ea.addr, Ea.offset,
    ea, Regs.get, BitVec.add_assoc, packet, input, used, targetSlot, lo, hi]

end Quic.AddRef.X86_64
