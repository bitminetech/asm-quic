import Expected.QuicTlsHashX86_64

/-! Instruction effects and little-endian memory lemmas adapted from
asm-discv5 Discv5BucketX86_64Execute and Discv5BucketX86_64Memory. -/
namespace Quic.TlsHash.X86_64
open X86
variable {link : LinkProfile}

abbrev Address := Val

theorem writeN_outside (m : Mem) (base addr value : Address) (n : Nat)
    (outside : ∀ i < n, addr ≠ base + BitVec.ofNat 64 i) :
    (m.writeN base value n).read addr = m.read addr := by
  induction n generalizing m base value with
  | zero => rfl
  | succ n ih =>
    have head : addr ≠ base := by simpa using outside 0 (by omega)
    unfold Mem.writeN
    rw [ih, Mem.read_write_ne _ _ _ _ head]
    intro i hi
    rw [BitVec.add_assoc]
    change addr ≠ base + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i)
    rw [← BitVec.ofNat_add]
    exact outside _ (by omega)

theorem read_written_byte (m : Mem) (base value : Address) (n i : Nat)
    (hi : i < n) (small : n ≤ 8) :
    (m.writeN base value n).read (base + BitVec.ofNat 64 i) = (value >>> (8 * i)).setWidth 8 := by
  induction n generalizing m base value i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.add_zero]
      unfold Mem.writeN
      rw [writeN_outside, Mem.read_write_same]
      intro j hj same
      have bad : 0#64 = BitVec.ofNat 64 (1 + j) := by
        have shifted : base = base + (BitVec.ofNat 64 1 + BitVec.ofNat 64 j) := by
          rw [← BitVec.add_assoc]
          exact same
        rw [← BitVec.ofNat_add] at shifted
        exact (BitVec.add_right_inj base).mp (by simpa only [BitVec.add_zero] using shifted)
      have natEq := congrArg BitVec.toNat bad
      change 0 = (1 + j) % 2 ^ 64 at natEq
      rw [Nat.mod_eq_of_lt (show 1 + j < 2 ^ 64 by omega)] at natEq
      omega
    | succ i =>
      have addr : base + BitVec.ofNat 64 (i + 1) = (base + 1) + BitVec.ofNat 64 i := by
        rw [BitVec.ofNat_add, BitVec.add_assoc]
        ac_rfl
      unfold Mem.writeN
      rw [addr, ih _ _ _ _ (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2
      omega

theorem readN_bit (m : Mem) (a : Address) (n byte i : Nat)
    (within : byte < n) (bit : i < 8) (word : 8 * byte + i < 64) :
    (m.readN a n).getLsbD (8 * byte + i) = (m.read (a + BitVec.ofNat 64 byte)).getLsbD i := by
  induction n generalizing a byte with
  | zero => omega
  | succ n ih =>
    rw [Mem.readN, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    cases byte with
    | zero => simp [bit, show i < 64 by omega]
    | succ byte =>
      have ge : ¬8 * (byte + 1) + i < 8 := by omega
      have sub : 8 * (byte + 1) + i - 8 = 8 * byte + i := by omega
      simp only [word, decide_true, ge, decide_false, Bool.not_false, Bool.true_and, sub,
        BitVec.getLsbD_of_ge (m.read a) _ (by omega : 8 ≤ 8 * (byte + 1) + i), Bool.or_false]
      rw [ih _ _ (by omega) (by omega), BitVec.add_assoc, show (1 : Address) = BitVec.ofNat 64 1 from rfl,
        ← BitVec.ofNat_add, Nat.add_comm 1 byte]

theorem read_write_word (m : Mem) (addr value : Address) :
    (m.writeSize .q addr value).readSize .q addr = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : 8 * (i / 8) + i % 8 = i := by omega
  have b : i / 8 < 8 := by omega
  change ((m.writeN addr value 8).readN addr 8).getLsbD i = value.getLsbD i
  calc
    ((m.writeN addr value 8).readN addr 8).getLsbD i =
        ((m.writeN addr value 8).readN addr 8).getLsbD (8 * (i / 8) + i % 8) := by rw [h]
    _ = value.getLsbD i := by
      rw [readN_bit _ _ 8 _ _ b (by omega) (by omega), read_written_byte _ _ _ 8 _ b (by decide),
        BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
      simp [show i % 8 < 8 by omega, h]

theorem read_word_unchanged {a b : Mem} (p : Address)
    (same : ∀ i < 8, a.read (p + BitVec.ofNat 64 i) = b.read (p + BitVec.ofNat 64 i)) :
    a.readSize .q p = b.readSize .q p :=
  Mem.readN_congr a b p 8 same

def continuation (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

private theorem full_mask (x : Val) : x &&& Size.mask .q = x := BitVec.and_allOnes

theorem push_effect (s : Cpu) (register : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.push .q (.reg register), len⟩ s =
      (s.push .q (s.regs.get register)).setRip (s.rip + BitVec.ofNat 64 len) := by
  change (if s.stopped then s else
    (s.push .q (s.getReg .q register)).setRip (s.rip + BitVec.ofNat 64 len)) = _
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, Cpu.getReg,
    Value.trunc, full_mask]

theorem pop_effect (s : Cpu) (register : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.pop .q (.reg register), len⟩ s =
      ((s.setReg .q .rsp (s.regs.rsp + 8#64)).setReg .q register
        (s.mem.readSize .q s.regs.rsp)).setRip (s.rip + BitVec.ofNat 64 len) := by
  change (if s.stopped then s else
    ((s.popValue .q).2.setReg .q register (s.popValue .q).1).setRip (s.rip + BitVec.ofNat 64 len)) = _
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false]
  rfl

theorem immediate_add (s : Cpu) (register : GPR) (n : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg register) (.imm n), len⟩ s =
      (((s.setFlags (Flags.add .q (s.regs.get register) n s.flags)).setReg .q register
        (s.regs.get register + n)).setRip (s.rip + BitVec.ofNat 64 len)) := by
  change (if s.stopped then s else
    (((s.setFlags (Flags.add .q (s.getReg .q register) (Value.trunc .q n) s.flags)).setReg .q register
      (Flags.addResult .q (s.getReg .q register) (Value.trunc .q n))).setRip (s.rip + BitVec.ofNat 64 len))) = _
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, Cpu.getReg,
    Flags.addResult, Value.trunc, full_mask]

theorem immediate_sub (s : Cpu) (register : GPR) (n : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .sub .q (.reg register) (.imm n), len⟩ s =
      (((s.setFlags (Flags.sub .q (s.regs.get register) n s.flags)).setReg .q register
        (s.regs.get register - n)).setRip (s.rip + BitVec.ofNat 64 len)) := by
  change (if s.stopped then s else
    (((s.setFlags (Flags.sub .q (s.getReg .q register) (Value.trunc .q n) s.flags)).setReg .q register
      (Flags.subResult .q (s.getReg .q register) (Value.trunc .q n))).setRip (s.rip + BitVec.ofNat 64 len))) = _
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, Cpu.getReg,
    Flags.subResult, Value.trunc, full_mask]

theorem call_effect (s : Cpu) (displacement : Val) (live : s.ms = none)
    (canonicalTarget : canonical (s.rip + 5#64 + displacement) = true) :
    step ⟨.call (.rel displacement), 5⟩ s =
      (s.push .q (s.rip + 5#64)).setRip (s.rip + 5#64 + displacement) := by
  change (if s.stopped then s else
    if canonical (s.rip + 5#64 + displacement) then _ else _) = _
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, canonicalTarget, if_pos]

theorem return_effect (s : Cpu) (live : s.ms = none)
    (canonicalTarget : canonical (continuation s) = true) :
    step ⟨.ret, 1⟩ s = (s.setReg .q .rsp (s.regs.rsp + 8#64)).setRip (continuation s) := by
  change (if s.stopped then s else if canonical (continuation s) then _ else _) = _
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, canonicalTarget, if_pos]
  rfl

theorem lea_rdi (s : Cpu) (dst : GPR) (offset : Val) (live : s.ms = none) :
    step ⟨.lea .q dst { base := some .rdi, disp := offset }, 7⟩ s =
      (s.setReg .q dst (s.regs.rdi + offset)).setRip (s.rip + 7) := by
  change (if s.stopped then s else _) = _
  simp [Cpu.stopped, live, Ea.offset, Regs.get]

theorem bytes_agree (m n : Mem) (p : Val) (len : Nat)
    (same : ∀ i < len, m.read (p + BitVec.ofNat 64 i) = n.read (p + BitVec.ofNat 64 i)) :
    memoryBytes m p len = memoryBytes n p len := by
  unfold memoryBytes
  apply List.map_congr_left
  intro i hi
  rw [same i (List.mem_range.mp hi)]

theorem Replay.trans {base : Val} {s t out : Cpu} {m n : Nat}
    (first : Replay link base s m t) (second : Replay link base t n out) : Replay link base s (m+n) out := by
  induction first with
  | done => simpa using second
  | next live fetched tail ih =>
    rw [Nat.succ_add]
    exact .next live fetched (ih second)

private theorem decoded_image (link : LinkProfile) : ∀ site : Fin 18,
    let entry := (instructions link)[site.val]!
    decode ((image link).drop entry.1) = some entry.2 := by cases link <;> decide +kernel

theorem fetch_at (link : LinkProfile) (base : Val) (s : Cpu) (site : Fin 18)
    (loaded : memoryBytes s.mem base (image link).length = image link)
    (pc : s.rip = base + BitVec.ofNat 64 (instructions link)[site.val]!.1) :
    fetch link base s = some (instructions link)[site.val]!.2 := by
  unfold fetch
  rw [loaded, pc, BitVec.add_comm base, BitVec.add_sub_cancel]
  have bound : ∀ i : Fin 18, (instructions link)[i.val]!.1 < 2^64 := by cases link <;> decide +kernel
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bound site)]
  exact decoded_image link site

theorem replay_at (link : LinkProfile) (base : Val) (s : Cpu) (site : Fin 18)
    (live : s.ms = none) (loaded : memoryBytes s.mem base (image link).length = image link)
    (pc : s.rip = base + BitVec.ofNat 64 (instructions link)[site.val]!.1) :
    Replay link base s 1 (step (instructions link)[site.val]!.2 s) :=
  Replay.next live (fetch_at link base s site loaded pc) (.done _)

end Quic.TlsHash.X86_64
