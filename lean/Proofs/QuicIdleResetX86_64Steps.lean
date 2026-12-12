import Expected.QuicIdleResetX86_64

/-! Memory and call effects adapted from the checked TLS wrapper lemmas. -/
namespace Quic.IdleReset.X86_64
open X86
open Quic.PTOPeriodUncapped (apart extent connectionSize delayOffset smoothOffset varianceOffset countOffset Event)
open Quic.PTOPeriodUncapped.X86_64 (address)

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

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

private theorem full_mask (x : Val) : x &&& Size.mask .q = x := BitVec.and_allOnes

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


theorem fetched (base : Word) (offset : Nat) (s t : Cpu) (i : Instr) (ev : Event)
    (image : memoryImage base s.mem = byteImage) (life : s.ms = none)
    (pc : s.rip = address base offset) (decodes : decode (byteImage.drop offset) = some i)
    (bound : offset < 2^64) (observation : observe i s = ev) (exec : step i s = t) :
    Fetched base s [ev] t := by
  have read : fetch base s = some i := by
    unfold fetch
    rw [image, pc]
    have cancels : address base offset - base = BitVec.ofNat 64 offset := by unfold address; bv_omega
    rw [cancels, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    exact decodes
  rw [← exec, ← observation]
  exact .next life read (.done _)

theorem append {base : Word} {s u t : Cpu} {a b : List Event}
    (first : Fetched base s a u) (last : Fetched base u b t) : Fetched base s (a ++ b) t := by
  induction first with
  | done => exact last
  | next live fetch _ ih => exact .next live fetch (ih last)

theorem subApart (h : apart a an b bn) (hi : i + m ≤ an) (hj : j + n ≤ bn) :
    apart (a + BitVec.ofNat 64 i) m (b + BitVec.ofNat 64 j) n := by
  intro k hk l hl
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega) _ (by omega)

theorem apartSymm (h : apart a an b bn) : apart b bn a an :=
  fun i hi j hj => (h j hj i hi).symm

theorem separateOffset (a : Word) (hi : i + m ≤ j) (hj : j + n ≤ 2^64) :
    apart (a + BitVec.ofNat 64 i) m (a + BitVec.ofNat 64 j) n := by
  intro k hk l hl
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  intro eq
  have eq' : BitVec.ofNat 64 (i + k) = BitVec.ofNat 64 (j + l) := by bv_omega
  have hx := congrArg BitVec.toNat eq'
  simp only [BitVec.toNat_ofNat] at hx
  omega

theorem stableWord (m : Mem) (query p value : Word) (h : apart query 8 p 8) :
    (m.writeSize .q p value).readSize .q query = m.readSize .q query := by
  apply read_word_unchanged
  intro i hi
  exact writeN_outside _ _ _ _ _ (h i hi)

theorem foldRead (stores : List (Word × Word)) (base : Word) (width : Nat)
    (m : Mem) (sep : ∀ p ∈ stores, apart base width p.1 8) :
    ∀ i, i < width →
      ((stores.foldl (fun mem (a, v) => mem.writeSize .q a v) m).read (address base i)) =
        m.read (address base i) := by
  intro i hi
  induction stores generalizing m with
  | nil => rfl
  | cons h tail ih =>
    exact (ih _ (fun p hp => sep p (by simp [hp]))).trans
      (writeN_outside _ _ _ _ _ (sep h (by simp) i hi))

theorem sumAddr (base : Word) (i n : Nat) :
    address base i + BitVec.ofNat 64 n = address base (i+n) := by
  unfold address
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem storeStep (s : Cpu) (src : Operand) (value : Word) (reg : GPR) (disp : Int) (n : Nat)
    (alive : s.ms = none) (h : src = .imm value ∨ ∃ g, src = .reg g ∧ value = s.regs.get g) :
    step ⟨.mov .q (.mem {base := some reg, disp}) src, n⟩ s =
      {s with mem := s.mem.writeSize .q (s.regs.get reg + (↑disp : Word)) value, rip := s.rip + BitVec.ofNat 64 n} := by
  rcases h with rfl | ⟨g,rfl,rfl⟩ <;>
    simp [step, Cpu.stopped, alive, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.writeMem, Cpu.setRip,
      Ea.addr, Ea.offset, Value.trunc, full_mask]

def move (s : Cpu) (r : GPR) (v pc : Word) : Cpu :=
  {s with regs := s.regs.set r v, rip := pc}

theorem loadWord (s : Cpu) (d b : GPR) (disp : Int) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg d) (.mem {base := some b, disp := disp}), n⟩ s =
      move s d (s.mem.readSize .q (s.regs.get b + (↑disp : Word))) (s.rip + BitVec.ofNat 64 n) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset,
    Value.writeView]
  try (cases d <;> rfl)

theorem decoded_image : DecoderExpected := by
  constructor
  · decide +kernel
  · rfl

end Quic.IdleReset.X86_64
