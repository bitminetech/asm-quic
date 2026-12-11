import Expected.QuicPhaseStartX86_64

/-! Memory and call effects adapted from the checked TLS wrapper lemmas. -/
namespace Quic.PhaseStart.X86_64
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


private theorem fetched (base : Word) (offset : Nat) (s t : Cpu) (i : Instr) (ev : Event)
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

private theorem append {base : Word} {s u t : Cpu} {a b : List Event}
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

theorem storesApart (base : Word) (s : Cpu) (x : Word) (n : Nat)
    (frame : apart x n (stackBase s) 56) (conn : apart x n s.regs.rdi connectionSize) :
    ∀ p ∈ prefixStores base s, apart x n p.1 8 := by
  have localWord (off : Nat) (h : off ≤ 48) : apart x n (stackBase s + BitVec.ofNat 64 off) 8 := by
    simpa only [BitVec.add_zero] using subApart frame (i := 0) (j := off)
      (m := n) (n := 8) (by omega) (by omega)
  intro p hp
  simp [prefixStores] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact localWord 8 (by decide)
  · exact localWord 16 (by decide)
  · exact localWord 24 (by decide)
  · simpa only [BitVec.add_zero] using subApart conn (i := 0) (j := 0x7e8)
      (m := n) (n := 8) (by omega) (by decide)
  · exact fun i hi j hj => frame i hi j (by omega)

private theorem ptoSame (base : Word) (s : Cpu) (r w x : Word → Prop) (e : Entry base s r w x) :
    Quic.PTOPeriodUncapped.X86_64.memoryImage (ptoBase base) (preparedMemory base s) =
      Quic.PTOPeriodUncapped.X86_64.byteImage := by
  rw [← e.ptoImage]
  unfold Quic.PTOPeriodUncapped.X86_64.memoryImage
  apply List.map_congr_left
  intro i hi
  unfold preparedMemory
  exact congrArg UInt8.ofBitVec (foldRead (prefixStores base s) (ptoBase base) Quic.PTOPeriodUncapped.X86_64.byteImage.length s.mem
    (storesApart base s _ _ e.ptoStack e.ptoConn) i (List.mem_range.mp hi))

private theorem timerSame (base : Word) (s : Cpu) (r w x : Word → Prop) (e : Entry base s r w x)
    (n : Nat) :
    memoryImage base (((prefixStores base s).take n).foldl (fun mem (a,v) => mem.writeSize .q a v) s.mem)
      = byteImage := by
  rw [← e.image]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  rw [foldRead ((prefixStores base s).take n) base byteImage.length s.mem
    (fun a h => storesApart base s _ _ e.codeStack e.codeConn a (List.mem_of_mem_take h))
    i (List.mem_range.mp hi)]

private def spill (base : Word) (s : Cpu) (n : Nat) : Mem :=
  ((prefixStores base s).take n).foldl (fun m (a,v) => m.writeSize .q a v) s.mem

private def atPrefix (base : Word) (s : Cpu) : Nat → Cpu
  | 0 => s
  | i + 1 =>
    let pc := ([4,8,13,22,29,36,41,46,51] : List Nat)[i]!
    let stores := ([0,1,2,3,3,4,4,4,5] : List Nat)[i]!
    let rsp := if i = 8 then stackBase s else s.regs.rsp - 40
    let rsi := if i ≥ 6 then stackBase s + 24 else s.regs.rsi
    let rdx := if i ≥ 7 then stackBase s + 32 else s.regs.rdx
    let rax := if i ≥ 4 then nextPN s else s.regs.rax
    let regs := { s.regs with rsp, rsi, rdx, rax }
    let rip := if i = 8 then ptoBase base else address base pc
    { s with regs, mem := spill base s stores, flags := Flags.sub .q s.regs.rsp 40 s.flags, rip }

private theorem sumAddr (base : Word) (i n : Nat) :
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

private theorem leaStep (s : Cpu) (dst : GPR) (disp : Int) (alive : s.ms = none) :
    step ⟨.lea .q dst {base := some .rsp, disp}, 5⟩ s =
      (s.setReg .q dst (s.regs.rsp + (↑disp : Word))).setRip (s.rip + 5) := by
  change (if s.stopped then s else _) = _
  simp [Cpu.stopped, alive, Ea.offset, Regs.get]


private theorem prefixExec (base : Word) (s : Cpu) (r w x : Word → Prop) (entry : Entry base s r w x) :
    Fetched base s (prefixTrace base s) (atPrefix base s 9) := by
  have startPc : s.rip = address base 0 := by simpa [address] using entry.ip
  have target : canonical (ptoBase base) = true := by simpa [address] using entry.ptoCanonical 0 (by decide)
  have jump : address base 46 + 5#64 + (-0x7f23 : Word) = ptoBase base := by
    unfold address ptoBase
    bv_omega
  have frame (d : Nat) : s.regs.rsp - 40 + BitVec.ofNat 64 d =
      stackBase s + BitVec.ofNat 64 (d + 8) := by
    unfold stackBase
    rw [BitVec.ofNat_add]
    bv_omega
  have subFrame : s.regs.rsp - 40 - 8 = stackBase s := by unfold stackBase; bv_omega
  have continuationPc : address base 46 + 5#64 = continuation base := sumAddr base 46 5
  have a0 := fetched base 0 s (atPrefix base s 1)
    ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ (address base 0, none, none)
    entry.image entry.live startPc (by decide) (by decide)
    (by rw [← startPc]; rfl) (by rw [immediate_sub _ _ _ _ entry.live, entry.ip]; rfl)
  have a1 := fetched base 4 (atPrefix base s 1) (atPrefix base s 2)
    ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩ (address base 4, none, some (stackBase s + 8, 8))
    (timerSame base s r w x entry 0) entry.live rfl (by decide) (by decide)
    (by simpa [observe, Quic.PTOPeriodUncapped.X86_64.observe, Ea.addr, Ea.offset, Regs.get, atPrefix] using congrArg (fun a : Word => (address base 4, (none : Option (Word × Nat)), some (a, (8 : Nat)))) (frame 0)) (by
      refine (storeStep (atPrefix base s 1) _ _ .rsp 0 4 entry.live (Or.inr ⟨.rdi, rfl, rfl⟩)).trans ?_
      change {(atPrefix base s 1) with mem := (spill base s 0).writeSize .q (s.regs.rsp - 40 + BitVec.ofNat 64 0) (s.regs.rdi), rip := address base 4 + 4#64} = _; rw [frame 0, sumAddr]; rfl)
  have a2 := fetched base 8 (atPrefix base s 2) (atPrefix base s 3)
    ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩ (address base 8, none, some (stackBase s + 16, 8))
    (timerSame base s r w x entry 1) entry.live rfl (by decide) (by decide)
    (by simpa [observe, Quic.PTOPeriodUncapped.X86_64.observe, Ea.addr, Ea.offset, Regs.get, atPrefix] using congrArg (fun a : Word => (address base 8, (none : Option (Word × Nat)), some (a, (8 : Nat)))) (frame 8)) (by
      refine (storeStep (atPrefix base s 2) _ _ .rsp 8 5 entry.live (Or.inr ⟨.rsi, rfl, rfl⟩)).trans ?_
      change {(atPrefix base s 2) with mem := (spill base s 1).writeSize .q (s.regs.rsp - 40 + BitVec.ofNat 64 8) (s.regs.rsi), rip := address base 8 + 5#64} = _; rw [frame 8, sumAddr]; rfl)
  have a3 := fetched base 13 (atPrefix base s 3) (atPrefix base s 4)
    ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 2), 9⟩ (address base 13, none, some (stackBase s + 24, 8))
    (timerSame base s r w x entry 2) entry.live rfl (by decide) (by decide)
    (by simpa [observe, Quic.PTOPeriodUncapped.X86_64.observe, Ea.addr, Ea.offset, Regs.get, atPrefix] using congrArg (fun a : Word => (address base 13, (none : Option (Word × Nat)), some (a, (8 : Nat)))) (frame 16)) (by
      refine (storeStep (atPrefix base s 3) _ _ .rsp 16 9 entry.live (Or.inl rfl)).trans ?_
      change {(atPrefix base s 3) with mem := (spill base s 2).writeSize .q (s.regs.rsp - 40 + BitVec.ofNat 64 16) (2), rip := address base 13 + 9#64} = _; rw [frame 16, sumAddr]; rfl)
  have readPN : (spill base s 3).readSize .q (s.regs.rdi + nextOffset) = nextPN s := by
    apply read_word_unchanged
    apply foldRead
    intro p hp
    change p ∈ [(stackBase s + 8, s.regs.rdi), (stackBase s + 16, s.regs.rsi), (stackBase s + 24, 2)] at hp
    simp at hp
    rcases hp with rfl | rfl | rfl
    · exact subApart entry.connStack (i := 0x540) (j := 8) (by decide) (by decide)
    · exact subApart entry.connStack (i := 0x540) (j := 16) (by decide) (by decide)
    · exact subApart entry.connStack (i := 0x540) (j := 24) (by decide) (by decide)
  have a4 := fetched base 22 (atPrefix base s 4) (atPrefix base s 5)
    ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 0x540}), 7⟩
    (address base 22, some (s.regs.rdi + nextOffset, 8), none)
    (timerSame base s r w x entry 3) entry.live rfl (by decide) (by decide)
    (by simp [observe, Quic.PTOPeriodUncapped.X86_64.observe, Ea.addr, Ea.offset, Regs.get, atPrefix, nextOffset]) (by
      have can := entry.nextReadable.1
      change canonical (s.regs.rdi + 0x540) = true at can
      simp [step, Cpu.stopped, entry.live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
        Cpu.writeOperand, Cpu.readMem, Cpu.setRip, Cpu.setReg, Ea.addr, Ea.offset,
        Regs.get, Regs.set, atPrefix, sumAddr]
      exact readPN)
  have a4' := fetched base 29 (atPrefix base s 5) (atPrefix base s 6)
    ⟨.mov .q (.mem {base := some .rdi, disp := 0x7e8}) (.reg .rax), 7⟩
    (address base 29, none, some (s.regs.rdi + phaseFirstOffset, 8))
    (timerSame base s r w x entry 3) entry.live rfl (by decide) (by decide) (by simp [observe, Quic.PTOPeriodUncapped.X86_64.observe, Ea.addr, Ea.offset, Regs.get, atPrefix, phaseFirstOffset]) (by
      refine (storeStep (atPrefix base s 5) _ _ .rdi 0x7e8 7 entry.live (Or.inr ⟨.rax, rfl, rfl⟩)).trans ?_
      change {(atPrefix base s 5) with mem := (spill base s 3).writeSize .q (s.regs.rdi + phaseFirstOffset) (nextPN s), rip := address base 29 + 7#64} = _
      rw [sumAddr]; rfl)
  have a5 := fetched base 36 (atPrefix base s 6) (atPrefix base s 7)
    ⟨.lea .q .rsi {base := some .rsp, disp := 16}, 5⟩ (address base 36, none, none)
    (timerSame base s r w x entry 4) entry.live rfl (by decide) (by decide)
    (by rfl) (by
      refine (leaStep (atPrefix base s 6) .rsi 16 entry.live).trans ?_
      change (((atPrefix base s 6).setReg .q .rsi (s.regs.rsp - 40 + BitVec.ofNat 64 16)).setRip (address base 36 + 5#64)) = _; rw [frame 16, sumAddr]; rfl)
  have a6 := fetched base 41 (atPrefix base s 7) (atPrefix base s 8)
    ⟨.lea .q .rdx {base := some .rsp, disp := 24}, 5⟩ (address base 41, none, none)
    (timerSame base s r w x entry 4) entry.live rfl (by decide) (by decide)
    (by rfl) (by
      refine (leaStep (atPrefix base s 7) .rdx 24 entry.live).trans ?_
      change (((atPrefix base s 7).setReg .q .rdx (s.regs.rsp - 40 + BitVec.ofNat 64 24)).setRip (address base 41 + 5#64)) = _; rw [frame 24, sumAddr]; rfl)
  have a7 := fetched base 46 (atPrefix base s 8) (atPrefix base s 9)
    ⟨.call (.rel (-0x7f23)), 5⟩ (address base 46, none, some (stackBase s, 8))
    (timerSame base s r w x entry 4) entry.live rfl (by decide) (by decide)
    (by change (address base 46, none, some (s.regs.rsp - 40 - 8, 8)) = _; rw [subFrame]) (by
      have c : canonical ((atPrefix base s 8).rip + 5#64 + (-0x7f23 : Word)) = true := by
        change canonical (address base 46 + 5#64 + (-0x7f23 : Word)) = true
        rwa [jump]
      rw [call_effect (atPrefix base s 8) (-0x7f23) entry.live c]
      change {(atPrefix base s 8) with regs := ((atPrefix base s 8).regs.set .rsp (s.regs.rsp - 40 - 8)), mem := (spill base s 4).writeSize .q (s.regs.rsp - 40 - 8) (address base 46 + 5#64), rip := address base 46 + 5#64 + (-0x7f23 : Word)} = _
      rw [subFrame, jump, continuationPc]
      rfl)
  exact append a0 (append a1 (append a2 (append a3 (append a4 (append a4' (append a5 (append a6 a7)))))))


private theorem preparedReturn (base : Word) (s : Cpu) :
    (preparedMemory base s).readSize .q (stackBase s) = continuation base := by
  exact read_write_word (spill base s 4) (stackBase s) (continuation base)

private theorem preparedSpace (base : Word) (s : Cpu) (r w x : Word → Prop) (e : Entry base s r w x) :
    (preparedMemory base s).readSize .q (stackBase s + 24) = 2 := by
  let f := stackBase s
  have ret' : apart f 8 (f + 24) 8 := by
    simpa only [BitVec.add_zero] using separateOffset f (i := 0) (j := 24) (m := 8) (n := 8)
      (by decide) (by decide)
  have ret := apartSymm ret'
  have conn : apart (f + 24) 8 (s.regs.rdi + phaseFirstOffset) 8 := by
    exact subApart (apartSymm e.connStack) (i := 24) (j := 0x7e8) (m := 8) (n := 8)
      (by decide) (by decide)
  let initial := (s.mem.writeSize .q (f + 8) s.regs.rdi).writeSize .q (f + 16) s.regs.rsi
  let saved := initial.writeSize .q (f + 24) 2
  let reset := saved.writeSize .q (s.regs.rdi + phaseFirstOffset) (nextPN s)
  change (reset.writeSize .q f (continuation base)).readSize .q (f + 24) = 2
  exact (stableWord reset (f + 24) f (continuation base) ret).trans
    ((stableWord saved (f + 24) (s.regs.rdi + phaseFirstOffset) (nextPN s) conn).trans
      (read_write_word initial (f + 24) 2))

private theorem preparedConn (base : Word) (s : Cpu) (r w x : Word → Prop) (e : Entry base s r w x)
    (off : Nat) (high : 0x7f0 ≤ off) (upper : off + 8 ≤ connectionSize) :
    (preparedMemory base s).readSize .q (s.regs.rdi + BitVec.ofNat 64 off) =
      s.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 off) := by
  let a := s.regs.rdi + BitVec.ofNat 64 off
  let f := stackBase s
  have localWord (j : Nat) (h : j + 8 ≤ 56) : apart a 8 (f + BitVec.ofNat 64 j) 8 :=
    subApart e.connStack upper h
  have ret : apart a 8 f 8 := by simpa only [BitVec.add_zero] using localWord 0 (by decide)
  have count : apart a 8 (s.regs.rdi + phaseFirstOffset) 8 :=
    apartSymm (separateOffset s.regs.rdi (i := 0x7e8) (j := off) high (by unfold connectionSize at upper; omega))
  change (((((s.mem.writeSize .q (f + 8) s.regs.rdi).writeSize .q (f + 16) s.regs.rsi).writeSize .q
    (f + 24) 2).writeSize .q (s.regs.rdi + phaseFirstOffset) (nextPN s)).writeSize .q f (continuation base)).readSize .q a = _
  exact (stableWord _ _ _ _ ret).trans ((stableWord _ _ _ _ count).trans
    ((stableWord _ _ _ _ (localWord 24 (by decide))).trans
      ((stableWord _ _ _ _ (localWord 16 (by decide))).trans (stableWord _ _ _ _ (localWord 8 (by decide))))))

theorem prefix_ready :
    ∀ base s r w x, Entry base s r w x →
      ∃ t, Fetched base s (prefixTrace base s) t ∧ t.mem = preparedMemory base s ∧
        t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = stackBase s + 24 ∧
        t.regs.rdx = stackBase s + 32 ∧ t.regs.rsp = stackBase s ∧
        Quic.PTOPeriodUncapped.X86_64.Entry (ptoBase base) t r w x ∧
        Quic.PTOPeriodUncapped.X86_64.PeriodIO t r ∧ Quic.PTOPeriodUncapped.X86_64.inputs t = ptoInputs s ∧
        t.mem.readSize .q t.regs.rsp = continuation base ∧
        Quic.PTOPeriodUncapped.X86_64.nonvolatile t = Quic.PTOPeriodUncapped.X86_64.nonvolatile s ∧
        Quic.PTOPeriodUncapped.X86_64.ambient t = Quic.PTOPeriodUncapped.X86_64.ambient s := by
  intro base s r w x e
  let t := atPrefix base s 9
  let f := stackBase s
  have low := e.stackLow
  have high := e.stackHigh
  have alignment := e.stackAligned
  have natFrame : f.toNat = s.regs.rsp.toNat - 48 := by
    change (s.regs.rsp - 48#64).toNat = _
    exact BitVec.toNat_sub_of_le (x := s.regs.rsp) (y := 48#64) low
  have atLocal (n : Nat) (bound : n ≤ 48) : extent (f + BitVec.ofNat 64 n) 8 ↔ n % 8 = 0 := by
    have frameSum : (f + BitVec.ofNat 64 n).toNat = f.toNat + n := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64),
        Nat.mod_eq_of_lt (by omega : f.toNat + n < 2^64)]
    unfold extent
    rw [frameSum, natFrame]
    omega
  have canonicalReturn : canonical (continuation base) = true :=
    e.codeCanonical 51 (by decide)
  have stackReadable (n i : Nat) (bound : n+i < 56) : r (address (f + BitVec.ofNat 64 n) i) := by
    unfold address
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact e.stackReadable (n+i) bound
  have stackWritable (n i : Nat) (bound : n+i < 48) : w (address (f + BitVec.ofNat 64 n) i) := by
    unfold address
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact e.stackWritable (n+i) bound
  have connLocal (n : Nat) (bound : n + 8 ≤ 56) :
      apart s.regs.rdi connectionSize (f + BitVec.ofNat 64 n) 8 := by
    simpa only [BitVec.add_zero] using subApart e.connStack (i := 0) (j := n)
      (m := connectionSize) (n := 8) (by omega) bound
  have codeOut : apart (ptoBase base) Quic.PTOPeriodUncapped.X86_64.byteImage.length (f + 32) 8 := by
    simpa only [BitVec.add_zero] using subApart e.ptoStack (i := 0) (j := 32)
      (m := Quic.PTOPeriodUncapped.X86_64.byteImage.length) (n := 8) (by omega) (by decide)
  have returnValue : t.mem.readSize .q t.regs.rsp = continuation base := preparedReturn base s
  have leaf : Quic.PTOPeriodUncapped.X86_64.Entry (ptoBase base) t r w x := {
    image := ptoSame base s r w x e
    live := e.live
    ip := rfl
    codeExtent := e.ptoExtent
    codeExecutable := e.ptoExecutable
    canonicalCode := e.ptoCanonical
    canonicalSpace := e.stackCanonical 24 (by decide)
    canonicalReturn := returnValue ▸ canonicalReturn
    connExtent := e.connExtent
    spaceExtent := (atLocal 24 (by decide)).mpr (by decide)
    outputExtent := (atLocal 32 (by decide)).mpr (by decide)
    stackExtent := by change f.toNat + 8 ≤ 2^64; omega
    stackAligned := by change f.toNat % 16 = 8; omega
    directionClear := e.directionClear
    spaceReadable := fun i hi => stackReadable 24 i (by omega)
    stackReadable := fun i hi => e.stackReadable i (by omega)
    outputWritable := fun i hi => stackWritable 32 i (by omega)
    connSpace := connLocal 24 (by decide)
    connOutput := connLocal 32 (by decide)
    spaceOutput := separateOffset f (i := 24) (j := 32) (by decide) (by decide)
    stackOutput := by
      simpa only [BitVec.add_zero] using separateOffset f (i := 0) (j := 32)
        (m := 8) (n := 8) (by decide) (by decide)
    codeOutput := codeOut }
  have io : Quic.PTOPeriodUncapped.X86_64.PeriodIO t r :=
    ⟨e.connReadable, e.stackCanonical 32 (by decide)⟩
  have inputSpace := preparedSpace base s r w x e
  have inputSmooth := preparedConn base s r w x e 0x8e0 (by decide) (by decide)
  have inputVariance := preparedConn base s r w x e 0x8e8 (by decide) (by decide)
  have inputDelay := preparedConn base s r w x e 0x830 (by decide) (by decide)
  have inputCount := preparedConn base s r w x e 0x8f8 (by decide) (by decide)
  have pack (a b c d e f g h i j : Word)
      (ha : a = f) (hb : b = g) (hc : c = h) (hd : d = i) (he : e = j) :
      Quic.PTOPeriodUncapped.PublicWords.mk a b c d e = Quic.PTOPeriodUncapped.PublicWords.mk f g h i j := by
    rw [ha, hb, hc, hd, he]
  have inputs : Quic.PTOPeriodUncapped.X86_64.inputs t = ptoInputs s :=
    pack _ _ _ _ _ _ _ _ _ _ inputSpace inputSmooth inputVariance inputDelay inputCount
  exact ⟨t, prefixExec base s r w x e, rfl, rfl, rfl, rfl, rfl, leaf, io, inputs, returnValue, rfl, rfl⟩

theorem prefix_equal : PrefixExpected := by
  intro base s r w x e
  obtain ⟨t, trace, mem, conn, _, out, stack, leaf, io, inputs, address, saved, ambient⟩ :=
    prefix_ready base s r w x e
  exact ⟨t, trace, mem, conn, out, stack, leaf, io, inputs, address, saved, ambient⟩

#print axioms Quic.PhaseStart.X86_64.prefix_equal

end Quic.PhaseStart.X86_64
