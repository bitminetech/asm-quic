import X86.Semantics
import Models.QuicAppPendingLinked

namespace Quic.AppPending.X86_64

open X86

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000

/-- Decoder for the encodings present in the linked AppPending leaf. -/
def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x36 :: _ =>
      some ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩
  | 0x48 :: 0x01 :: 0xfe :: _ =>
      some ⟨.bin .add .q (.reg .rsi) (.reg .rdi), 3⟩
  | 0x48 :: 0x8b :: 0x12 :: _ =>
      some ⟨.mov .q (.reg .rdx) (.mem { base := some .rdx }), 3⟩
  | 0x48 :: 0x85 :: 0xd2 :: _ =>
      some ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
  | 0x74 :: 0x1e :: _ =>
      some ⟨.jcc .e 30, 2⟩
  | 0x48 :: 0x83 :: 0x7e :: 0x08 :: 0x02 :: _ =>
      some ⟨.bin .cmp .q (.mem { base := some .rsi, disp := 8 }) (.imm 2), 5⟩
  | 0x0f :: 0x85 :: 0xfb :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.jcc .ne 251, 6⟩
  | 0x48 :: 0x8b :: 0x86 :: 0x38 :: 0x05 :: 0x00 :: 0x00 :: _ =>
      some ⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 1336 }), 7⟩
  | 0x83 :: 0xe0 :: 0x06 :: _ =>
      some ⟨.bin .and .d (.reg .rax) (.imm 6), 3⟩
  | 0x83 :: 0xf8 :: 0x02 :: _ =>
      some ⟨.bin .cmp .d (.reg .rax) (.imm 2), 3⟩
  | 0x0f :: 0x85 :: 0xe8 :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.jcc .ne 232, 6⟩
  | 0x48 :: 0xf7 :: 0x46 :: 0x48 :: 0xc0 :: 0x61 :: 0x00 :: 0x00 :: _ =>
      some ⟨.bin .test .q (.mem { base := some .rsi, disp := 72 }) (.imm 25024), 8⟩
  | 0x0f :: 0x85 :: 0xd0 :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.jcc .ne 208, 6⟩
  | 0x48 :: 0x83 :: 0xbe :: 0xe0 :: 0x00 :: 0x00 :: 0x00 :: 0xff :: _ =>
      some ⟨.bin .cmp .q (.mem { base := some .rsi, disp := 224 }) (.imm (-1)), 8⟩
  | 0x0f :: 0x85 :: 0xc2 :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.jcc .ne 194, 6⟩
  | 0x48 :: 0x03 :: 0xbf :: 0xa0 :: 0x03 :: 0x00 :: 0x00 :: _ =>
      some ⟨.bin .add .q (.reg .rdi) (.mem { base := some .rdi, disp := 928 }), 7⟩
  | 0x4c :: 0x8b :: 0x86 :: 0x88 :: 0x08 :: 0x00 :: 0x00 :: _ =>
      some ⟨.mov .q (.reg .r8) (.mem { base := some .rsi, disp := 2184 }), 7⟩
  | 0x49 :: 0x83 :: 0xf8 :: 0xff :: _ =>
      some ⟨.bin .cmp .q (.reg .r8) (.imm (-1)), 4⟩
  | 0x0f :: 0x84 :: 0xb4 :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.jcc .e 180, 6⟩
  | 0x4d :: 0x69 :: 0xc8 :: 0x60 :: 0x01 :: 0x00 :: 0x00 :: _ =>
      some ⟨.imulr .q .r9 (.reg .r8) (some 352), 7⟩
  | 0x49 :: 0x01 :: 0xf9 :: _ =>
      some ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩
  | 0x4d :: 0x8b :: 0x41 :: 0x18 :: _ =>
      some ⟨.mov .q (.reg .r8) (.mem { base := some .r9, disp := 24 }), 4⟩
  | 0x49 :: 0x83 :: 0x79 :: 0x20 :: 0xff :: _ =>
      some ⟨.bin .cmp .q (.mem { base := some .r9, disp := 32 }) (.imm (-1)), 5⟩
  | 0x74 :: 0xe1 :: _ =>
      some ⟨.jcc .e (-31), 2⟩
  | 0x4d :: 0x8b :: 0x51 :: 0x30 :: _ =>
      some ⟨.mov .q (.reg .r10) (.mem { base := some .r9, disp := 48 }), 4⟩
  | 0x41 :: 0xf7 :: 0xc2 :: 0x00 :: 0x06 :: 0x00 :: 0x00 :: _ =>
      some ⟨.bin .test .d (.reg .r10) (.imm 1536), 7⟩
  | 0x0f :: 0x85 :: 0x84 :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.jcc .ne 132, 6⟩
  | 0x74 :: 0x54 :: _ =>
      some ⟨.jcc .e 84, 2⟩
  | 0x41 :: 0xf7 :: 0xc2 :: 0x00 :: 0x10 :: 0x00 :: 0x00 :: _ =>
      some ⟨.bin .test .d (.reg .r10) (.imm 4096), 7⟩
  | 0x74 :: 0x09 :: _ =>
      some ⟨.jcc .e 9, 2⟩
  | 0x41 :: 0xf7 :: 0xc2 :: 0x00 :: 0x01 :: 0x00 :: 0x00 :: _ =>
      some ⟨.bin .test .d (.reg .r10) (.imm 256), 7⟩
  | 0x74 :: 0x6d :: _ =>
      some ⟨.jcc .e 109, 2⟩
  | 0x41 :: 0xf7 :: 0xc2 :: 0x00 :: 0x08 :: 0x00 :: 0x00 :: _ =>
      some ⟨.bin .test .d (.reg .r10) (.imm 2048), 7⟩
  | 0x75 :: 0xb0 :: _ =>
      some ⟨.jcc .ne (-80), 2⟩
  | 0x41 :: 0xf6 :: 0x81 :: 0x80 :: 0x00 :: 0x00 :: 0x00 :: 0xff :: _ =>
      some ⟨.bin .test .b (.mem { base := some .r9, disp := 128 }) (.imm (-1)), 8⟩
  | 0x75 :: 0x5a :: _ =>
      some ⟨.jcc .ne 90, 2⟩
  | 0x4d :: 0x8b :: 0x59 :: 0x68 :: _ =>
      some ⟨.mov .q (.reg .r11) (.mem { base := some .r9, disp := 104 }), 4⟩
  | 0x4d :: 0x3b :: 0x59 :: 0x60 :: _ =>
      some ⟨.bin .cmp .q (.reg .r11) (.mem { base := some .r9, disp := 96 }), 4⟩
  | 0x74 :: 0x1a :: _ =>
      some ⟨.jcc .e 26, 2⟩
  | 0x77 :: 0x9a :: _ =>
      some ⟨.jcc .a (-102), 2⟩
  | 0x4d :: 0x3b :: 0x59 :: 0x78 :: _ =>
      some ⟨.bin .cmp .q (.reg .r11) (.mem { base := some .r9, disp := 120 }), 4⟩
  | 0x73 :: 0x94 :: _ =>
      some ⟨.jcc .ae (-108), 2⟩
  | 0x48 :: 0x8b :: 0x86 :: 0x48 :: 0x08 :: 0x00 :: 0x00 :: _ =>
      some ⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 2120 }), 7⟩
  | 0x48 :: 0x3b :: 0x86 :: 0x40 :: 0x08 :: 0x00 :: 0x00 :: _ =>
      some ⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rsi, disp := 2112 }), 7⟩
  | 0x72 :: 0x38 :: _ =>
      some ⟨.jcc .b 56, 2⟩
  | 0xeb :: 0x82 :: _ =>
      some ⟨.jmp (.rel (-126)), 2⟩
  | 0x41 :: 0xf7 :: 0xc2 :: 0x80 :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.bin .test .d (.reg .r10) (.imm 128), 7⟩
  | 0x75 :: 0x2d :: _ =>
      some ⟨.jcc .ne 45, 2⟩
  | 0xeb :: 0x1d :: _ =>
      some ⟨.jmp (.rel 29), 2⟩
  | 0x41 :: 0xf7 :: 0xc2 :: 0x80 :: 0x10 :: 0x00 :: 0x00 :: _ =>
      some ⟨.bin .test .d (.reg .r10) (.imm 4224), 7⟩
  | 0x75 :: 0x22 :: _ =>
      some ⟨.jcc .ne 34, 2⟩
  | 0x75 :: 0x18 :: _ =>
      some ⟨.jcc .ne 24, 2⟩
  | 0x72 :: 0x0e :: _ =>
      some ⟨.jcc .b 14, 2⟩
  | 0x41 :: 0x83 :: 0xe2 :: 0x30 :: _ =>
      some ⟨.bin .and .d (.reg .r10) (.imm 48), 4⟩
  | 0x41 :: 0x83 :: 0xfa :: 0x10 :: _ =>
      some ⟨.bin .cmp .d (.reg .r10) (.imm 16), 4⟩
  | 0x0f :: 0x85 :: 0x4c :: 0xff :: 0xff :: 0xff :: _ =>
      some ⟨.jcc .ne (-180), 6⟩
  | 0x48 :: 0xc7 :: 0x01 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.mov .q (.mem { base := some .rcx }) (.imm 1), 7⟩
  | 0x31 :: 0xc0 :: _ =>
      some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ =>
      some ⟨.ret, 1⟩
  | 0x48 :: 0xc7 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.mov .q (.mem { base := some .rcx }) (.imm 0), 7⟩
  | _ => none

def image : List UInt8 := Linked.x86_64

def sites : List Nat :=
  [0, 3, 6, 9, 12, 14, 19, 25, 32, 35, 38, 44, 52, 58, 66, 72,
   79, 86, 90, 96, 103, 106, 110, 115, 117, 121, 128, 134, 137, 139, 146, 148,
   155, 157, 164, 166, 174, 176, 180, 184, 186, 188, 192, 194, 201, 208, 210, 212,
   219, 221, 223, 230, 232, 240, 242, 246, 250, 252, 256, 260, 266, 273, 275, 276,
   283, 285]

private def widths : List Nat :=
  [3, 3, 3, 3, 2, 5, 6, 7, 3, 3, 6, 8, 6, 8, 6, 7,
   7, 4, 6, 7, 3, 4, 5, 2, 4, 7, 6, 3, 2, 7, 2, 7,
   2, 7, 2, 8, 2, 4, 4, 2, 2, 4, 2, 7, 7, 2, 2, 7,
   2, 2, 7, 2, 8, 2, 4, 4, 2, 4, 4, 6, 7, 2, 1, 7,
   2, 1]

def address (base : Val) (off : Nat) : Val := base + BitVec.ofNat 64 off

def Loaded (base : Val) (mem : Mem) : Prop :=
  ∀ i, i < image.length → mem.read (address base i) = image[i]!.toBitVec

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode (((List.range image.length).map
    (fun i => UInt8.ofBitVec (s.mem.read (address base i)))).drop ((s.rip - base).toNat))

set_option maxHeartbeats 6000000 in
theorem image_partition : sites.map (fun off => (decode (image.drop off)).map Instr.len) =
    widths.map some := by decide +kernel

theorem fetch_site {base : Val} {s : Cpu} {off : Nat}
    (loaded : Loaded base s.mem) (pc : s.rip = address base off) (fit : off < 2^64) :
    fetch base s = decode (image.drop off) := by
  have mapped : (List.range image.length).map
      (fun i => UInt8.ofBitVec (s.mem.read (address base i))) = image := by
    apply List.ext_getElem
    · simp
    · intro j hj localBound
      simp [List.getElem_map, List.getElem_range, loaded j localBound,
        List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem localBound]
  unfold fetch
  rw [mapped, pc]
  have sub : address base off - base = BitVec.ofNat 64 off := by
    unfold address
    rw [BitVec.add_comm]
    exact BitVec.add_sub_cancel _ _
  rw [sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]

inductive ExactSteps (base : Val) : Nat → Cpu → Cpu → Prop where
  | done (s : Cpu) : ExactSteps base 0 s s
  | next {s t : Cpu} {n : Nat} {i : Instr}
      (running : s.ms = none) (fetched : fetch base s = some i)
      (tail : ExactSteps base n (step i s) t) : ExactSteps base (n + 1) s t

private theorem write_outside (m : Mem) (base addr value : Val) (n : Nat)
    (outside : ∀ i < n, addr ≠ base + BitVec.ofNat 64 i) :
    (m.writeN base value n).read addr = m.read addr := by
  induction n generalizing m base value with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    rw [ih, Mem.read_write_ne _ _ _ _ (by simpa using outside 0 (by omega))]
    intro i hi
    rw [BitVec.add_assoc]
    change addr ≠ base + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i)
    rw [← BitVec.ofNat_add]
    exact outside (1 + i) (by omega)

private theorem image_after_write {base : Val} {s : Cpu} (loaded : Loaded base s.mem)
    (value : Val) (apart : ∀ i < image.length, ∀ j < 8,
      address base i ≠ s.regs.rcx + BitVec.ofNat 64 j) :
    Loaded base (s.mem.writeSize .q s.regs.rcx value) := by
  intro i hi
  change (s.mem.writeN s.regs.rcx value 8).read (address base i) = image[i]!.toBitVec
  rw [write_outside _ _ _ _ _ (apart i hi), loaded i hi]

private theorem storeOutput (s : Cpu) (running : s.ms = none) (value : Val) :
    step ⟨.mov .q (.mem {base := some .rcx}) (.imm value), 7⟩ s =
      {s with mem := s.mem.writeSize .q s.regs.rcx value, rip := s.rip + 7} := by
  have mask : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, mask]

private def zeroStatus (s : Cpu) : Cpu :=
  let (af, q) := s.undefBit
  {q with flags := Flags.logic .d 0 af q.flags, regs := {q.regs with rax := 0}, rip := s.rip + 2}

private theorem zero_status (s : Cpu) (running : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = zeroStatus s := by
  simp [zeroStatus, step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask]

private theorem return_step (s : Cpu) (running : s.ms = none)
    (dest : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s =
      {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp} := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, dest, Value.writeView]

def exitOffset : Bool → Nat
  | true => 266
  | false => 276

/-- Both return paths fetch all three instructions from live memory, including
after the output store. The incoming stack return word is read and consumed. -/
theorem fetched_exit (base : Val) (pending : Bool) (s : Cpu)
    (loaded : Loaded base s.mem) (running : s.ms = none)
    (pc : s.rip = address base (exitOffset pending))
    (codeApart : ∀ i < image.length, ∀ j < 8, address base i ≠ s.regs.rcx + BitVec.ofNat 64 j)
    (stackApart : ∀ i < 8, ∀ j < 8,
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rcx + BitVec.ofNat 64 j)
    (dest : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    let value : Val := if pending then 1 else 0
    ∃ t, ExactSteps base 3 s t ∧
      t.mem = s.mem.writeSize .q s.regs.rcx value ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧
      t.regs = {s.regs with rsp := s.regs.rsp + 8, rax := 0} := by
  intro value
  let q := {s with mem := s.mem.writeSize .q s.regs.rcx value, rip := s.rip + 7}
  let u := zeroStatus q
  let t := {u with regs := {u.regs with rsp := u.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp}
  have loadedQ : Loaded base q.mem := image_after_write loaded value codeApart
  have qpc : q.rip = address base (exitOffset pending + 7) := by
    change s.rip + 7#64 = _
    rw [pc]
    simp [address, BitVec.add_assoc, BitVec.ofNat_add]
  have upc : u.rip = address base (exitOffset pending + 9) := by
    change q.rip + 2#64 = _
    rw [qpc]
    simp [address, BitVec.add_assoc, BitVec.ofNat_add]
  have loadedU : Loaded base u.mem := loadedQ
  have sameStack : u.mem.readSize .q u.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    change (s.mem.writeSize .q s.regs.rcx value).readN s.regs.rsp 8 =
      s.mem.readN s.regs.rsp 8
    apply Mem.readN_congr
    intro i hi
    exact write_outside _ _ _ _ _ (stackApart i hi)
  have decoded0 : decode (image.drop (exitOffset pending)) =
      some ⟨.mov .q (.mem {base := some .rcx}) (.imm value), 7⟩ := by
    change decode (image.drop (exitOffset pending)) =
      some ⟨.mov .q (.mem {base := some .rcx}) (.imm (if pending then 1 else 0)), 7⟩
    cases pending <;> decide +kernel
  have decoded1 : decode (image.drop (exitOffset pending + 7)) =
      some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := by
    cases pending <;> decide +kernel
  have decoded2 : decode (image.drop (exitOffset pending + 9)) = some ⟨.ret, 1⟩ := by
    cases pending <;> decide +kernel
  have h0 := (fetch_site loaded pc (by cases pending <;> decide)).trans decoded0
  have h1 := (fetch_site loadedQ qpc (by cases pending <;> decide)).trans decoded1
  have h2 := (fetch_site loadedU upc (by cases pending <;> decide)).trans decoded2
  have e0 := storeOutput s running value
  have e1 := zero_status q running
  have e2 : step ⟨.ret, 1⟩ u = t := by
    rw [return_step u running (sameStack.symm ▸ dest), sameStack]
  refine ⟨t, ?_, rfl, rfl, running, rfl⟩
  exact .next running h0 (e0.symm ▸ (.next running h1
    (e1.symm ▸ (.next running h2 (e2.symm ▸ .done t)))))

end Quic.AppPending.X86_64
