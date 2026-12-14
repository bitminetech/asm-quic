import Proofs.QuicConnFindODCIDX86Memory

namespace Quic.ConnFindODCID.X86_64

open X86 Quic.Put24.Contract Registered
open Quic.Rd8.X86_64 (writeOutput_frame output_preserves_return allOnes carry)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {base target : Word} {m : Mem} {s u : Cpu} {b : Buffers} {i n : Nat}


theorem decodeSite {off : Nat} {op : Instr} (bytes : List UInt8)
    (ok : off + bytes.length ≤ 201) (pos : off < 201)
    (select : rows.find? (fun row => row.1 == off) = some (off, bytes, op))
    (same : ∀ j : Fin bytes.length, (image .linuxX86)[off+j.val]! = bytes[j.val]!)
    (f : Ready base target off s) : fetch base s = some op :=
  fetchAt off bytes ok pos f select (fun j hj => same ⟨j,hj⟩)

theorem ins0 (f : Ready base target 0 s) :
    fetch base s = some ⟨.bin .cmp .q (.mem {base := some .r8}) (.imm 32), 4⟩ :=
  decodeSite [0x49, 0x83, 0x38, 0x20] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins4 (f : Ready base target 4 s) :
    fetch base s = some ⟨.jcc .b 176, 6⟩ :=
  decodeSite [0x0f, 0x82, 0xb0, 0x00, 0x00, 0x00] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins10 (f : Ready base target 10 s) :
    fetch base s = some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi}), 3⟩ :=
  decodeSite [0x48, 0x8b, 0x07] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins13 (f : Ready base target 13 s) :
    fetch base s = some ⟨.bin .cmp .q (.reg .rax) (.imm 20), 4⟩ :=
  decodeSite [0x48, 0x83, 0xf8, 0x14] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins17 (f : Ready base target 17 s) :
    fetch base s = some ⟨.jcc .a 169, 6⟩ :=
  decodeSite [0x0f, 0x87, 0xa9, 0x00, 0x00, 0x00] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins23 (f : Ready base target 23 s) :
    fetch base s = some ⟨.mov .q (.reg .r8) (.mem {base := some .rcx, disp := 920}), 7⟩ :=
  decodeSite [0x4c, 0x8b, 0x81, 0x98, 0x03, 0x00, 0x00] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins30 (f : Ready base target 30 s) :
    fetch base s = some ⟨.mov .q (.reg .r10) (.mem {base := some .rcx, disp := 912}), 7⟩ :=
  decodeSite [0x4c, 0x8b, 0x91, 0x90, 0x03, 0x00, 0x00] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins37 (f : Ready base target 37 s) :
    fetch base s = some ⟨.bin .add .q (.reg .r10) (.reg .rcx), 3⟩ :=
  decodeSite [0x49, 0x01, 0xca] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins40 (f : Ready base target 40 s) :
    fetch base s = some ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩ :=
  decodeSite [0x48, 0x8b, 0x36] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins43 (f : Ready base target 43 s) :
    fetch base s = some ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩ :=
  decodeSite [0x4d, 0x85, 0xc0] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins46 (f : Ready base target 46 s) :
    fetch base s = some ⟨.jcc .e 140, 6⟩ :=
  decodeSite [0x0f, 0x84, 0x8c, 0x00, 0x00, 0x00] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins52 (f : Ready base target 52 s) :
    fetch base s = some ⟨.bin .cmp .d (.mem {base := some .r10, disp := 4}) (.imm 0), 5⟩ :=
  decodeSite [0x41, 0x83, 0x7a, 0x04, 0x00] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins57 (f : Ready base target 57 s) :
    fetch base s = some ⟨.jcc .e 112, 2⟩ :=
  decodeSite [0x74, 0x70] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins59 (f : Ready base target 59 s) :
    fetch base s = some ⟨.bin .cmp .q (.mem {base := some .r10, disp := 16}) (.imm 0), 5⟩ :=
  decodeSite [0x49, 0x83, 0x7a, 0x10, 0x00] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins64 (f : Ready base target 64 s) :
    fetch base s = some ⟨.jcc .e 105, 2⟩ :=
  decodeSite [0x74, 0x69] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins66 (f : Ready base target 66 s) :
    fetch base s = some ⟨.bin .cmp .q (.mem {base := some .r10, disp := 8}) (.imm 1), 5⟩ :=
  decodeSite [0x49, 0x83, 0x7a, 0x08, 0x01] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins71 (f : Ready base target 71 s) :
    fetch base s = some ⟨.jcc .ne 98, 2⟩ :=
  decodeSite [0x75, 0x62] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins73 (f : Ready base target 73 s) :
    fetch base s = some ⟨.bin .cmp .q (.mem {base := some .r10, disp := 32}) (.reg .rsi), 4⟩ :=
  decodeSite [0x49, 0x39, 0x72, 0x20] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins77 (f : Ready base target 77 s) :
    fetch base s = some ⟨.jcc .ne 92, 2⟩ :=
  decodeSite [0x75, 0x5c] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins79 (f : Ready base target 79 s) :
    fetch base s = some ⟨.bin .cmp .q (.mem {base := some .r10, disp := 232}) (.reg .rax), 7⟩ :=
  decodeSite [0x49, 0x39, 0x82, 0xe8, 0x00, 0x00, 0x00] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins86 (f : Ready base target 86 s) :
    fetch base s = some ⟨.jcc .ne 83, 2⟩ :=
  decodeSite [0x75, 0x53] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins88 (f : Ready base target 88 s) :
    fetch base s = some ⟨.mov .q (.reg .r11) (.mem {base := some .rdi, disp := 8}), 4⟩ :=
  decodeSite [0x4c, 0x8b, 0x5f, 0x08] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins92 (f : Ready base target 92 s) :
    fetch base s = some ⟨.bin .cmp .q (.mem {base := some .r10, disp := 240}) (.reg .r11), 7⟩ :=
  decodeSite [0x4d, 0x39, 0x9a, 0xf0, 0x00, 0x00, 0x00] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins99 (f : Ready base target 99 s) :
    fetch base s = some ⟨.jcc .ne 70, 2⟩ :=
  decodeSite [0x75, 0x46] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins101 (f : Ready base target 101 s) :
    fetch base s = some ⟨.mov .q (.reg .r11) (.mem {base := some .rdi, disp := 16}), 4⟩ :=
  decodeSite [0x4c, 0x8b, 0x5f, 0x10] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins105 (f : Ready base target 105 s) :
    fetch base s = some ⟨.bin .cmp .q (.mem {base := some .r10, disp := 248}) (.reg .r11), 7⟩ :=
  decodeSite [0x4d, 0x39, 0x9a, 0xf8, 0x00, 0x00, 0x00] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins112 (f : Ready base target 112 s) :
    fetch base s = some ⟨.jcc .ne 57, 2⟩ :=
  decodeSite [0x75, 0x39] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins114 (f : Ready base target 114 s) :
    fetch base s = some ⟨.mov .q (.reg .r11) (.mem {base := some .rdi, disp := 24}), 4⟩ :=
  decodeSite [0x4c, 0x8b, 0x5f, 0x18] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins118 (f : Ready base target 118 s) :
    fetch base s = some ⟨.bin .cmp .q (.mem {base := some .r10, disp := 256}) (.reg .r11), 7⟩ :=
  decodeSite [0x4d, 0x39, 0x9a, 0x00, 0x01, 0x00, 0x00] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins125 (f : Ready base target 125 s) :
    fetch base s = some ⟨.jcc .ne 44, 2⟩ :=
  decodeSite [0x75, 0x2c] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins127 (f : Ready base target 127 s) :
    fetch base s = some ⟨.mov .q (.reg .r11) (.mem {base := some .rdx}), 3⟩ :=
  decodeSite [0x4c, 0x8b, 0x1a] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins130 (f : Ready base target 130 s) :
    fetch base s = some ⟨.bin .cmp .q (.mem {base := some .r10, disp := 40}) (.reg .r11), 4⟩ :=
  decodeSite [0x4d, 0x39, 0x5a, 0x28] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins134 (f : Ready base target 134 s) :
    fetch base s = some ⟨.jcc .ne 35, 2⟩ :=
  decodeSite [0x75, 0x23] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins136 (f : Ready base target 136 s) :
    fetch base s = some ⟨.mov .q (.reg .r11) (.mem {base := some .rdx, disp := 8}), 4⟩ :=
  decodeSite [0x4c, 0x8b, 0x5a, 0x08] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins140 (f : Ready base target 140 s) :
    fetch base s = some ⟨.bin .cmp .q (.mem {base := some .r10, disp := 48}) (.reg .r11), 4⟩ :=
  decodeSite [0x4d, 0x39, 0x5a, 0x30] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins144 (f : Ready base target 144 s) :
    fetch base s = some ⟨.jcc .ne 25, 2⟩ :=
  decodeSite [0x75, 0x19] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins146 (f : Ready base target 146 s) :
    fetch base s = some ⟨.mov .q (.reg .r11) (.mem {base := some .rdx, disp := 16}), 4⟩ :=
  decodeSite [0x4c, 0x8b, 0x5a, 0x10] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins150 (f : Ready base target 150 s) :
    fetch base s = some ⟨.bin .cmp .q (.mem {base := some .r10, disp := 56}) (.reg .r11), 4⟩ :=
  decodeSite [0x4d, 0x39, 0x5a, 0x38] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins154 (f : Ready base target 154 s) :
    fetch base s = some ⟨.jcc .ne 15, 2⟩ :=
  decodeSite [0x75, 0x0f] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins156 (f : Ready base target 156 s) :
    fetch base s = some ⟨.mov .q (.reg .r11) (.mem {base := some .rdx, disp := 24}), 4⟩ :=
  decodeSite [0x4c, 0x8b, 0x5a, 0x18] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins160 (f : Ready base target 160 s) :
    fetch base s = some ⟨.bin .cmp .q (.mem {base := some .r10, disp := 64}) (.reg .r11), 4⟩ :=
  decodeSite [0x4d, 0x39, 0x5a, 0x40] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins164 (f : Ready base target 164 s) :
    fetch base s = some ⟨.jcc .ne 5, 2⟩ :=
  decodeSite [0x75, 0x05] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins166 (f : Ready base target 166 s) :
    fetch base s = some ⟨.bin .sub .q (.reg .r10) (.reg .rcx), 3⟩ :=
  decodeSite [0x49, 0x29, 0xca] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins169 (f : Ready base target 169 s) :
    fetch base s = some ⟨.jmp (.rel 24), 2⟩ :=
  decodeSite [0xeb, 0x18] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins171 (f : Ready base target 171 s) :
    fetch base s = some ⟨.bin .add .q (.reg .r10) (.imm 2520), 7⟩ :=
  decodeSite [0x49, 0x81, 0xc2, 0xd8, 0x09, 0x00, 0x00] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins178 (f : Ready base target 178 s) :
    fetch base s = some ⟨.un .dec .q (.reg .r8), 3⟩ :=
  decodeSite [0x49, 0xff, 0xc8] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins181 (f : Ready base target 181 s) :
    fetch base s = some ⟨.jmp (.rel (-143)), 5⟩ :=
  decodeSite [0xe9, 0x71, 0xff, 0xff, 0xff] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins186 (f : Ready base target 186 s) :
    fetch base s = some ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ :=
  decodeSite [0xb8, 0x01, 0x00, 0x00, 0x00] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins191 (f : Ready base target 191 s) :
    fetch base s = some ⟨.ret, 1⟩ :=
  decodeSite [0xc3] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins192 (f : Ready base target 192 s) :
    fetch base s = some ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩ :=
  decodeSite [0x45, 0x31, 0xd2] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins195 (f : Ready base target 195 s) :
    fetch base s = some ⟨.mov .q (.mem {base := some .r9}) (.reg .r10), 3⟩ :=
  decodeSite [0x4d, 0x89, 0x11] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins198 (f : Ready base target 198 s) :
    fetch base s = some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ :=
  decodeSite [0x31, 0xc0] (by decide) (by decide) rfl (by decide +kernel) f

theorem ins200 (f : Ready base target 200 s) :
    fetch base s = some ⟨.ret, 1⟩ :=
  decodeSite [0xc3] (by decide) (by decide) rfl (by decide +kernel) f

theorem conditional (s : Cpu) (cc : Cc) (disp : Word) (len : Nat)
    (live : s.ms = none) (target : canonical (s.rip + BitVec.ofNat 64 len + disp) = true) :
    step ⟨.jcc cc disp, len⟩ s =
      s.setRip (if cc.eval s.flags then s.rip + BitVec.ofNat 64 len + disp else s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, target]
  split <;> simp [Cpu.setRip, live]


theorem branch {off after dest width : Nat} {cc : Cc} {delta : Word}
    (h : Ready base target off s) (hd : dest < 201) (ho : off < 201)
    (decode : fetch base s = some ⟨.jcc cc delta,width⟩)
    (fall : off+width = after)
    (jump : BitVec.ofNat 64 after + delta = BitVec.ofNat 64 dest) :
    let nxt := if cc.eval s.flags then dest else after
    let t := s.setRip (base + BitVec.ofNat 64 nxt)
    Prefix base target s (emit base [(off,width)] []) t ∧ Ready base target nxt t := by
  have pc : s.rip + BitVec.ofNat 64 width = base + BitVec.ofNat 64 after := by
    rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add,fall]
  have addr : s.rip + BitVec.ofNat 64 width + delta = base + BitVec.ofNat 64 dest := by
    rw [pc,BitVec.add_assoc,jump]
  refine ⟨one h ho decode rfl ?_,h.next rfl rfl rfl⟩
  rw [conditional _ _ _ _ h.running (by rw [addr]; exact h.code _ hd),addr,pc]
  split <;> rfl

end Quic.ConnFindODCID.X86_64
