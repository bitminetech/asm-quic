import X86.Semantics
import Expected.QuicLowSBaseline

namespace Quic.LowS.X86_64
open X86
open Quic.Baseline (Address)

/-- Decoder table for the encodings reached from the local entry. -/
def encodings : List (List UInt8 × Instr) :=
  [([0x48, 0x8b, 0x07], ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩),
   ([0x48, 0x8b, 0x4f, 0x08], ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, disp := 0x8 }), 4⟩),
   ([0x48, 0x8b, 0x57, 0x10], ⟨.mov .q (.reg .rdx) (.mem { base := some .rdi, disp := 0x10 }), 4⟩),
   ([0x48, 0x8b, 0x77, 0x18], ⟨.mov .q (.reg .rsi) (.mem { base := some .rdi, disp := 0x18 }), 4⟩),
   ([0x48, 0x0f, 0xc8], ⟨.bswap .q .rax, 3⟩),
   ([0x48, 0x0f, 0xc9], ⟨.bswap .q .rcx, 3⟩),
   ([0x48, 0x0f, 0xca], ⟨.bswap .q .rdx, 3⟩),
   ([0x48, 0x0f, 0xce], ⟨.bswap .q .rsi, 3⟩),
   ([0x49, 0x89, 0xc0], ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩),
   ([0x49, 0x09, 0xc8], ⟨.bin .or .q (.reg .r8) (.reg .rcx), 3⟩),
   ([0x49, 0x09, 0xd0], ⟨.bin .or .q (.reg .r8) (.reg .rdx), 3⟩),
   ([0x49, 0x09, 0xf0], ⟨.bin .or .q (.reg .r8) (.reg .rsi), 3⟩),
   ([0x0f, 0x84, 0x93, 0x00, 0x00, 0x00], ⟨.jcc .e 147, 6⟩),
   ([0x49, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f], ⟨.mov .q (.reg .r8) (.imm 0x7fffffffffffffff), 10⟩),
   ([0x4c, 0x39, 0xc0], ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩),
   ([0x77, 0x28], ⟨.jcc .a 40, 2⟩),
   ([0x72, 0x7f], ⟨.jcc .b 127, 2⟩),
   ([0x48, 0x83, 0xf9, 0xff], ⟨.bin .cmp .q (.reg .rcx) (.imm 0xffffffffffffffff), 4⟩),
   ([0x72, 0x79], ⟨.jcc .b 121, 2⟩),
   ([0x49, 0xb8, 0x1d, 0x50, 0xa4, 0x57, 0x73, 0x6e, 0x57, 0x5d], ⟨.mov .q (.reg .r8) (.imm 0x5d576e7357a4501d), 10⟩),
   ([0x4c, 0x39, 0xc2], ⟨.bin .cmp .q (.reg .rdx) (.reg .r8), 3⟩),
   ([0x77, 0x11], ⟨.jcc .a 17, 2⟩),
   ([0x72, 0x68], ⟨.jcc .b 104, 2⟩),
   ([0x49, 0xb8, 0xa0, 0x20, 0x1b, 0x68, 0x46, 0x2f, 0xe9, 0xdf], ⟨.mov .q (.reg .r8) (.imm 0xdfe92f46681b20a0), 10⟩),
   ([0x4c, 0x39, 0xc6], ⟨.bin .cmp .q (.reg .rsi) (.reg .r8), 3⟩),
   ([0x76, 0x59], ⟨.jcc .be 89, 2⟩),
   ([0x49, 0xb8, 0x41, 0x41, 0x36, 0xd0, 0x8c, 0x5e, 0xd2, 0xbf], ⟨.mov .q (.reg .r8) (.imm 0xbfd25e8cd0364141), 10⟩),
   ([0x49, 0xb9, 0x3b, 0xa0, 0x48, 0xaf, 0xe6, 0xdc, 0xae, 0xba], ⟨.mov .q (.reg .r9) (.imm 0xbaaedce6af48a03b), 10⟩),
   ([0x49, 0xc7, 0xc2, 0xfe, 0xff, 0xff, 0xff], ⟨.mov .q (.reg .r10) (.imm 0xfffffffffffffffe), 7⟩),
   ([0x49, 0xc7, 0xc3, 0xff, 0xff, 0xff, 0xff], ⟨.mov .q (.reg .r11) (.imm 0xffffffffffffffff), 7⟩),
   ([0x49, 0x29, 0xf0], ⟨.bin .sub .q (.reg .r8) (.reg .rsi), 3⟩),
   ([0x49, 0x19, 0xd1], ⟨.bin .sbb .q (.reg .r9) (.reg .rdx), 3⟩),
   ([0x49, 0x19, 0xca], ⟨.bin .sbb .q (.reg .r10) (.reg .rcx), 3⟩),
   ([0x49, 0x19, 0xc3], ⟨.bin .sbb .q (.reg .r11) (.reg .rax), 3⟩),
   ([0x72, 0x2c], ⟨.jcc .b 44, 2⟩),
   ([0x4c, 0x89, 0xd8], ⟨.mov .q (.reg .rax) (.reg .r11), 3⟩),
   ([0x4c, 0x09, 0xd0], ⟨.bin .or .q (.reg .rax) (.reg .r10), 3⟩),
   ([0x4c, 0x09, 0xc8], ⟨.bin .or .q (.reg .rax) (.reg .r9), 3⟩),
   ([0x4c, 0x09, 0xc0], ⟨.bin .or .q (.reg .rax) (.reg .r8), 3⟩),
   ([0x74, 0x1e], ⟨.jcc .e 30, 2⟩),
   ([0x49, 0x0f, 0xcb], ⟨.bswap .q .r11, 3⟩),
   ([0x49, 0x0f, 0xca], ⟨.bswap .q .r10, 3⟩),
   ([0x49, 0x0f, 0xc9], ⟨.bswap .q .r9, 3⟩),
   ([0x49, 0x0f, 0xc8], ⟨.bswap .q .r8, 3⟩),
   ([0x4c, 0x89, 0x1f], ⟨.mov .q (.mem { base := some .rdi }) (.reg .r11), 3⟩),
   ([0x4c, 0x89, 0x57, 0x08], ⟨.mov .q (.mem { base := some .rdi, disp := 0x8 }) (.reg .r10), 4⟩),
   ([0x4c, 0x89, 0x4f, 0x10], ⟨.mov .q (.mem { base := some .rdi, disp := 0x10 }) (.reg .r9), 4⟩),
   ([0x4c, 0x89, 0x47, 0x18], ⟨.mov .q (.mem { base := some .rdi, disp := 0x18 }) (.reg .r8), 4⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩),
   ([0xb8, 0x02, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 0x2), 5⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := encodings.flatMap Prod.fst

def offsets : List Nat := [0, 3, 7, 11, 15, 18, 21, 24, 27, 30, 33, 36, 39, 45, 55, 58, 60, 62, 66, 68, 78, 81, 83, 85, 95, 98, 100, 110, 120, 127, 134, 137, 140, 143, 146, 148, 151, 154, 157, 160, 162, 165, 168, 171, 174, 177, 181, 185, 189, 191, 192, 197]

def ordinary (base : Address) : List Address := offsets.map (address base)

def decode (bytes : List UInt8) : Option Instr :=
  (encodings.find? (fun row => row.1 == bytes)).map Prod.snd

def width (offset : Nat) : Nat :=
  match offsets.idxOf offset with
  | i => ((encodings[i]?).map (fun row => row.1.length)).getD 0

def HasImage (base : Address) (m : Mem) : Prop :=
  ∀ i, i < image.length → m.read (address base i) = image[i]!.toBitVec

def fetch (base : Address) (s : Cpu) : Option Instr :=
  let bytes := width (s.rip - base).toNat
  decode ((List.range bytes).map (fun i => UInt8.ofBitVec (s.mem.read (address s.rip i))))

def observe (inst : Instr) (s : Cpu) : Access :=
  let next := address s.rip inst.len
  match inst.op with
  | .mov .q _ (.mem ea) | .bin .cmp .q _ (.mem ea) => ⟨s.rip, some (ea.addr s next, 8), none⟩
  | .movx .zero .d .b _ (.mem ea) => ⟨s.rip, some (ea.addr s next, 1), none⟩
  | .mov .q (.mem ea) (.reg _) => ⟨s.rip, none, some (ea.addr s next, 8)⟩
  | .ret => ⟨s.rip, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, none, none⟩

inductive Executes (base : Address) : List Access → Cpu → Cpu → Prop where
  | stop (s : Cpu) : Executes base [] s s
  | next {events : List Access} {s t : Cpu} {inst : Instr}
      (live : s.ms = none) (fetched : fetch base s = some inst)
      (tail : Executes base events (step inst s) t) :
      Executes base (observe inst s :: events) s t

def inst (i : Fin encodings.length) : Instr := encodings[i.val].2

end Quic.LowS.X86_64
