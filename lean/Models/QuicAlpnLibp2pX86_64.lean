import X86.Semantics
import Expected.QuicAlpnLibp2pBaseline

namespace Quic.AlpnLibp2p.X86_64
open X86
open Quic.Baseline (Address)

/-- Decoder table for the encodings reached from the local entry. -/
def encodings : List (List UInt8 × Instr) :=
  [([0x4c, 0x8b, 0x06], ⟨.mov .q (.reg .r8) (.mem { base := some .rsi }), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x49, 0x83, 0xf8, 0x04], ⟨.bin .cmp .q (.reg .r8) (.imm 4), 4⟩),
   ([0x72, 0x7d], ⟨.jcc .b 125, 2⟩),
   ([0x49, 0x81, 0xf8, 0xff, 0xff, 0x00, 0x00], ⟨.bin .cmp .q (.reg .r8) (.imm 65535), 7⟩),
   ([0x77, 0x74], ⟨.jcc .a 116, 2⟩),
   ([0x0f, 0xb6, 0x0f], ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi }), 3⟩),
   ([0x0f, 0xb6, 0x77, 0x01], ⟨.movx .zero .d .b .rsi (.mem { base := some .rdi, disp := 1 }), 4⟩),
   ([0xc1, 0xe1, 0x08], ⟨.shift .shl .d (.reg .rcx) (.imm8 8), 3⟩),
   ([0x09, 0xf1], ⟨.bin .or .d (.reg .rcx) (.reg .rsi), 2⟩),
   ([0x49, 0x83, 0xe8, 0x02], ⟨.bin .sub .q (.reg .r8) (.imm 2), 4⟩),
   ([0x4c, 0x39, 0xc1], ⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩),
   ([0x75, 0x5f], ⟨.jcc .ne 95, 2⟩),
   ([0x48, 0x83, 0xc7, 0x02], ⟨.bin .add .q (.reg .rdi) (.imm 2), 4⟩),
   ([0x0f, 0xb6, 0x0f], ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi }), 3⟩),
   ([0x85, 0xc9], ⟨.bin .test .d (.reg .rcx) (.reg .rcx), 2⟩),
   ([0x74, 0x54], ⟨.jcc .e 84, 2⟩),
   ([0x48, 0xff, 0xc7], ⟨.un .inc .q (.reg .rdi), 3⟩),
   ([0x49, 0xff, 0xc8], ⟨.un .dec .q (.reg .r8), 3⟩),
   ([0x49, 0x39, 0xc8], ⟨.bin .cmp .q (.reg .r8) (.reg .rcx), 3⟩),
   ([0x72, 0x49], ⟨.jcc .b 73, 2⟩),
   ([0x83, 0xf9, 0x06], ⟨.bin .cmp .d (.reg .rcx) (.imm 6), 3⟩),
   ([0x75, 0x3a], ⟨.jcc .ne 58, 2⟩),
   ([0x0f, 0xb6, 0x37], ⟨.movx .zero .d .b .rsi (.mem { base := some .rdi }), 3⟩),
   ([0x83, 0xfe, 0x6c], ⟨.bin .cmp .d (.reg .rsi) (.imm 108), 3⟩),
   ([0x75, 0x32], ⟨.jcc .ne 50, 2⟩),
   ([0x0f, 0xb6, 0x77, 0x01], ⟨.movx .zero .d .b .rsi (.mem { base := some .rdi, disp := 1 }), 4⟩),
   ([0x83, 0xfe, 0x69], ⟨.bin .cmp .d (.reg .rsi) (.imm 105), 3⟩),
   ([0x75, 0x29], ⟨.jcc .ne 41, 2⟩),
   ([0x0f, 0xb6, 0x77, 0x02], ⟨.movx .zero .d .b .rsi (.mem { base := some .rdi, disp := 2 }), 4⟩),
   ([0x83, 0xfe, 0x62], ⟨.bin .cmp .d (.reg .rsi) (.imm 98), 3⟩),
   ([0x75, 0x20], ⟨.jcc .ne 32, 2⟩),
   ([0x0f, 0xb6, 0x77, 0x03], ⟨.movx .zero .d .b .rsi (.mem { base := some .rdi, disp := 3 }), 4⟩),
   ([0x83, 0xfe, 0x70], ⟨.bin .cmp .d (.reg .rsi) (.imm 112), 3⟩),
   ([0x75, 0x17], ⟨.jcc .ne 23, 2⟩),
   ([0x0f, 0xb6, 0x77, 0x04], ⟨.movx .zero .d .b .rsi (.mem { base := some .rdi, disp := 4 }), 4⟩),
   ([0x83, 0xfe, 0x32], ⟨.bin .cmp .d (.reg .rsi) (.imm 50), 3⟩),
   ([0x75, 0x0e], ⟨.jcc .ne 14, 2⟩),
   ([0x0f, 0xb6, 0x77, 0x05], ⟨.movx .zero .d .b .rsi (.mem { base := some .rdi, disp := 5 }), 4⟩),
   ([0x83, 0xfe, 0x70], ⟨.bin .cmp .d (.reg .rsi) (.imm 112), 3⟩),
   ([0x75, 0x05], ⟨.jcc .ne 5, 2⟩),
   ([0xb8, 0x01, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   ([0x48, 0x01, 0xcf], ⟨.bin .add .q (.reg .rdi) (.reg .rcx), 3⟩),
   ([0x49, 0x29, 0xc8], ⟨.bin .sub .q (.reg .r8) (.reg .rcx), 3⟩),
   ([0x75, 0xa7], ⟨.jcc .ne (-89), 2⟩),
   ([0xeb, 0x02], ⟨.jmp (.rel 2), 2⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48, 0x89, 0x02], ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := encodings.flatMap Prod.fst

def offsets : List Nat :=
  [0, 3, 5, 9, 11, 18, 20, 23, 27, 30, 32, 36, 39, 41, 45, 48, 50, 52, 55, 58, 61, 63, 66, 68, 71, 74, 76, 80, 83, 85, 89, 92, 94, 98, 101, 103, 107, 110, 112, 116, 119, 121, 126, 129, 132, 134, 136, 138, 141, 143]

def site (base : Address) (i : Nat) : Address := address base offsets[i]!

def opAt (i : Nat) : Instr := (encodings[i]?.map Prod.snd).getD ⟨.ret, 1⟩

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
  | .mov .q _ (.mem ea) | .bin .cmp .q _ (.mem ea) => ⟨s.rip, inst.len, some (ea.addr s next, 8), none⟩
  | .movx .zero .d .b _ (.mem ea) => ⟨s.rip, inst.len, some (ea.addr s next, 1), none⟩
  | .mov .q (.mem ea) _ => ⟨s.rip, inst.len, none, some (ea.addr s next, 8)⟩
  | .ret => ⟨s.rip, inst.len, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, inst.len, none, none⟩

inductive Executes (base : Address) : List Access → Cpu → Cpu → Prop where
  | stop (s : Cpu) : Executes base [] s s
  | next {events : List Access} {s t : Cpu} {inst : Instr}
      (live : s.ms = none) (fetched : fetch base s = some inst)
      (tail : Executes base events (step inst s) t) :
      Executes base (observe inst s :: events) s t

def inst (i : Fin encodings.length) : Instr := encodings[i.val].2

end Quic.AlpnLibp2p.X86_64
