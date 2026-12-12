import X86.Semantics
import Expected.QuicDerTakeBaseline

namespace Quic.DerTake.X86_64
open X86
open Quic.Baseline (Address)

/-- Decoder table for the encodings reached from the local entry. -/
def encodings : List (List UInt8 × Instr) :=
  [([0x49, 0x89, 0xcb], ⟨.mov .q (.reg .r11) (.reg .rcx), 3⟩),
   ([0x48, 0x8b, 0x0a], ⟨.mov .q (.reg .rcx) (.mem { base := some .rdx }), 3⟩),
   ([0x4c, 0x89, 0xda], ⟨.mov .q (.reg .rdx) (.reg .r11), 3⟩),
   ([0x48, 0x83, 0xf9, 0x02], ⟨.bin .cmp .q (.reg .rcx) (.imm 2), 4⟩),
   ([0x0f, 0x82, 0x97, 0x00, 0x00, 0x00], ⟨.jcc .b 151, 6⟩),
   ([0x44, 0x0f, 0xb6, 0x07], ⟨.movx .zero .d .b .r8 (.mem { base := some .rdi }), 4⟩),
   ([0x45, 0x85, 0xc0], ⟨.bin .test .d (.reg .r8) (.reg .r8), 3⟩),
   ([0x0f, 0x84, 0x8a, 0x00, 0x00, 0x00], ⟨.jcc .e 138, 6⟩),
   ([0x44, 0x89, 0xc0], ⟨.mov .d (.reg .rax) (.reg .r8), 3⟩),
   ([0x83, 0xe0, 0x1f], ⟨.bin .and .d (.reg .rax) (.imm 31), 3⟩),
   ([0x83, 0xf8, 0x1f], ⟨.bin .cmp .d (.reg .rax) (.imm 31), 3⟩),
   ([0x74, 0x7f], ⟨.jcc .e 127, 2⟩),
   ([0x4c, 0x3b, 0x06], ⟨.bin .cmp .q (.reg .r8) (.mem { base := some .rsi }), 3⟩),
   ([0x75, 0x7a], ⟨.jcc .ne 122, 2⟩),
   ([0x44, 0x0f, 0xb6, 0x4f, 0x01], ⟨.movx .zero .d .b .r9 (.mem { base := some .rdi, disp := 1 }), 5⟩),
   ([0x41, 0xba, 0x02, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .r10) (.imm 2), 6⟩),
   ([0x41, 0x81, 0xf9, 0x80, 0x00, 0x00, 0x00], ⟨.bin .cmp .d (.reg .r9) (.imm 128), 7⟩),
   ([0x72, 0x4f], ⟨.jcc .b 79, 2⟩),
   ([0x41, 0x81, 0xf9, 0x81, 0x00, 0x00, 0x00], ⟨.bin .cmp .d (.reg .r9) (.imm 129), 7⟩),
   ([0x74, 0x2c], ⟨.jcc .e 44, 2⟩),
   ([0x41, 0x81, 0xf9, 0x82, 0x00, 0x00, 0x00], ⟨.bin .cmp .d (.reg .r9) (.imm 130), 7⟩),
   ([0x75, 0x54], ⟨.jcc .ne 84, 2⟩),
   ([0x48, 0x83, 0xf9, 0x04], ⟨.bin .cmp .q (.reg .rcx) (.imm 4), 4⟩),
   ([0x72, 0x4e], ⟨.jcc .b 78, 2⟩),
   ([0x44, 0x0f, 0xb6, 0x4f, 0x02], ⟨.movx .zero .d .b .r9 (.mem { base := some .rdi, disp := 2 }), 5⟩),
   ([0x45, 0x85, 0xc9], ⟨.bin .test .d (.reg .r9) (.reg .r9), 3⟩),
   ([0x74, 0x44], ⟨.jcc .e 68, 2⟩),
   ([0x41, 0xc1, 0xe1, 0x08], ⟨.shift .shl .d (.reg .r9) (.imm8 8), 4⟩),
   ([0x0f, 0xb6, 0x47, 0x03], ⟨.movx .zero .d .b .rax (.mem { base := some .rdi, disp := 3 }), 4⟩),
   ([0x41, 0x09, 0xc1], ⟨.bin .or .d (.reg .r9) (.reg .rax), 3⟩),
   ([0x41, 0xba, 0x04, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .r10) (.imm 4), 6⟩),
   ([0xeb, 0x1a], ⟨.jmp (.rel 26), 2⟩),
   ([0x48, 0x83, 0xf9, 0x03], ⟨.bin .cmp .q (.reg .rcx) (.imm 3), 4⟩),
   ([0x72, 0x2b], ⟨.jcc .b 43, 2⟩),
   ([0x44, 0x0f, 0xb6, 0x4f, 0x02], ⟨.movx .zero .d .b .r9 (.mem { base := some .rdi, disp := 2 }), 5⟩),
   ([0x41, 0x81, 0xf9, 0x80, 0x00, 0x00, 0x00], ⟨.bin .cmp .d (.reg .r9) (.imm 128), 7⟩),
   ([0x72, 0x1d], ⟨.jcc .b 29, 2⟩),
   ([0x41, 0xba, 0x03, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .r10) (.imm 3), 6⟩),
   ([0x4f, 0x8d, 0x1c, 0x0a], ⟨.lea .q .r11 { base := some .r10, index := some .r9 }, 4⟩),
   ([0x49, 0x39, 0xcb], ⟨.bin .cmp .q (.reg .r11) (.reg .rcx), 3⟩),
   ([0x77, 0x0e], ⟨.jcc .a 14, 2⟩),
   ([0x4c, 0x89, 0x02], ⟨.mov .q (.mem { base := some .rdx }) (.reg .r8), 3⟩),
   ([0x4c, 0x89, 0x52, 0x08], ⟨.mov .q (.mem { base := some .rdx, disp := 8 }) (.reg .r10), 4⟩),
   ([0x4c, 0x89, 0x5a, 0x10], ⟨.mov .q (.mem { base := some .rdx, disp := 16 }) (.reg .r11), 4⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩),
   ([0xb8, 0x02, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 2), 5⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := encodings.flatMap Prod.fst

def offsets : List Nat := [0, 3, 6, 9, 13, 19, 23, 26, 32, 35, 38, 41, 43, 46, 48, 53, 59, 66, 68, 75, 77, 84, 86, 90, 92, 97, 100, 102, 106, 110, 113, 119, 121, 125, 127, 132, 139, 141, 147, 151, 154, 156, 159, 163, 167, 169, 170, 175]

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

end Quic.DerTake.X86_64
