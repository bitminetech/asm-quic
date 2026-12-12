import X86.Semantics
import Expected.QuicExtUnderstoodBaseline

namespace Quic.ExtUnderstood.X86_64
open X86
open Quic.Baseline (Address)

/-- Decoder table for the encodings reached from the local entry. -/
def encodings : List (List UInt8 × Instr) :=
  [([0x48, 0x83, 0x3e, 0x03], ⟨.bin .cmp .q (.mem {base := some .rsi}) (.imm 3), 4⟩),
   ([0x75, 0x31], ⟨.jcc .ne 49, 2⟩),
   ([0x80, 0x3f, 0x55], ⟨.bin .cmp .b (.mem {base := some .rdi}) (.imm 85), 3⟩),
   ([0x75, 0x2c], ⟨.jcc .ne 44, 2⟩),
   ([0x80, 0x7f, 0x01, 0x1d], ⟨.bin .cmp .b (.mem {base := some .rdi, disp := 1}) (.imm 29), 4⟩),
   ([0x75, 0x26], ⟨.jcc .ne 38, 2⟩),
   ([0x0f, 0xb6, 0x4f, 0x02], ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi, disp := 2}), 4⟩),
   ([0x83, 0xf9, 0x25], ⟨.bin .cmp .d (.reg .rcx) (.imm 37), 3⟩),
   ([0x77, 0x1d], ⟨.jcc .a 29, 2⟩),
   ([0xb8, 0x01, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   ([0x48, 0xd3, 0xe0], ⟨.shift .shl .q (.reg .rax) .cl, 3⟩),
   ([0x49, 0xb8, 0x00, 0xc0, 0x0a, 0x00, 0x28, 0x00, 0x00, 0x00], ⟨.mov .q (.reg .r8) (.imm 0x28000ac000), 10⟩),
   ([0x4c, 0x21, 0xc0], ⟨.bin .and .q (.reg .rax) (.reg .r8), 3⟩),
   ([0x0f, 0x95, 0xc0], ⟨.setcc .ne (.reg .rax), 3⟩),
   ([0x0f, 0xb6, 0xc0], ⟨.movx .zero .d .b .rax (.reg .rax), 3⟩),
   ([0xeb, 0x02], ⟨.jmp (.rel 2), 2⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48, 0x89, 0x02], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := encodings.flatMap Prod.fst

def offsets : List Nat := [0, 4, 6, 9, 11, 15, 17, 21, 24, 26, 31, 34, 44, 47, 50, 53, 55, 57, 60, 62]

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
  | .bin .cmp .b (.mem ea) _ => ⟨s.rip, some (ea.addr s next, 1), none⟩
  | .bin .cmp .q (.mem ea) _ => ⟨s.rip, some (ea.addr s next, 8), none⟩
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

end Quic.ExtUnderstood.X86_64
