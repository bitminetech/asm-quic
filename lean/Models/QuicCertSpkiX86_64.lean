import X86.Semantics
import Expected.QuicCertSpkiBaseline

namespace Quic.CertSpki.X86_64
open X86
open Quic.Baseline (Address)

/-- Decoder table for the encodings reached from the local entry. -/
def encodings : List (List UInt8 × Instr) :=
  [([0x48,0x8b,0x0e], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x83,0xf9,0x59], ⟨.bin .cmp .q (.reg .rcx) (.imm 89), 4⟩),
   ([0x75,0x3c], ⟨.jcc .ne 60, 2⟩),
   ([0x49,0xb8,0x30,0x13,0x06,0x07,0x2a,0x86,0x48,0xce], ⟨.mov .q (.reg .r8) (.imm 0xce48862a07061330), 10⟩),
   ([0x4c,0x39,0x07], ⟨.bin .cmp .q (.mem {base := some .rdi}) (.reg .r8), 3⟩),
   ([0x75,0x4e], ⟨.jcc .ne 78, 2⟩),
   ([0x49,0xb8,0x3d,0x02,0x01,0x06,0x08,0x2a,0x86,0x48], ⟨.mov .q (.reg .r8) (.imm 0x48862a080601023d), 10⟩),
   ([0x4c,0x39,0x47,0x08], ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 8}) (.reg .r8), 4⟩),
   ([0x75,0x3e], ⟨.jcc .ne 62, 2⟩),
   ([0x49,0xb8,0xce,0x3d,0x03,0x01,0x07,0x03,0x42,0x00], ⟨.mov .q (.reg .r8) (.imm 0x42030701033dce), 10⟩),
   ([0x4c,0x39,0x47,0x10], ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 16}) (.reg .r8), 4⟩),
   ([0x75,0x2e], ⟨.jcc .ne 46, 2⟩),
   ([0x80,0x7f,0x18,0x04], ⟨.bin .cmp .b (.mem {base := some .rdi, disp := 24}) (.imm 4), 4⟩),
   ([0x75,0x28], ⟨.jcc .ne 40, 2⟩),
   ([0xb8,0x01,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   ([0xeb,0x21], ⟨.jmp (.rel 33), 2⟩),
   ([0x48,0x83,0xf9,0x2a], ⟨.bin .cmp .q (.reg .rcx) (.imm 42), 4⟩),
   ([0x75,0x1b], ⟨.jcc .ne 27, 2⟩),
   ([0x49,0xb8,0x30,0x05,0x06,0x03,0x2b,0x65,0x70,0x03], ⟨.mov .q (.reg .r8) (.imm 0x370652b03060530), 10⟩),
   ([0x4c,0x39,0x07], ⟨.bin .cmp .q (.mem {base := some .rdi}) (.reg .r8), 3⟩),
   ([0x75,0x0c], ⟨.jcc .ne 12, 2⟩),
   ([0x66,0x83,0x7f,0x08,0x21], ⟨.bin .cmp .w (.mem {base := some .rdi, disp := 8}) (.imm 33), 5⟩),
   ([0x75,0x05], ⟨.jcc .ne 5, 2⟩),
   ([0xb8,0x02,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 2), 5⟩),
   ([0x48,0x89,0x02], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := encodings.flatMap Prod.fst

def offsets : List Nat := [0, 3, 5, 9, 11, 21, 24, 26, 36, 40, 42, 52, 56, 58, 62, 64, 69, 71, 75, 77, 87, 90, 92, 97, 99, 104, 107, 109]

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
  | .bin .cmp size (.mem ea) _ => ⟨s.rip, some (ea.addr s next, size.bytes), none⟩
  | .mov .q (.reg _) (.mem ea) => ⟨s.rip, some (ea.addr s next, 8), none⟩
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

end Quic.CertSpki.X86_64
