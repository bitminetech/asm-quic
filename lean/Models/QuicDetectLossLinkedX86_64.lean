import Models.QuicDetectLossX86_64
import Expected.QuicDetectLossLinkedArtifact

namespace Quic.DetectLoss.X86_64.Linked

open X86
open Expected (MachineEvent Word)

/-- The portable retirement request adds only these encodings to the
existing detector decoder. The other changed encodings are relocations. -/
def decode : List UInt8 → Option Instr
  | 0x0f :: 0x87 :: 0x8c :: 0x02 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .a 652, 6⟩
  | 0x0f :: 0x84 :: 0x48 :: 0x02 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .e 584, 6⟩
  | 0x0f :: 0x84 :: 0x82 :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .e 386, 6⟩
  | 0x0f :: 0x83 :: 0x47 :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .ae 327, 6⟩
  | 0xe8 :: 0x34 :: 0xee :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-4556)), 5⟩
  | 0xe8 :: 0x64 :: 0xf4 :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-2972)), 5⟩
  | 0x48 :: 0x89 :: 0xd9 :: _ => some ⟨.mov .q (.reg .rcx) (.reg .rbx), 3⟩
  | 0x4c :: 0x29 :: 0xf9 :: _ => some ⟨.bin .sub .q (.reg .rcx) (.reg .r15), 3⟩
  | 0x4c :: 0x29 :: 0xf8 :: _ => some ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩
  | 0x48 :: 0x89 :: 0x4c :: 0x24 :: 0x20 :: _ => some ⟨.mov .q (.mem { base := some .rsp, disp := 32 }) (.reg .rcx), 5⟩
  | 0x48 :: 0x89 :: 0x44 :: 0x24 :: 0x28 :: _ => some ⟨.mov .q (.mem { base := some .rsp, disp := 40 }) (.reg .rax), 5⟩
  | 0x4c :: 0x89 :: 0xff :: _ => some ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
  | 0x48 :: 0xc7 :: 0x44 :: 0x24 :: 0x30 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem { base := some .rsp, disp := 48 }) (.imm 0), 9⟩
  | 0xe8 :: 0xb9 :: 0xf4 :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-2887)), 5⟩
  | 0xe9 :: 0xa7 :: 0xfe :: 0xff :: 0xff :: _ => some ⟨.jmp (.rel (-345)), 5⟩
  | 0xe8 :: 0xa8 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.call (.rel 168), 5⟩
  | 0xe8 :: 0x63 :: 0x05 :: 0x00 :: 0x00 :: _ => some ⟨.call (.rel 1379), 5⟩
  | bytes => X86_64.decode bytes

def memoryImage (base : Word) (memory : Mem) : List UInt8 :=
  (List.range LinkedArtifact.x86Image.length).map
    fun i => UInt8.ofBitVec (memory.read (base + BitVec.ofNat 64 i))

def fetch (base : Word) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop (s.rip - base).toNat)

inductive Fetched (base : Word) : Cpu → List MachineEvent → Cpu → Prop where
  | done (s : Cpu) : Fetched base s [] s
  | next {s t : Cpu} {i : Instr} {tail : List MachineEvent}
      (running : s.ms = none)
      (instruction : fetch base s = some i)
      (rest : Fetched base (step i s) tail t) :
      Fetched base s (X86_64.observe s i ++ tail) t

end Quic.DetectLoss.X86_64.Linked
