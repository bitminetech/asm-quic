import X86.Semantics
import Expected.QuicCertAlgBaseline

namespace Quic.CertAlg.X86_64
open X86
open Quic.Baseline (Address)

/-- Decoder table for the encodings reached from the local entry. -/
def encodings : List (List UInt8 × Instr) :=
  [([0x48, 0x8b, 0x0e], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48, 0x83, 0xf9, 0x0a], ⟨.bin .cmp .q (.reg .rcx) (.imm 10), 4⟩),
   ([0x75, 0x1e], ⟨.jcc .ne 30, 2⟩),
   ([0x49, 0xb8, 0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04], ⟨.mov .q (.reg .r8) (.imm 0x043dce48862a0806), 10⟩),
   ([0x4c, 0x39, 0x07], ⟨.bin .cmp .q (.mem {base := some .rdi}) (.reg .r8), 3⟩),
   ([0x75, 0x28], ⟨.jcc .ne 40, 2⟩),
   ([0x66, 0x81, 0x7f, 0x08, 0x03, 0x02], ⟨.bin .cmp .w (.mem {base := some .rdi, disp := 8}) (.imm 0x0203), 6⟩),
   ([0x75, 0x20], ⟨.jcc .ne 32, 2⟩),
   ([0xb8, 0x01, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   ([0xeb, 0x19], ⟨.jmp (.rel 25), 2⟩),
   ([0x48, 0x83, 0xf9, 0x05], ⟨.bin .cmp .q (.reg .rcx) (.imm 5), 4⟩),
   ([0x75, 0x13], ⟨.jcc .ne 19, 2⟩),
   ([0x81, 0x3f, 0x06, 0x03, 0x2b, 0x65], ⟨.bin .cmp .d (.mem {base := some .rdi}) (.imm 0x652b0306), 6⟩),
   ([0x75, 0x0b], ⟨.jcc .ne 11, 2⟩),
   ([0x80, 0x7f, 0x04, 0x70], ⟨.bin .cmp .b (.mem {base := some .rdi, disp := 4}) (.imm 0x70), 4⟩),
   ([0x75, 0x05], ⟨.jcc .ne 5, 2⟩),
   ([0xb8, 0x02, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 2), 5⟩),
   ([0x48, 0x89, 0x02], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := encodings.flatMap Prod.fst

def offsets : List Nat := [0, 3, 5, 9, 11, 21, 24, 26, 32, 34, 39, 41, 45, 47, 53, 55, 59, 61, 66, 69, 71]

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

end Quic.CertAlg.X86_64
