import Models.QuicOnAckPortableLinks
import X86.Semantics

namespace Quic.OnAck.X86_64

open X86

def image : List UInt8 := Linked.Portable.x86_64Image.bytes.toList

def memoryImage (base : Val) (memory : Mem) : List UInt8 :=
  (List.range image.length).map (fun i => UInt8.ofBitVec (memory.read (base + BitVec.ofNat 64 i)))

/-- Decode the exact instruction forms in the argument-loading block. -/
def decode : List UInt8 → Option Instr
  | 0x49 :: 0x89 :: 0xff :: _ => some ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩
  | 0x48 :: 0x8b :: 0x1e :: _ => some ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩
  | 0x4c :: 0x01 :: 0xfb :: _ => some ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩
  | 0x48 :: 0x8b :: 0x6e :: 0x08 :: _ =>
    some ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi, disp := 8}), 4⟩
  | 0x49 :: 0x89 :: 0xd4 :: _ => some ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩
  | 0x4c :: 0x8b :: 0x6e :: 0x10 :: _ =>
    some ⟨.mov .q (.reg .r13) (.mem {base := some .rsi, disp := 16}), 4⟩
  | 0x48 :: 0x8b :: 0x4e :: 0x18 :: _ =>
    some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 24}), 4⟩
  | _ => none

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop ((s.rip - base).toNat))

abbrev Event := Val × Option (Val × Nat)

def observe (i : Instr) (s : Cpu) : Event :=
  (s.rip, match i.op with
    | .mov .q _ (.mem ea) => some (ea.addr s (s.rip + BitVec.ofNat 64 i.len), 8)
    | _ => none)

inductive Fetched (base : Val) : Cpu → List Event → Cpu → Prop where
  | done (s : Cpu) : Fetched base s [] s
  | next {s t : Cpu} {i : Instr} {events : List Event}
      (running : s.ms = none) (decoded : fetch base s = some i)
      (rest : Fetched base (step i s) events t) : Fetched base s (observe i s :: events) t

end Quic.OnAck.X86_64
