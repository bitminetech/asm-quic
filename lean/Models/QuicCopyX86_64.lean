import X86.Semantics
import Reference.QuicCopy

namespace Quic.Copy.X86_64
open X86

def image : List UInt8 := [0x48, 0x8b, 0x0a, 0xf3, 0xa4, 0xb8, 0, 0, 0, 0, 0xc3]

def loadCount : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdx}), 3⟩
def moveByte : Instr := ⟨.repstrop .rep .movs .b, 2⟩
def setStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 0), 5⟩
def leave : Instr := ⟨.ret, 1⟩

def decode : List UInt8 → Option Instr
  | [0x48, 0x8b, 0x0a] => some loadCount
  | [0xf3, 0xa4] => some moveByte
  | [0xb8, 0, 0, 0, 0] => some setStatus
  | [0xc3] => some leave
  | _ => none

def HasImage (entry : Address) (memory : Mem) : Prop :=
  ∀ i, i < image.length → memory.read (address entry i) = image[i]!.toBitVec

/-- At these sealed instruction boundaries, decoding uses precisely the bytes
    at the current RIP. The selected window is the fixed x86 decoder subset. -/
def widthAt : Nat → Nat
  | 0 => 3
  | 3 => 2
  | 5 => 5
  | 10 => 1
  | _ => 0

def fetch (entry : Address) (s : Cpu) : Option Instr :=
  let width := widthAt (s.rip - entry).toNat
  decode ((List.range width).map (fun i => UInt8.ofBitVec (s.mem.read (address s.rip i))))

structure Access where
  address : Address
  bytes : Nat
  deriving Repr, DecidableEq

structure Event where
  fetch : Access
  read : Option Access := none
  write : Option Access := none
  deriving Repr, DecidableEq

def observation (i : Instr) (s : Cpu) : Event :=
  let instruction : Access := ⟨s.rip, i.len⟩
  match i.op with
  | .mov .q (.reg .rcx) (.mem ea) =>
      ⟨instruction, some ⟨ea.addr s (address s.rip i.len), 8⟩, none⟩
  | .repstrop .rep .movs .b =>
      if s.regs.rcx = 0 then ⟨instruction, none, none⟩
      else ⟨instruction, some ⟨s.regs.rsi, 1⟩, some ⟨s.regs.rdi, 1⟩⟩
  | .ret => ⟨instruction, some ⟨s.regs.rsp, 8⟩, none⟩
  | _ => ⟨instruction, none, none⟩

inductive Executes (entry : Address) : List Event → Cpu → Cpu → Prop where
  | stop (s : Cpu) : Executes entry [] s s
  | next {events : List Event} {s t : Cpu} {i : Instr}
      (live : s.ms = none) (loaded : fetch entry s = some i)
      (tail : Executes entry events (step i s) t) :
      Executes entry (observation i s :: events) s t

end Quic.Copy.X86_64
