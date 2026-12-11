import X86.Semantics
import Expected.QuicCidPutContract

namespace Quic.CidPut.X86_64
open X86 Contract
open Quic.Copy (address)

def image : List UInt8 :=
  [0x48, 0x8b, 0x0e, 0x48, 0x89, 0x0a, 0xb8, 0, 0, 0, 0,
    0x48, 0x89, 0x42, 0x08, 0x48, 0x89, 0x42, 0x10, 0x48, 0x89, 0x42, 0x18,
    0x48, 0x89, 0xfe, 0x48, 0x8d, 0x7a, 0x08, 0xf3, 0xa4, 0xc3]

def loadCount : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩
def storeCount : Instr := ⟨.mov .q (.mem {base := some .rdx}) (.reg .rcx), 3⟩
def clearStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 0), 5⟩
def clearWord (offset : Int) : Instr :=
  ⟨.mov .q (.mem {base := some .rdx, disp := offset}) (.reg .rax), 4⟩
def setSource : Instr := ⟨.mov .q (.reg .rsi) (.reg .rdi), 3⟩
def setDestination : Instr := ⟨.lea .q .rdi {base := some .rdx, disp := 8}, 4⟩
def moveByte : Instr := ⟨.repstrop .rep .movs .b, 2⟩
def leave : Instr := ⟨.ret, 1⟩

def decode : List UInt8 → Option Instr
  | [0x48, 0x8b, 0x0e] => some loadCount
  | [0x48, 0x89, 0x0a] => some storeCount
  | [0xb8, 0, 0, 0, 0] => some clearStatus
  | [0x48, 0x89, 0x42, 0x08] => some (clearWord 8)
  | [0x48, 0x89, 0x42, 0x10] => some (clearWord 16)
  | [0x48, 0x89, 0x42, 0x18] => some (clearWord 24)
  | [0x48, 0x89, 0xfe] => some setSource
  | [0x48, 0x8d, 0x7a, 0x08] => some setDestination
  | [0xf3, 0xa4] => some moveByte
  | [0xc3] => some leave
  | _ => none

def HasImage (entry : Val) (memory : Mem) : Prop :=
  ∀ i, i < image.length → memory.read (address entry i) = image[i]!.toBitVec

/-- At these sealed instruction boundaries, decoding uses precisely the bytes
    at the current RIP. The selected window is the fixed x86 decoder subset. -/
def widthAt : Nat → Nat
  | 0 | 3 | 23 => 3
  | 6 => 5
  | 11 | 15 | 19 | 26 => 4
  | 30 => 2
  | 32 => 1
  | _ => 0

def fetch (entry : Val) (s : Cpu) : Option Instr :=
  let width := widthAt (s.rip - entry).toNat
  decode ((List.range width).map (fun i => UInt8.ofBitVec (s.mem.read (address s.rip i))))

def observation (i : Instr) (s : Cpu) : Access :=
  match i.op with
  | .mov .q (.reg _) (.mem ea) =>
    ⟨s.rip, i.len, some (ea.addr s (address s.rip i.len), 8), none⟩
  | .mov .q (.mem ea) (.reg _) =>
    ⟨s.rip, i.len, none, some (ea.addr s (address s.rip i.len), 8)⟩
  | .repstrop .rep .movs .b =>
    if s.regs.rcx = 0 then ⟨s.rip, i.len, none, none⟩
    else ⟨s.rip, i.len, some (s.regs.rsi, 1), some (s.regs.rdi, 1)⟩
  | .ret => ⟨s.rip, i.len, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, i.len, none, none⟩

inductive Executes (entry : Val) : List Access → Cpu → Cpu → Prop where
  | stop (s : Cpu) : Executes entry [] s s
  | next {events : List Access} {s t : Cpu} {i : Instr}
      (live : s.ms = none) (loaded : fetch entry s = some i)
      (tail : Executes entry events (step i s) t) :
      Executes entry (observation i s :: events) s t

end Quic.CidPut.X86_64
