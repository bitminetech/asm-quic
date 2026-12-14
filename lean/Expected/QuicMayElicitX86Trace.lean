import Expected.QuicMayElicitResources
import Expected.QuicMayElicitX86Execution

namespace Quic.MayElicit.X86Frame

open X86 Quic.Put24.Contract Resources

/-- Evaluate operands on the pre-step CPU, including the implicit stack
operands of the near call and return. LEA has no data access. -/
def observeGate (s : Cpu) (i : Instr) : List Event :=
  let next := s.rip + BitVec.ofNat 64 i.len
  ⟨.fetch, s.rip, i.len⟩ :: match i.op with
    | .mov sz (.mem ea) _ => [⟨.write, ea.addr s next, sz.bytes⟩]
    | .mov sz _ (.mem ea) | .bin _ sz _ (.mem ea) | .bin _ sz (.mem ea) _ =>
        [⟨.read, ea.addr s next, sz.bytes⟩]
    | .call _ => [⟨.write, s.regs.rsp - 8, 8⟩]
    | .ret => [⟨.read, s.regs.rsp, 8⟩]
    | _ => []

def sample (run : Cpu → Nat → Option Cpu) (decodeAt : Cpu → Option Instr) (s : Cpu)
    (n : Nat) : Option (List Event) := do
  let t ← run s n
  let i ← decodeAt t
  return observeGate t i

def block (run : Cpu → Nat → Option Cpu) (decodeAt : Cpu → Option Instr) (s : Cpu) (n : Nat) :=
  (List.range n).map (sample run decodeAt s)

def addresses (base low conn packet space needs output ring ret : Val) : Key :=
  ⟨fun
    | .gate => base
    | .stack => low
    | .conn => conn
    | .packet => packet
    | .space => space
    | .needs => needs
    | .output => output
    | .ring => ring,
    ret⟩

def gateKey (s : Cpu) (base ring : Val) :=
  addresses base (link s) s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rcx s.regs.r8 ring
    (s.mem.readSize .q s.regs.rsp)

def expectedBlock (key : Key) (rows : List Row) : List (Option (List Event)) :=
  rows.map fun row => some ((row.spans .linuxX86 .gate).map (Span.event key))

end Quic.MayElicit.X86Frame
