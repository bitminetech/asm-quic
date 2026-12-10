import Models.QuicGet24X86_64

namespace Quic.Get24.X86_64

open X86

/-- Instruction address, optional data read and optional data write. -/
abbrev TraceEvent := Val × Option (Val × Nat) × Option (Val × Nat)

def observe (i : Instr) (s : Cpu) : TraceEvent :=
  let next := s.rip + BitVec.ofNat 64 i.len
  (s.rip,
    match i.op with
    | .movx _ _ width _ (.mem ea) => some (ea.addr s next, width.bytes)
    | .ret => some (s.regs.rsp, 8)
    | _ => none,
    match i.op with
    | .mov width (.mem ea) _ => some (ea.addr s next, width.bytes)
    | _ => none)

def modeledTrace (s : Cpu) : List TraceEvent :=
  (List.range 10).map (fun n => observe instructions[n]! (executePrefix n s))

def expectedTrace (base input output stack : Val) : List TraceEvent :=
  [(base, some (input, 1), none), (base + 3, none, none),
   (base + 6, some (input + 1, 1), none), (base + 10, none, none),
   (base + 13, none, none), (base + 15, some (input + 2, 1), none),
   (base + 19, none, none), (base + 21, none, some (output, 8)),
   (base + 24, none, none), (base + 26, some (stack, 8), none)]

end Quic.Get24.X86_64
