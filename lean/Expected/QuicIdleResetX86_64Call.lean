import Expected.QuicIdleResetX86_64Select

namespace Quic.IdleReset.X86_64

open X86
open Quic.PTOPeriodUncapped (Event)
open Quic.PTOPeriodUncapped.X86_64 (address)

def callWords (base : Word) (s : Cpu) (wait : Word) : List (Word × Word) :=
  let f := frameBase s
  [(f+32, wait), (f+40, 2), (f, continuation base)]

def callMemory (base : Word) (s : Cpu) (wait : Word) : Mem :=
  (callWords base s wait).foldl (fun m (a,v) => m.writeSize .q a v) (spilled s)

def callTrace (base : Word) (s : Cpu) (wait : Word) : List Event :=
  let f := frameBase s
  [plain base 82, plain base 85] ++ if wait = 0 then [] else
    [(address base 87, none, some (f+32, 8)), (address base 92, none, some (f+40, 8)),
      plain base 101, plain base 106, (address base 111, none, some (f, 8))]

def CallExpected : Prop :=
  ∀ base s t r w x wait, Entry base s r w x →
    t.rip = address base 82 → t.ms = none → t.mem = spilled s →
    t.regs.rsp = frameBase s+8 → t.regs.rdi = s.regs.rdi → t.regs.rax = wait →
    ∃ u, Fetched base t (callTrace base s wait) u ∧ u.ms = none ∧
      Quic.PTOPeriodUncapped.X86_64.nonvolatile u = Quic.PTOPeriodUncapped.X86_64.nonvolatile t ∧
      Quic.PTOPeriodUncapped.X86_64.ambient u = Quic.PTOPeriodUncapped.X86_64.ambient t ∧
      u.regs.rdi = s.regs.rdi ∧
      if wait = 0 then u.rip = address base 176 ∧ u.mem = spilled s ∧ u.regs.rsp = frameBase s+8
      else u.rip = ptoBase base ∧ u.mem = callMemory base s wait ∧
        u.regs.rsp = frameBase s ∧ u.regs.rsi = frameBase s+40 ∧ u.regs.rdx = frameBase s+48

end Quic.IdleReset.X86_64
