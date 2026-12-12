import Expected.QuicIdleResetX86_64Ping

namespace Quic.IdleReset.X86_64

open X86
open Quic.PTOPeriodUncapped (Event)
open Quic.PTOPeriodUncapped.X86_64 (address nonvolatile ambient)

def writeDeadlines (mem : Mem) (conn idle ping : Word) : Mem :=
  (mem.writeSize .q (conn+idleOffset) idle).writeSize .q (conn+pingOffset) ping

def returnTrace (base conn clock keep stack : Word) (now ms : Word) : List Event :=
  [(address base 183, some (stack+8,8), none), (address base 187, none, some (conn+idleOffset,8)),
   (address base 194, some (stack+24,8), none), (address base 199, some (keep,8), none)] ++
  pingTrace base (stack+8) clock now ms ++
  [(address base 261, none, some (conn+pingOffset,8)), plain base 268, plain base 270,
    (address base 274, some (stack+64,8), none)]

def ReturnExpected : Prop :=
  ∀ base s initial r w x, Entry base initial r w x →
    s.rip = address base 183 → s.ms = none → s.regs.rsp = frameBase initial+8 →
    memoryImage base s.mem = byteImage →
    s.mem.readSize .q (frameBase initial+8) = initial.regs.rdi →
    s.mem.readSize .q (frameBase initial+16) = initial.regs.rsi →
    s.mem.readSize .q (frameBase initial+24) = initial.regs.rdx →
    s.mem.readSize .q initial.regs.rsi = (inputs initial).clockUs →
    s.mem.readSize .q initial.regs.rdx = (inputs initial).keepAliveMs →
    s.mem.readSize .q initial.regs.rsp = initial.mem.readSize .q initial.regs.rsp →
      ∃ t, Fetched base s (returnTrace base initial.regs.rdi initial.regs.rsi initial.regs.rdx
          (frameBase initial) (inputs initial).clockUs (inputs initial).keepAliveMs) t ∧
        t.mem = writeDeadlines s.mem initial.regs.rdi s.regs.rax
          (checkedPing (inputs initial).clockUs (inputs initial).keepAliveMs) ∧
        t.rip = initial.mem.readSize .q initial.regs.rsp ∧ t.regs.rsp = initial.regs.rsp+8 ∧
        t.regs.rax = 0 ∧ t.ms = none ∧ nonvolatile t = nonvolatile s ∧ ambient t = ambient s

end Quic.IdleReset.X86_64
