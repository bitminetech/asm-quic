import Expected.QuicCidIsX86_64
import Expected.QuicPut24Contract

namespace Quic.CidIs.X86_64

open X86 Quic.Put24.Contract
open Quic.Equal (Address address)

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

def OS.linkedEntries : OS → Address × Address
  | .linux => (0x23f5e0, 0x2397e0)
  | .windows => (0x140019cb0, 0x140013eb0)
  | .macos => (0x10000f460, 0x100009660)

def destination {os : OS} (load : Load os.profile) : Address :=
  os.linkedEntries.2 + load.slide

structure Admitted (os : OS) (load : Load os.profile) (s : Cpu) : Prop extends
    Entry load.actualEntry s where
  linked : load.linkedEntry = os.linkedEntries.1
  continuation : s.mem.readSize .q s.regs.rsp = load.actualCall + 5
  tailImage : Equal.X86_64.HasImage (destination load) s.mem
  loopTarget : canonical (address (destination load) 9) = true
  exitTarget : canonical (address (destination load) 38) = true
  tailApart : ∀ i, i < 8 → ∀ j, j < 68 →
    address s.regs.rcx i ≠ address (destination load) j

inductive Invocation (base callee : Address) : List Event → Cpu → Cpu → Prop where
  | direct {before after trace} (run : Executes base trace before after) :
      Invocation base callee trace before after
  | tail {before middle after headTrace suffix}
      (run : Executes base headTrace before middle)
      (transfer : middle.rip = callee)
      (compared : Equal.X86_64.Executes callee suffix middle after) :
      Invocation base callee (headTrace ++ suffix) before after

def publicTrace (base callee : Address) (s : Cpu) : List Event :=
  (prefixTrace base s ++ boundTrace base s) ++
    if compares s then
      takeTailTrace base ++
        ([Equal.X86_64.atOffset callee 0 (some (s.regs.rsi, 8)), Equal.X86_64.atOffset callee 3] ++
        Equal.X86_64.loopTrace callee s.regs.rdi (payload s) s.regs.rcx s.regs.rsp (count s).toNat)
    else returnTrace base s

def CallExpected (os : OS) : Prop :=
  ∀ load s, Admitted os load s → ∃ t,
    Invocation load.actualEntry (destination load) (publicTrace load.actualEntry (destination load) s) s t ∧
    t.rip = load.actualCall + 5 ∧ t.ms = none ∧ t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.mem = s.mem.writeSize .q s.regs.rcx
      (reference s.mem.read s.regs.rdi s.regs.rdx (count s).toNat (extent s).toNat).2 ∧
    ambient t = ambient s ∧
    (publicTrace load.actualEntry (destination load) s).length ≤ 10 * (count s).toNat + 21

def LinuxExpected := CallExpected .linux
def WindowsExpected := CallExpected .windows
def MacosExpected := CallExpected .macos

end Quic.CidIs.X86_64
