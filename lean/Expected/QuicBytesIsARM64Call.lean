import Expected.QuicBytesIsARM64
import Expected.QuicPut24Contract

namespace Quic.BytesIs.ARM64

open Arm64 Quic.Put24.Contract

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def OS.linkedEntries : OS → Word × Word
  | .linux => (0x24a250, 0x248240)
  | .windows => (0x1400143b0, 0x1400123a0)
  | .macos => (0x10000b100, 0x1000090f0)

/-- Exact direct tail-branch word from the three independently measured linked images. -/
def jumpWord : BitVec 32 := 0x17fff7f4

def jumpDelta : Word := -8240

def destination {os : OS} (load : Load os.profile) : Word :=
  os.linkedEntries.2 + load.slide

structure Admitted (os : OS) (load : Load os.profile) (s : State) : Prop extends
    Entry load.actualEntry jumpWord jumpDelta s where
  linked : load.linkedEntry = os.linkedEntries.1
  continuation : s.readReg64 .lr = load.actualCall + 4
  tailImage : Equal.ARM64.HasImage (destination load) s.mem
  firstSpan : ∀ i, i < (count s).toNat →
    s.mem.canRead (Equal.address (s.readReg64 .x0) i) 1 = true
  secondSpan : ∀ i, i < (extent s).toNat →
    s.mem.canRead (Equal.address (s.readReg64 .x2) i) 1 = true
  tailApart : ∀ i, i < 8 → ∀ j, j < 68 →
    Equal.address (s.readReg64 .x4) i ≠ Equal.address (destination load) j

inductive Invocation (base callee : Word) : List Event → State → State → Prop where
  | direct {before after trace} (run : Executes base jumpWord trace before after) :
      Invocation base callee trace before after
  | tail {before middle after headTrace suffix}
      (run : Executes base jumpWord headTrace before middle)
      (transfer : middle.pc = callee)
      (compared : Equal.ARM64.Executes callee suffix middle after) :
      Invocation base callee (headTrace ++ suffix) before after

def publicTrace (base callee : Word) (s : State) : List Event :=
  prefixTrace base s ++
    if count s = extent s then
      takeTailTrace base ++ ([(callee, some (s.readReg64 .x1, 8), none),
        (Equal.ARM64.site callee 1, none, none)] ++
        Equal.ARM64.loopTrace callee (s.readReg64 .x0) (s.readReg64 .x2)
          (s.readReg64 .x4) (count s).toNat)
    else returnTrace base s

def CallExpected (os : OS) : Prop :=
  ∀ load s, Admitted os load s → ∃ t,
    Invocation load.actualEntry (destination load) (publicTrace load.actualEntry (destination load) s) s t ∧
    t.pc = load.actualCall + 4 ∧ t.status = .Running ∧ t.readReg64 .x0 = 0 ∧
    t.mem = s.mem.write64 (s.readReg64 .x4)
      (reference s.mem.read8 (s.readReg64 .x0) (s.readReg64 .x2) (count s).toNat (extent s).toNat).2 ∧
    Equal.ARM64.Frame s t ∧
    (publicTrace load.actualEntry (destination load) s).length ≤ 7 * (count s).toNat + 20

def LinuxExpected := CallExpected .linux
def WindowsExpected := CallExpected .windows
def MacosExpected := CallExpected .macos

end Quic.BytesIs.ARM64
