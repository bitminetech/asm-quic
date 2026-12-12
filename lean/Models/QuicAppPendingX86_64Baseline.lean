import Models.QuicAppPendingX86_64Decode
import Expected.QuicAppPendingBaseline

namespace Quic.Expected.AppPending.X86_64

open X86
open Quic.Expected.AppPending.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.AppPending.X86_64 (fetchInstruction sites)

def observe (inst : Instr) (s : Cpu) : Access :=
  let next := address s.rip inst.len
  match inst.op with
  | .mov .q _ (.mem ea) | .bin _ .q _ (.mem ea) | .bin _ .q (.mem ea) _ =>
    ⟨s.rip, inst.len, some (ea.addr s next, 8), none⟩
  | .bin _ .b (.mem ea) _ => ⟨s.rip, inst.len, some (ea.addr s next, 1), none⟩
  | .mov .q (.mem ea) (.imm _) => ⟨s.rip, inst.len, none, some (ea.addr s next, 8)⟩
  | .ret => ⟨s.rip, inst.len, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, inst.len, none, none⟩

inductive Executes (base stop : BitVec 64) : List Access → Cpu → Cpu → Prop where
  | done (s : Cpu) (ret : s.rip = stop) : Executes base stop [] s s
  | next {es : List Access} {s t : Cpu} {inst : Instr}
      (live : s.ms = none) (inside : s.rip ≠ stop) (fetch : fetchInstruction base s = some inst)
      (tail : Executes base stop es (step inst s) t) : Executes base stop (observe inst s :: es) s t

inductive OS where | linux | macos | windows

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .macos => .macosX86
  | .windows => .windowsX86

def key (os : OS) (l : Load os.profile) (args : Arguments) (slots : List (BitVec 64)) (s : Cpu) : Public :=
  publicInputs l.actualEntry (returnPC l) s.regs.rsp args s.mem.read slots

structure Entry (os : OS) (l : Load os.profile) (args : Arguments) (slots : List (BitVec 64))
    (s : Cpu) : Prop where
  linked : l.linkedEntry = linkedEntry os.profile ∧ l.linkedCall ∈ linkedCalls os.profile
  pc : s.rip = l.actualEntry
  live : s.ms = none
  arguments : s.regs.rdi = args.state ∧ s.regs.rsi = args.offset ∧
    s.regs.rdx = args.selector ∧ s.regs.rcx = args.output
  stackAligned : s.regs.rsp.toNat % 16 = 8
  returnWord : s.mem.readSize .q s.regs.rsp = returnPC l
  returnCanonical : canonical (returnPC l) = true
  codeCanonical : ∀ i < imageExtent os.profile, canonical (address l.actualEntry i) = true
  image : Quic.AppPending.X86_64.Loaded l.actualEntry s.mem
  geometry : Geometry os.profile (key os l args slots s)
  ownership : OwnedState s.mem.read (key os l args slots s)

/-- This local leaf uses the argument registers at its two assembly call
sites. It has no nested calls and carries the surrounding routine's frame. -/
def preserved (s t : Cpu) : Prop :=
  (∀ r : GPR, r ≠ .rax → r ≠ .rdi → r ≠ .rsi → r ≠ .rdx →
    r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → r ≠ .rsp →
    t.regs.get r = s.regs.get r) ∧ t.flags.df = s.flags.df ∧ t.oracle.bits = s.oracle.bits ∧
  { t with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle } = s

def registered (os : OS) : Model os.profile where
  State := Cpu
  image := Quic.AppPending.Linked.x86_64
  entry := Entry os
  key := key os
  run := fun l s es t => Executes l.actualEntry (returnPC l) es s t
  bytes := fun s => s.mem.read
  status := fun s => s.regs.rax
  abi := fun l s t => t.rip = returnPC l ∧ t.ms = none ∧
    t.regs.rsp = s.regs.rsp + 8 ∧ preserved s t
  permissions := fun _ _ => True
  effects := fun s t => s.oracle.bits = t.oracle.bits

end Quic.Expected.AppPending.X86_64
