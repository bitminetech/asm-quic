import X86.Semantics
import Expected.QuicAssignIDsBaseline

namespace Quic.AssignIDs.X86_64
open X86
open Baseline
open Quic.Put24.Contract (Profile Load)

/-- Decoder table for the encodings reached from the local entry. -/
def encodings : List (List UInt8 × Instr) :=
  [([0x48, 0x8b, 0x36], ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩),
   ([0x48, 0x01, 0xfe], ⟨.bin .add .q (.reg .rsi) (.reg .rdi), 3⟩),
   ([0x48, 0x03, 0xbf, 0xa0, 0x03, 0x00, 0x00], ⟨.bin .add .q (.reg .rdi) (.mem { base := some .rdi, disp := 928 }), 7⟩),
   ([0x48, 0x8b, 0x8e, 0x68, 0x08, 0x00, 0x00], ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi, disp := 2152 }), 7⟩),
   ([0x48, 0x3b, 0x8e, 0x20, 0x08, 0x00, 0x00], ⟨.bin .cmp .q (.reg .rcx) (.mem { base := some .rsi, disp := 2080 }), 7⟩),
   ([0x73, 0x4b], ⟨.jcc .ae 75, 2⟩),
   ([0x48, 0x8b, 0x96, 0x88, 0x08, 0x00, 0x00], ⟨.mov .q (.reg .rdx) (.mem { base := some .rsi, disp := 2184 }), 7⟩),
   ([0x45, 0x31, 0xc0], ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩),
   ([0x48, 0x83, 0xfa, 0xff], ⟨.bin .cmp .q (.reg .rdx) (.imm (-1)), 4⟩),
   ([0x74, 0x1a], ⟨.jcc .e 26, 2⟩),
   ([0x4c, 0x69, 0xd2, 0x60, 0x01, 0x00, 0x00], ⟨.imulr .q .r10 (.reg .rdx) (some 352), 7⟩),
   ([0x49, 0x01, 0xfa], ⟨.bin .add .q (.reg .r10) (.reg .rdi), 3⟩),
   ([0x49, 0x83, 0x7a, 0x20, 0xff], ⟨.bin .cmp .q (.mem { base := some .r10, disp := 32 }) (.imm (-1)), 5⟩),
   ([0x75, 0x03], ⟨.jcc .ne 3, 2⟩),
   ([0x4d, 0x89, 0xd0], ⟨.mov .q (.reg .r8) (.reg .r10), 3⟩),
   ([0x49, 0x8b, 0x52, 0x18], ⟨.mov .q (.reg .rdx) (.mem { base := some .r10, disp := 24 }), 4⟩),
   ([0xeb, 0xe0], ⟨.jmp (.rel (-32)), 2⟩),
   ([0x4d, 0x85, 0xc0], ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩),
   ([0x74, 0x1c], ⟨.jcc .e 28, 2⟩),
   ([0x4c, 0x8d, 0x0c, 0x8d, 0x00, 0x00, 0x00, 0x00], ⟨.lea .q .r9 { index := some .rcx, scale := .s4 }, 8⟩),
   ([0x4c, 0x0b, 0x4e, 0x10], ⟨.bin .or .q (.reg .r9) (.mem { base := some .rsi, disp := 16 }), 4⟩),
   ([0x4d, 0x89, 0x48, 0x20], ⟨.mov .q (.mem { base := some .r8, disp := 32 }) (.reg .r9), 4⟩),
   ([0x48, 0xff, 0xc1], ⟨.un .inc .q (.reg .rcx), 3⟩),
   ([0x48, 0x89, 0x8e, 0x68, 0x08, 0x00, 0x00], ⟨.mov .q (.mem { base := some .rsi, disp := 2152 }) (.reg .rcx), 7⟩),
   ([0xeb, 0xac], ⟨.jmp (.rel (-84)), 2⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := encodings.flatMap Prod.fst

def offsets : List Nat := [0, 3, 6, 13, 20, 27, 29, 36, 39, 43, 45, 52, 55, 60, 62, 65, 69, 71, 74, 76, 84, 88, 92, 95, 102, 104, 106]
def decode (bytes : List UInt8) : Option Instr :=
  (encodings.find? (fun row => row.1 == bytes)).map Prod.snd

def width (offset : Nat) : Nat :=
  match offsets.idxOf offset with
  | i => ((encodings[i]?).map (fun row => row.1.length)).getD 0

def HasImage (base : Address) (m : Mem) : Prop :=
  ∀ i, i < image.length → m.read (address base i) = image[i]!.toBitVec

def fetch (base : Address) (s : Cpu) : Option Instr :=
  let bytes := width (s.rip - base).toNat
  decode ((List.range bytes).map (fun i => UInt8.ofBitVec (s.mem.read (address s.rip i))))

def observe (inst : Instr) (s : Cpu) : Access :=
  let next := address s.rip inst.len
  match inst.op with
  | .mov .q _ (.mem ea) | .bin _ .q _ (.mem ea) => ⟨s.rip, inst.len, some (ea.addr s next, 8), none⟩
  | .bin .cmp .q (.mem ea) _ => ⟨s.rip, inst.len, some (ea.addr s next, 8), none⟩
  | .mov .q (.mem ea) (.reg _) => ⟨s.rip, inst.len, none, some (ea.addr s next, 8)⟩
  | .ret => ⟨s.rip, inst.len, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, inst.len, none, none⟩

inductive Executes (base stop : Address) : List Access → Cpu → Cpu → Prop where
  | done (s : Cpu) (ret : s.rip = stop) : Executes base stop [] s s
  | next {events : List Access} {s t : Cpu} {inst : Instr}
      (live : s.ms = none) (notReturned : s.rip ≠ stop) (fetched : fetch base s = some inst)
      (tail : Executes base stop events (step inst s) t) :
      Executes base stop (observe inst s :: events) s t

def inst (i : Fin encodings.length) : Instr := encodings[i.val].2


inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

structure Guest where
  machine : Cpu
  layout : Layout
  input : Input
  outside : List (Region × Bool)

def key {os : OS} (l : Load os.profile) (s : Guest) : Public :=
  publicKey l s.machine.regs.rsp s.layout s.input

structure Loaded (os : OS) (l : Load os.profile) (s : Guest) : Prop where
  identity : l.linkedEntry = linkedEntry os.profile ∧ l.linkedCall ∈ linkedCalls os.profile
  geometry : Geometry os.profile (key (os := os) l s)
  borrowed : Borrowed os.profile (key (os := os) l s) s.outside
  wellFormed : WellFormed s.layout s.input
  layout : LayoutAgreement s.layout s.input (s.machine.mem.readSize .q)
  argState : s.machine.regs.rdi = s.layout.state
  argLocator : s.machine.regs.rsi = s.layout.offset
  pc : s.machine.rip = l.actualEntry
  live : s.machine.ms = none
  image : HasImage l.actualEntry s.machine.mem
  stackAligned : s.machine.regs.rsp.toNat % 16 = 8
  returnWord : s.machine.mem.readSize .q s.machine.regs.rsp = returnPC l
  dataCanonical : ∀ a ∈ readAddresses (key (os := os) l s) ++ writeAddresses (key (os := os) l s),
    ∀ i < 8, canonical (address a i) = true
  stackCanonical : ∀ i < 8, canonical (address s.machine.regs.rsp i) = true
  returnCanonical : canonical (returnPC l) = true
  codeCanonical : ∀ i < X86_64.image.length, canonical (address l.actualEntry i) = true

def preserved (s t : Cpu) : Prop :=
  (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → r ≠ .rdi →
    r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .rsp →
    t.regs.get r = s.regs.get r) ∧ t.flags.df = s.flags.df ∧ t.oracle.bits = s.oracle.bits ∧
  { t with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle } = s

def registered (os : OS) : Model os.profile where
  State := Guest
  image := image
  entry := Loaded os
  key := fun l => key (os := os) l
  input := Guest.input
  outside := Guest.outside
  run := fun l s es t =>
    t.layout = s.layout ∧ t.input = s.input ∧ t.outside = s.outside ∧ Executes l.actualEntry (returnPC l) es s.machine t.machine
  byte := fun s => s.machine.mem.read
  word := fun s => s.machine.mem.readSize .q
  status := fun s => s.machine.regs.rax
  abi := fun l s t => t.machine.rip = returnPC l ∧ t.machine.ms = none ∧
    t.machine.regs.rsp = s.machine.regs.rsp + 8 ∧ preserved s.machine t.machine
  permissions := fun _ _ => True
  effects := fun s t => s.machine.oracle.bits = t.machine.oracle.bits

end Quic.AssignIDs.X86_64
