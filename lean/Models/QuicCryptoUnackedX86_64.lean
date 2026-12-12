import X86.Semantics
import Expected.QuicCryptoUnackedLinked

namespace Quic.CryptoUnacked.X86_64
open X86
open Baseline
open Quic.Put24.Contract (Profile Load)

/-- Decoder table for the encodings reached from the local entry. -/
def encodings : List (List UInt8 × Instr) :=
  [([0x53],
      ⟨.push .q (.reg .rbx), 1⟩),
   ([0x48, 0x8b, 0x06],
      ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩),
   ([0x48, 0x01, 0xf8],
      ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩),
   ([0x4c, 0x8b, 0x46, 0x08],
      ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x49, 0x69, 0xc8, 0xf0, 0x01, 0x00, 0x00],
      ⟨.imulr .q .rcx (.reg .r8) (some 496), 7⟩),
   ([0x4c, 0x8b, 0x8c, 0x08, 0xd8, 0x02, 0x00, 0x00],
      ⟨.mov .q (.reg .r9) (.mem {base := some .rax, index := some .rcx, disp := 728}), 8⟩),
   ([0x4c, 0x8b, 0x90, 0xa8, 0x08, 0x00, 0x00],
      ⟨.mov .q (.reg .r10) (.mem {base := some .rax, disp := 2216}), 7⟩),
   ([0x4d, 0x85, 0xd2],
      ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩),
   ([0x74, 0x71],
      ⟨.jcc .e 113, 2⟩),
   ([0x48, 0x8b, 0xb0, 0x90, 0x08, 0x00, 0x00],
      ⟨.mov .q (.reg .rsi) (.mem {base := some .rax, disp := 2192}), 7⟩),
   ([0x48, 0x01, 0xfe],
      ⟨.bin .add .q (.reg .rsi) (.reg .rdi), 3⟩),
   ([0x4c, 0x8b, 0x98, 0x98, 0x08, 0x00, 0x00],
      ⟨.mov .q (.reg .r11) (.mem {base := some .rax, disp := 2200}), 7⟩),
   ([0x49, 0xc1, 0xe3, 0x07],
      ⟨.shift .shl .q (.reg .r11) (.imm8 7), 4⟩),
   ([0x49, 0x01, 0xf3],
      ⟨.bin .add .q (.reg .r11) (.reg .rsi), 3⟩),
   ([0x48, 0x8b, 0xb8, 0xa0, 0x08, 0x00, 0x00],
      ⟨.mov .q (.reg .rdi) (.mem {base := some .rax, disp := 2208}), 7⟩),
   ([0x48, 0xc1, 0xe7, 0x07],
      ⟨.shift .shl .q (.reg .rdi) (.imm8 7), 4⟩),
   ([0x48, 0x01, 0xf7],
      ⟨.bin .add .q (.reg .rdi) (.reg .rsi), 3⟩),
   ([0xf6, 0x47, 0x13, 0x01],
      ⟨.bin .test .b (.mem {base := some .rdi, disp := 19}) (.imm 1), 4⟩),
   ([0x74, 0x32],
      ⟨.jcc .e 50, 2⟩),
   ([0x44, 0x38, 0x47, 0x12],
      ⟨.bin .cmp .b (.mem {base := some .rdi, disp := 18}) (.reg .r8), 4⟩),
   ([0x75, 0x2c],
      ⟨.jcc .ne 44, 2⟩),
   ([0x0f, 0xb6, 0x4f, 0x14],
      ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi, disp := 20}), 4⟩),
   ([0x48, 0x8d, 0x5f, 0x18],
      ⟨.lea .q .rbx {base := some .rdi, disp := 24}, 4⟩),
   ([0x85, 0xc9],
      ⟨.bin .test .d (.reg .rcx) (.reg .rcx), 2⟩),
   ([0x74, 0x20],
      ⟨.jcc .e 32, 2⟩),
   ([0x80, 0x3b, 0x01],
      ⟨.bin .cmp .b (.mem {base := some .rbx}) (.imm 1), 3⟩),
   ([0x75, 0x13],
      ⟨.jcc .ne 19, 2⟩),
   ([0x48, 0x8b, 0x43, 0x08],
      ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 8}), 4⟩),
   ([0x48, 0xc1, 0xe0, 0x10],
      ⟨.shift .shl .q (.reg .rax) (.imm8 16), 4⟩),
   ([0x48, 0xc1, 0xe8, 0x10],
      ⟨.shift .shr .q (.reg .rax) (.imm8 16), 4⟩),
   ([0x4c, 0x39, 0xc8],
      ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩),
   ([0x4c, 0x0f, 0x42, 0xc8],
      ⟨.cmov .b .q .r9 (.reg .rax), 4⟩),
   ([0x48, 0x83, 0xc3, 0x10],
      ⟨.bin .add .q (.reg .rbx) (.imm 16), 4⟩),
   ([0xff, 0xc9],
      ⟨.un .dec .d (.reg .rcx), 2⟩),
   ([0xeb, 0xdc],
      ⟨.jmp (.rel (-36)), 2⟩),
   ([0x48, 0x81, 0xc7, 0x80, 0x00, 0x00, 0x00],
      ⟨.bin .add .q (.reg .rdi) (.imm 128), 7⟩),
   ([0x4c, 0x39, 0xdf],
      ⟨.bin .cmp .q (.reg .rdi) (.reg .r11), 3⟩),
   ([0x48, 0x0f, 0x44, 0xfe],
      ⟨.cmov .e .q .rdi (.reg .rsi), 4⟩),
   ([0x49, 0xff, 0xca],
      ⟨.un .dec .q (.reg .r10), 3⟩),
   ([0x75, 0xb5],
      ⟨.jcc .ne (-75), 2⟩),
   ([0x4c, 0x89, 0x0a],
      ⟨.mov .q (.mem {base := some .rdx}) (.reg .r9), 3⟩),
   ([0x31, 0xc0],
      ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x5b],
      ⟨.pop .q (.reg .rbx), 1⟩),
   ([0xc3],
      ⟨.ret, 1⟩)]

def image : List UInt8 := encodings.flatMap Prod.fst

def offsets : List Nat := x86Sites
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
  | .mov size _ (.mem ea) | .bin _ size _ (.mem ea) | .movx _ _ size _ (.mem ea) =>
    ⟨s.rip, inst.len, some (ea.addr s next, size.bytes), none⟩
  | .bin .cmp size (.mem ea) _ | .bin .test size (.mem ea) _ =>
    ⟨s.rip, inst.len, some (ea.addr s next, size.bytes), none⟩
  | .mov size (.mem ea) (.reg _) => ⟨s.rip, inst.len, none, some (ea.addr s next, size.bytes)⟩
  | .push .q _ => ⟨s.rip, inst.len, none, some (s.regs.rsp - 8, 8)⟩
  | .pop .q _ | .ret => ⟨s.rip, inst.len, some (s.regs.rsp, 8), none⟩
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
  sent : UInt64
  slots : Nat → Record
  outside : List (Region × Bool)

def key {os : OS} (l : Load os.profile) (s : Guest) : Public :=
  publicKey l s.machine.regs.rsp s.layout s.slots

structure Loaded (os : OS) (l : Load os.profile) (s : Guest) : Prop where
  linked : Linked os.profile l s.machine.mem.read
  geometry : Geometry os.profile x86Image.length (callerBytes os.profile).length (key (os := os) l s)
  borrowed : Borrowed os.profile x86Image.length (callerBytes os.profile).length
    (key (os := os) l s) s.outside
  wellFormed : WellFormed s.layout s.slots
  layout : Agreement s.layout s.sent s.slots s.machine.mem.read
  argState : s.machine.regs.rdi = s.layout.state
  argRequest : s.machine.regs.rsi = s.layout.request
  argResult : s.machine.regs.rdx = s.layout.result
  pc : s.machine.rip = l.actualEntry
  live : s.machine.ms = none
  image : HasImage l.actualEntry s.machine.mem
  stackAligned : s.machine.regs.rsp.toNat % 16 = 8
  returnWord : s.machine.mem.readSize .q s.machine.regs.rsp = returnPC l
  canonicalData : ∀ a, (s.layout.stateRegion.Contains a ∨ s.layout.requestRegion.Contains a ∨
    s.layout.resultRegion.Contains a ∨ (stackRegion os.profile (key (os := os) l s)).Contains a) →
    canonical a = true
  canonicalCode : ∀ a, (Region.mk l.actualEntry x86Image.length).Contains a ∨
    (Region.mk l.actualCall (callerBytes os.profile).length).Contains a → canonical a = true
  canonicalReturn : canonical (returnPC l) = true

def preserved (s t : Cpu) : Prop :=
  (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → r ≠ .rdi →
    r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → r ≠ .rsp →
    t.regs.get r = s.regs.get r) ∧ t.flags.df = s.flags.df ∧ t.oracle.bits = s.oracle.bits ∧
  {t with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle} = s

def registered (os : OS) : Model os.profile where
  State := Guest
  image := x86Image
  codeSize := x86Image.length
  callerSize := (callerBytes os.profile).length
  entry := Loaded os
  key := fun l => key (os := os) l
  outside := Guest.outside
  sent := Guest.sent
  slots := Guest.slots
  run := fun l s es t =>
    (∃ m, t = {s with machine := m} ∧ Executes l.actualEntry (returnPC l) es s.machine m)
  byte := fun s => s.machine.mem.read
  status := fun s => s.machine.regs.rax
  abi := fun l s t => t.machine.rip = returnPC l ∧ t.machine.ms = none ∧
    t.machine.regs.rsp = s.machine.regs.rsp + 8 ∧ preserved s.machine t.machine
  permissions := fun _ _ => True
  effects := fun s t => s.machine.oracle.bits = t.machine.oracle.bits

end Quic.CryptoUnacked.X86_64
