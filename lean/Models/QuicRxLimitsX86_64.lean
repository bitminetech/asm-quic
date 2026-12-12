import X86.Semantics
import Expected.QuicRxLimitsBaseline

namespace Quic.RxLimits.X86_64
open X86
open Baseline
open Quic.Put24.Contract (Profile Load)

/-- Decoder table for the encodings reached from the local entry. -/
def encodings : List (List UInt8 × Instr) :=
  [([0x4c, 0x8b, 0x02], ⟨.mov .q (.reg .r8) (.mem { base := some .rdx }), 3⟩),
   ([0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x40], ⟨.mov .q (.reg .rax) (.imm 4611686018427387904), 10⟩),
   ([0x49, 0x39, 0xc0], ⟨.bin .cmp .q (.reg .r8) (.reg .rax), 3⟩),
   ([0x73, 0x70], ⟨.jcc .ae 112, 2⟩),
   ([0x4c, 0x8b, 0x4a, 0x08], ⟨.mov .q (.reg .r9) (.mem { base := some .rdx, disp := 8 }), 4⟩),
   ([0x4c, 0x8b, 0x97, 0x48, 0x01, 0x00, 0x00], ⟨.mov .q (.reg .r10) (.mem { base := some .rdi, disp := 328 }), 7⟩),
   ([0x4d, 0x39, 0xd0], ⟨.bin .cmp .q (.reg .r8) (.reg .r10), 3⟩),
   ([0x77, 0x67], ⟨.jcc .a 103, 2⟩),
   ([0x4c, 0x8b, 0x9f, 0x40, 0x01, 0x00, 0x00], ⟨.mov .q (.reg .r11) (.mem { base := some .rdi, disp := 320 }), 7⟩),
   ([0x4d, 0x85, 0xc9], ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩),
   ([0x74, 0x10], ⟨.jcc .e 16, 2⟩),
   ([0x49, 0x83, 0xfa, 0xff], ⟨.bin .cmp .q (.reg .r10) (.imm (-1)), 4⟩),
   ([0x74, 0x05], ⟨.jcc .e 5, 2⟩),
   ([0x4d, 0x39, 0xd0], ⟨.bin .cmp .q (.reg .r8) (.reg .r10), 3⟩),
   ([0x75, 0x50], ⟨.jcc .ne 80, 2⟩),
   ([0x4d, 0x39, 0xd8], ⟨.bin .cmp .q (.reg .r8) (.reg .r11), 3⟩),
   ([0x72, 0x4b], ⟨.jcc .b 75, 2⟩),
   ([0x4c, 0x3b, 0x87, 0x50, 0x01, 0x00, 0x00], ⟨.bin .cmp .q (.reg .r8) (.mem { base := some .rdi, disp := 336 }), 7⟩),
   ([0x77, 0x3b], ⟨.jcc .a 59, 2⟩),
   ([0x4d, 0x39, 0xd8], ⟨.bin .cmp .q (.reg .r8) (.reg .r11), 3⟩),
   ([0x76, 0x26], ⟨.jcc .be 38, 2⟩),
   ([0x4c, 0x89, 0xc0], ⟨.mov .q (.reg .rax) (.reg .r8), 3⟩),
   ([0x4c, 0x29, 0xd8], ⟨.bin .sub .q (.reg .rax) (.reg .r11), 3⟩),
   ([0x48, 0x03, 0x86, 0x58, 0x08, 0x00, 0x00], ⟨.bin .add .q (.reg .rax) (.mem { base := some .rsi, disp := 2136 }), 7⟩),
   ([0x72, 0x27], ⟨.jcc .b 39, 2⟩),
   ([0x48, 0x3b, 0x86, 0x50, 0x08, 0x00, 0x00], ⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rsi, disp := 2128 }), 7⟩),
   ([0x77, 0x1e], ⟨.jcc .a 30, 2⟩),
   ([0x4c, 0x89, 0x87, 0x40, 0x01, 0x00, 0x00], ⟨.mov .q (.mem { base := some .rdi, disp := 320 }) (.reg .r8), 7⟩),
   ([0x48, 0x89, 0x86, 0x58, 0x08, 0x00, 0x00], ⟨.mov .q (.mem { base := some .rsi, disp := 2136 }) (.reg .rax), 7⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x4d, 0x85, 0xc9], ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩),
   ([0x74, 0x15], ⟨.jcc .e 21, 2⟩),
   ([0x4c, 0x89, 0x87, 0x48, 0x01, 0x00, 0x00], ⟨.mov .q (.mem { base := some .rdi, disp := 328 }) (.reg .r8), 7⟩),
   ([0xeb, 0x0c], ⟨.jmp (.rel 12), 2⟩),
   ([0xb8, 0x03, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 3), 5⟩),
   ([0xeb, 0x05], ⟨.jmp (.rel 5), 2⟩),
   ([0xb8, 0x06, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 6), 5⟩),
   ([0x48, 0x89, 0x01], ⟨.mov .q (.mem { base := some .rcx }) (.reg .rax), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := encodings.flatMap Prod.fst

def offsets : List Nat := [0, 3, 13, 16, 18, 22, 29, 32, 34, 41, 44, 46, 50, 52, 55, 57, 60, 62, 69, 71, 74, 76, 79, 82, 89, 91, 98, 100, 107, 114, 116, 119, 121, 128, 130, 135, 137, 142, 145, 147]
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

def buffers (s : Cpu) : Buffers :=
  ⟨s.regs.rdi, s.regs.rsi, s.regs.rdx, s.regs.rcx⟩

def publicKey {os : OS} (l : Load os.profile) (s : Cpu) : Public :=
  ⟨l.actualEntry, returnPC l, s.regs.rsp, buffers s,
    readState (s.mem.readSize .q) (buffers s), readRequest (s.mem.readSize .q) (buffers s)⟩

structure Loaded (os : OS) (l : Load os.profile) (s : Cpu) : Prop where
  identity : l.linkedEntry = linkedEntry os.profile ∧ l.linkedCall ∈ linkedCalls os.profile
  geometry : Geometry os.profile (publicKey (os := os) l s)
  pc : s.rip = l.actualEntry
  live : s.ms = none
  image : HasImage l.actualEntry s.mem
  stackAligned : s.regs.rsp.toNat % 16 = 8
  returnWord : s.mem.readSize .q s.regs.rsp = returnPC l
  returnCanonical : canonical (returnPC l) = true
  codeCanonical : ∀ i, i ∈ offsets → canonical (address l.actualEntry i) = true
  returnOutside : ¬ (codeRegion os.profile (publicKey (os := os) l s)).Contains (returnPC l)

def preserved (s t : Cpu) : Prop :=
  (∀ r : GPR, r ≠ .rax → r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → r ≠ .rsp →
    t.regs.get r = s.regs.get r) ∧ t.flags.df = s.flags.df ∧ t.oracle.bits = s.oracle.bits ∧
  { t with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle } = s

def registered (os : OS) : Model os.profile where
  State := Cpu
  image := image
  entry := Loaded os
  key := fun l => publicKey (os := os) l
  run := fun l s events t => Executes l.actualEntry (returnPC l) events s t
  byte := fun s => s.mem.read
  word := fun s => s.mem.readSize .q
  status := fun s => s.regs.rax
  abi := fun l s t => t.rip = returnPC l ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ preserved s t
  permissions := fun _ _ => True
  effects := fun s t => s.oracle.bits = t.oracle.bits

end Quic.RxLimits.X86_64
