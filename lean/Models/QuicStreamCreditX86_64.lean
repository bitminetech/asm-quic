import X86.Semantics
import Expected.QuicStreamCreditBaseline

namespace Quic.StreamCredit.X86_64
open X86
open Baseline
open Quic.Put24.Contract (Profile Load)

/-- Decoder table for the encodings reached from the local entry. -/
def encodings : List (List UInt8 × Instr) :=
  [([0x49, 0xbb, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x3f], ⟨.mov .q (.reg .r11) (.imm 4611686018427387903), 10⟩),
   ([0x48, 0x8b, 0x42, 0x30], ⟨.mov .q (.reg .rax) (.mem { base := some .rdx, disp := 48 }), 4⟩),
   ([0x48, 0xa9, 0x00, 0x01, 0x00, 0x00], ⟨.bin .test .q (.reg .rax) (.imm 256), 6⟩),
   ([0x75, 0x4b], ⟨.jcc .ne 75, 2⟩),
   ([0x48, 0x83, 0xba, 0x48, 0x01, 0x00, 0x00, 0xff], ⟨.bin .cmp .q (.mem { base := some .rdx, disp := 328 }) (.imm (-1)), 8⟩),
   ([0x75, 0x41], ⟨.jcc .ne 65, 2⟩),
   ([0x48, 0x8b, 0x4f, 0x70], ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, disp := 112 }), 4⟩),
   ([0x4c, 0x8b, 0x82, 0x38, 0x01, 0x00, 0x00], ⟨.mov .q (.reg .r8) (.mem { base := some .rdx, disp := 312 }), 7⟩),
   ([0x4c, 0x8b, 0x8a, 0x50, 0x01, 0x00, 0x00], ⟨.mov .q (.reg .r9) (.mem { base := some .rdx, disp := 336 }), 7⟩),
   ([0x4d, 0x89, 0xca], ⟨.mov .q (.reg .r10) (.reg .r9), 3⟩),
   ([0x4d, 0x29, 0xc2], ⟨.bin .sub .q (.reg .r10) (.reg .r8), 3⟩),
   ([0x49, 0x01, 0xc8], ⟨.bin .add .q (.reg .r8) (.reg .rcx), 3⟩),
   ([0x4d, 0x39, 0xd8], ⟨.bin .cmp .q (.reg .r8) (.reg .r11), 3⟩),
   ([0x76, 0x03], ⟨.jcc .be 3, 2⟩),
   ([0x4d, 0x89, 0xd8], ⟨.mov .q (.reg .r8) (.reg .r11), 3⟩),
   ([0x48, 0xd1, 0xe9], ⟨.shift .shr .q (.reg .rcx) (.imm8 1), 3⟩),
   ([0x49, 0x39, 0xca], ⟨.bin .cmp .q (.reg .r10) (.reg .rcx), 3⟩),
   ([0x77, 0x16], ⟨.jcc .a 22, 2⟩),
   ([0x4d, 0x39, 0xc8], ⟨.bin .cmp .q (.reg .r8) (.reg .r9), 3⟩),
   ([0x76, 0x11], ⟨.jcc .be 17, 2⟩),
   ([0x4c, 0x89, 0x82, 0x50, 0x01, 0x00, 0x00], ⟨.mov .q (.mem { base := some .rdx, disp := 336 }) (.reg .r8), 7⟩),
   ([0x48, 0x0d, 0x00, 0x10, 0x00, 0x00], ⟨.bin .or .q (.reg .rax) (.imm 4096), 6⟩),
   ([0x48, 0x89, 0x42, 0x30], ⟨.mov .q (.mem { base := some .rdx, disp := 48 }) (.reg .rax), 4⟩),
   ([0x48, 0x8b, 0x4f, 0x68], ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, disp := 104 }), 4⟩),
   ([0x4c, 0x8b, 0x86, 0x60, 0x08, 0x00, 0x00], ⟨.mov .q (.reg .r8) (.mem { base := some .rsi, disp := 2144 }), 7⟩),
   ([0x4c, 0x8b, 0x8e, 0x50, 0x08, 0x00, 0x00], ⟨.mov .q (.reg .r9) (.mem { base := some .rsi, disp := 2128 }), 7⟩),
   ([0x4d, 0x89, 0xca], ⟨.mov .q (.reg .r10) (.reg .r9), 3⟩),
   ([0x4d, 0x29, 0xc2], ⟨.bin .sub .q (.reg .r10) (.reg .r8), 3⟩),
   ([0x49, 0x01, 0xc8], ⟨.bin .add .q (.reg .r8) (.reg .rcx), 3⟩),
   ([0x4d, 0x39, 0xd8], ⟨.bin .cmp .q (.reg .r8) (.reg .r11), 3⟩),
   ([0x76, 0x03], ⟨.jcc .be 3, 2⟩),
   ([0x4d, 0x89, 0xd8], ⟨.mov .q (.reg .r8) (.reg .r11), 3⟩),
   ([0x48, 0xd1, 0xe9], ⟨.shift .shr .q (.reg .rcx) (.imm8 1), 3⟩),
   ([0x49, 0x39, 0xca], ⟨.bin .cmp .q (.reg .r10) (.reg .rcx), 3⟩),
   ([0x77, 0x1a], ⟨.jcc .a 26, 2⟩),
   ([0x4d, 0x39, 0xc8], ⟨.bin .cmp .q (.reg .r8) (.reg .r9), 3⟩),
   ([0x76, 0x15], ⟨.jcc .be 21, 2⟩),
   ([0x4c, 0x89, 0x86, 0x50, 0x08, 0x00, 0x00], ⟨.mov .q (.mem { base := some .rsi, disp := 2128 }) (.reg .r8), 7⟩),
   ([0x48, 0x8b, 0x46, 0x48], ⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 72 }), 4⟩),
   ([0x48, 0x0d, 0x80, 0x00, 0x00, 0x00], ⟨.bin .or .q (.reg .rax) (.imm 128), 6⟩),
   ([0x48, 0x89, 0x46, 0x48], ⟨.mov .q (.mem { base := some .rsi, disp := 72 }) (.reg .rax), 4⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := encodings.flatMap Prod.fst

def offsets : List Nat := [0, 10, 14, 20, 22, 30, 32, 36, 43, 50, 53, 56, 59, 62, 64, 67, 70, 73, 75, 78, 80, 87, 93, 97, 101, 108, 115, 118, 121, 124, 127, 129, 132, 135, 138, 140, 143, 145, 152, 156, 162, 166, 168]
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

def buffers (s : Cpu) : Buffers :=
  ⟨s.regs.rdi, s.regs.rsi, s.regs.rdx⟩

def publicKey {os : OS} (l : Load os.profile) (s : Cpu) : Public :=
  ⟨l.actualEntry, returnPC l, s.regs.rsp, buffers s,
    readState (s.mem.readSize .q) (buffers s), readWindows (s.mem.readSize .q) (buffers s)⟩

structure Loaded (os : OS) (l : Load os.profile) (s : Cpu) : Prop where
  identity : l.linkedEntry = linkedEntry os.profile ∧ l.linkedCall ∈ linkedCalls os.profile
  geometry : Geometry os.profile (publicKey (os := os) l s)
  pc : s.rip = l.actualEntry
  live : s.ms = none
  image : HasImage l.actualEntry s.mem
  stackAligned : s.regs.rsp.toNat % 16 = 8
  returnWord : s.mem.readSize .q s.regs.rsp = returnPC l
  dataCanonical : ∀ a ∈ readAddresses (buffers s), canonical a = true
  returnCanonical : canonical (returnPC l) = true
  codeCanonical : ∀ i, i ∈ offsets → canonical (address l.actualEntry i) = true
  returnOutside : ¬ (codeRegion os.profile (publicKey (os := os) l s)).Contains (returnPC l)

def preserved (s t : Cpu) : Prop :=
  (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → r ≠ .rsp →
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

end Quic.StreamCredit.X86_64
