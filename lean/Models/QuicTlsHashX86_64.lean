import X86.Semantics
import EthLib.Cryptography.Hash.Sha256

namespace Quic.TlsHash.X86_64
open X86

def shaCommit : String := "6df4597fa0c3584d5eef4f89cbc647797316853d"

/-- The two direct-call relocations in the 31357f2 runner family and the
earlier Unix encoding used in the scoped checkpoint, plus the current runner family. -/
inductive LinkProfile where
  | priorUnix
  | unix
  | windows
  | currentUnix
  | currentWindows

def callDisplacement : LinkProfile → Val
  | .priorUnix => 0x8aff
  | .unix => 0x8b0f
  | .windows => -0xcd81
  | .currentUnix => 0xdedf
  | .currentWindows => -0xed41

def callBytes : LinkProfile → List UInt8
  | .priorUnix => [0xe8, 0xff, 0x8a, 0x00, 0x00]
  | .unix => [0xe8, 0x0f, 0x8b, 0x00, 0x00]
  | .windows => [0xe8, 0x7f, 0x32, 0xff, 0xff]
  | .currentUnix => [0xe8, 0xdf, 0xde, 0x00, 0x00]
  | .currentWindows => [0xe8, 0xbf, 0x12, 0xff, 0xff]

def instructions (link : LinkProfile) : List (Nat × Instr) :=
  [(0, ⟨.push .q (.reg .rbx), 1⟩), (1, ⟨.push .q (.reg .rbp), 1⟩),
   (2, ⟨.push .q (.reg .r12), 2⟩), (4, ⟨.push .q (.reg .r13), 2⟩),
   (6, ⟨.push .q (.reg .r14), 2⟩), (8, ⟨.push .q (.reg .r15), 2⟩),
   (10, ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩),
   (14, ⟨.lea .q .rsi { base := some .rdi, disp := 616 }, 7⟩),
   (21, ⟨.lea .q .rdi { base := some .rdi, disp := 704 }, 7⟩),
   (28, ⟨.call (.rel (callDisplacement link)), 5⟩),
   (33, ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩),
   (37, ⟨.pop .q (.reg .r15), 2⟩), (39, ⟨.pop .q (.reg .r14), 2⟩),
   (41, ⟨.pop .q (.reg .r13), 2⟩), (43, ⟨.pop .q (.reg .r12), 2⟩),
   (45, ⟨.pop .q (.reg .rbp), 1⟩), (46, ⟨.pop .q (.reg .rbx), 1⟩),
   (47, ⟨.ret, 1⟩)]

def image (link : LinkProfile) : List UInt8 :=
  [0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57,
   0x48, 0x83, 0xec, 0x28, 0x48, 0x8d, 0xb7, 0x68, 0x02, 0x00, 0x00,
   0x48, 0x8d, 0xbf, 0xc0, 0x02, 0x00, 0x00] ++ callBytes link ++
  [0x48, 0x83, 0xc4, 0x28, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c,
   0x5d, 0x5b, 0xc3]

/-- Bounded decoder for the caller's linked instruction encodings. -/
def decode : List UInt8 → Option Instr
  | 0x53 :: _ => some ⟨.push .q (.reg .rbx), 1⟩
  | 0x55 :: _ => some ⟨.push .q (.reg .rbp), 1⟩
  | 0x41 :: 0x54 :: _ => some ⟨.push .q (.reg .r12), 2⟩
  | 0x41 :: 0x55 :: _ => some ⟨.push .q (.reg .r13), 2⟩
  | 0x41 :: 0x56 :: _ => some ⟨.push .q (.reg .r14), 2⟩
  | 0x41 :: 0x57 :: _ => some ⟨.push .q (.reg .r15), 2⟩
  | 0x48 :: 0x83 :: 0xec :: 0x28 :: _ => some ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩
  | 0x48 :: 0x8d :: 0xb7 :: 0x68 :: 0x02 :: 0x00 :: 0x00 :: _ =>
      some ⟨.lea .q .rsi { base := some .rdi, disp := 616 }, 7⟩
  | 0x48 :: 0x8d :: 0xbf :: 0xc0 :: 0x02 :: 0x00 :: 0x00 :: _ =>
      some ⟨.lea .q .rdi { base := some .rdi, disp := 704 }, 7⟩
  | 0xe8 :: 0xdf :: 0xde :: 0x00 :: 0x00 :: _ => some ⟨.call (.rel (callDisplacement .currentUnix)), 5⟩
  | 0xe8 :: 0xbf :: 0x12 :: 0xff :: 0xff :: _ => some ⟨.call (.rel (callDisplacement .currentWindows)), 5⟩
  | 0xe8 :: 0xff :: 0x8a :: 0x00 :: 0x00 :: _ => some ⟨.call (.rel (callDisplacement .priorUnix)), 5⟩
  | 0xe8 :: 0x0f :: 0x8b :: 0x00 :: 0x00 :: _ => some ⟨.call (.rel (callDisplacement .unix)), 5⟩
  | 0xe8 :: 0x7f :: 0x32 :: 0xff :: 0xff :: _ => some ⟨.call (.rel (callDisplacement .windows)), 5⟩
  | 0x48 :: 0x83 :: 0xc4 :: 0x28 :: _ => some ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩
  | 0x41 :: 0x5f :: _ => some ⟨.pop .q (.reg .r15), 2⟩
  | 0x41 :: 0x5e :: _ => some ⟨.pop .q (.reg .r14), 2⟩
  | 0x41 :: 0x5d :: _ => some ⟨.pop .q (.reg .r13), 2⟩
  | 0x41 :: 0x5c :: _ => some ⟨.pop .q (.reg .r12), 2⟩
  | 0x5d :: _ => some ⟨.pop .q (.reg .rbp), 1⟩
  | 0x5b :: _ => some ⟨.pop .q (.reg .rbx), 1⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def memoryBytes (m : Mem) (base : Val) (n : Nat) : List UInt8 :=
  (List.range n).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))

def fetch (link : LinkProfile) (base : Val) (s : Cpu) : Option Instr :=
  decode ((memoryBytes s.mem base (image link).length).drop (s.rip - base).toNat)

inductive Replay (link : LinkProfile) (base : Val) : Cpu → Nat → Cpu → Prop
  | done (s) : Replay link base s 0 s
  | next {s t k i} (running : s.ms = none) (fetched : fetch link base s = some i)
      (tail : Replay link base (step i s) k t) : Replay link base s (k + 1) t

def target (link : LinkProfile) (base : Val) : Val := base + 33 + callDisplacement link

def nonvolatile (s : Cpu) :=
  (s.regs.rbx, s.regs.rbp, s.regs.r12, s.regs.r13, s.regs.r14, s.regs.r15)

def digest (m : Mem) (p : Val) : Vector UInt8 32 :=
  EthLib.Cryptography.Hash.Sha256.hash32
    (memoryBytes m (p + 24) (m.readSize .q (p + 16)).toNat).toByteArray

def outside (a : Val) (p n : Nat) : Prop := a.toNat < p ∨ p + n ≤ a.toNat

def tlsLayout (m : Mem) (p q : Val) : Prop :=
  p.toNat % 8 = 0 ∧ q.toNat % 8 = 0 ∧
  m.readSize .q p = 7464 ∧ m.readSize .q (p + 8) = 24 ∧
  (m.readSize .q (p + 16)).toNat ≤ 7440 ∧
  p.toNat + 7464 ≤ 2^64 ∧ q.toNat + 32 ≤ 2^64 ∧
  (q.toNat + 32 ≤ p.toNat ∨ p.toNat + 7464 ≤ q.toNat)

def ShaEntry (s : Cpu) : Prop :=
  let p := s.regs.rdi
  let q := s.regs.rsi
  tlsLayout s.mem p q ∧ s.ms = none ∧ 504 ≤ s.regs.rsp.toNat ∧
  s.regs.rsp.toNat % 16 = 8 ∧
  (s.regs.rsp.toNat + 8 ≤ p.toNat ∨ p.toNat + 7464 ≤ s.regs.rsp.toNat - 504) ∧
  (s.regs.rsp.toNat + 8 ≤ q.toNat ∨ q.toNat + 32 ≤ s.regs.rsp.toNat - 504)

def ShaReturn (s t : Cpu) : Prop :=
  let p := s.regs.rdi
  let q := s.regs.rsi
  t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp + 8 ∧
  t.ms = none ∧ t.regs.rax = 0 ∧ nonvolatile t = nonvolatile s ∧
  memoryBytes t.mem q 32 = (digest s.mem p).toList ∧
  (∀ a, outside a q.toNat 32 → outside a (s.regs.rsp.toNat - 504) 504 →
    t.mem.read a = s.mem.read a)

/-- Assumption for the linked SHA-256 implementation at shaCommit, under
the external ownership and access obligations of the transcript and stacks. -/
def ShaContract (run : Cpu → Cpu → Prop) (link : LinkProfile) (base : Val) : Prop :=
  ∀ s, s.rip = target link base → ShaEntry s → ∃ t, run s t ∧ ShaReturn s t

end Quic.TlsHash.X86_64
