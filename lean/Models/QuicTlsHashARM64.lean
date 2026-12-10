import Arm64.Trusted.ISA.Semantics
import EthLib.Cryptography.Hash.Sha256

/-! Definitions for the Linux AArch64 runner at QUIC commit 4bb018a. -/
namespace Quic.TlsHash.ARM64
open Arm64

def words : List (BitVec 32) :=
  [0xa9ba7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7,
   0xa9046bf9, 0xa90573fb, 0x9109a001, 0x910b0000, 0x94002373,
   0xa94573fb, 0xa9446bf9, 0xa94363f7, 0xa9425bf5, 0xa94153f3,
   0xa8c67bfd, 0xd65f03c0]

def program (base : BitVec 64) : Program := Program.ofWords base words [] noSyscalls

def bytes (m : Memory) (base : BitVec 64) (n : Nat) : ByteArray :=
  ((List.range n).map fun i => UInt8.ofNat (m.read8 (base + BitVec.ofNat 64 i)).toNat).toByteArray

def digest (m : Memory) (message : BitVec 64) (n : Nat) : Vector UInt8 32 :=
  EthLib.Cryptography.Hash.Sha256.hash32 (bytes m message n)

/-- Callee preconditions for the transcript ByteList and disjoint digest. -/
def ShaEntry (s : State) : Prop :=
  let p := s.readReg64 .x0
  let q := s.readReg64 .x1
  let count := (s.mem.read64 (p + 16)).toNat
  p.toNat % 8 = 0 ∧ q.toNat % 8 = 0 ∧
  (s.mem.read64 p).toNat = 7464 ∧ (s.mem.read64 (p + 8)).toNat = 24 ∧
  count ≤ 7440 ∧ p.toNat + 7464 ≤ 2^64 ∧ q.toNat + 32 ≤ 2^64 ∧
  (q.toNat + 32 ≤ p.toNat ∨ p.toNat + 7464 ≤ q.toNat) ∧
  s.mem.canRead p 24 = true ∧ s.mem.canRead (p + 24) count = true ∧
  s.mem.canWrite q 32 = true ∧ s.status = .Running ∧
  416 ≤ s.sp.toNat ∧ s.sp.toNat % 16 = 0 ∧
  s.mem.canRead (s.sp - 416) 416 = true ∧ s.mem.canWrite (s.sp - 416) 416 = true ∧
  (s.sp.toNat ≤ p.toNat ∨ p.toNat + 7464 ≤ s.sp.toNat - 416) ∧
  (s.sp.toNat ≤ q.toNat ∨ q.toNat + 32 ≤ s.sp.toNat - 416)

/-- Assumed result of `crypto_sha256` from asm-crypto at
6df4597fa0c3584d5eef4f89cbc647797316853d, linked into the selected runner.
The caller also provides the 416-byte callee stack, mapped code and ABI. -/
def ShaReturn (s t : State) : Prop :=
  let p := s.readReg64 .x0
  let q := s.readReg64 .x1
  let expected := (digest s.mem (p + 24) (s.mem.read64 (p + 16)).toNat).toList
  t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = .Running ∧
  t.readReg64 .x0 = 0 ∧
  (∀ i, i < 32 → UInt8.ofNat (t.mem.read8 (q + BitVec.ofNat 64 i)).toNat = expected[i]!) ∧
  (∀ r : Fin 11, t.readReg64 (.gpr (BitVec.ofNat 5 (19 + r.val))) =
    s.readReg64 (.gpr (BitVec.ofNat 5 (19 + r.val)))) ∧
  (∀ a, a.toNat < q.toNat ∨ q.toNat + 32 ≤ a.toNat →
    a.toNat < s.sp.toNat - 416 ∨ s.sp.toNat ≤ a.toNat →
    t.mem.read8 a = s.mem.read8 a) ∧
  (∀ a, a.toNat < q.toNat ∨ q.toNat + 32 ≤ a.toNat →
    a.toNat < s.sp.toNat - 416 ∨ s.sp.toNat ≤ a.toNat →
    t.mem.cells a = s.mem.cells a) ∧
  (∀ a, t.mem.perm a = s.mem.perm a) ∧ t.trace = s.trace ∧ t.symtab = s.symtab

/-- Conditional execution guarantee of the linked crypto implementation. The
caller supplies an execution relation for the selected linked symbol. -/
def ShaContract (run : State → State → Prop) (target : BitVec 64) : Prop :=
  ∀ s, s.pc = target → ShaEntry s → ∃ t, run s t ∧ ShaReturn s t

/-- Layout and access obligations before the call-site address arithmetic. -/
def ReadyBeforeCall (s : State) : Prop :=
  let p := s.readReg64 .x0 + 704
  let q := s.readReg64 .x0 + 616
  let count := (s.mem.read64 (p + 16)).toNat
  p.toNat % 8 = 0 ∧ q.toNat % 8 = 0 ∧
  (s.mem.read64 p).toNat = 7464 ∧ (s.mem.read64 (p + 8)).toNat = 24 ∧
  count ≤ 7440 ∧ p.toNat + 7464 ≤ 2^64 ∧ q.toNat + 32 ≤ 2^64 ∧
  (q.toNat + 32 ≤ p.toNat ∨ p.toNat + 7464 ≤ q.toNat) ∧
  s.mem.canRead p 24 = true ∧ s.mem.canRead (p + 24) count = true ∧
  s.mem.canWrite q 32 = true ∧ s.status = .Running ∧
  416 ≤ s.sp.toNat ∧ s.sp.toNat % 16 = 0 ∧
  s.mem.canRead (s.sp - 416) 416 = true ∧ s.mem.canWrite (s.sp - 416) 416 = true ∧
  (s.sp.toNat ≤ p.toNat ∨ p.toNat + 7464 ≤ s.sp.toNat - 416) ∧
  (s.sp.toNat ≤ q.toNat ∨ q.toNat + 32 ≤ s.sp.toNat - 416)

structure TlsLayout (s : State) : Prop where
  aligned : (s.readReg64 .x0).toNat % 8 = 0
  extent : (s.readReg64 .x0).toNat + 8168 ≤ 2^64
  size : (s.mem.read64 (s.readReg64 .x0 + 704)).toNat = 7464
  offset : (s.mem.read64 (s.readReg64 .x0 + 704 + 8)).toNat = 24
  count : (s.mem.read64 (s.readReg64 .x0 + 704 + 16)).toNat ≤ 7440
  readHeader : s.mem.canRead (s.readReg64 .x0 + 704) 24 = true
  readBytes : s.mem.canRead (s.readReg64 .x0 + 704 + 24)
    (s.mem.read64 (s.readReg64 .x0 + 704 + 16)).toNat = true
  writeDigest : s.mem.canWrite (s.readReg64 .x0 + 616) 32 = true
  running : s.status = .Running
  stackLower : 416 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  stackRead : s.mem.canRead (s.sp - 416) 416 = true
  stackWrite : s.mem.canWrite (s.sp - 416) 416 = true
  separate : s.sp.toNat ≤ (s.readReg64 .x0).toNat ∨
    (s.readReg64 .x0).toNat + 8168 ≤ s.sp.toNat - 416

structure CallImage (base delta : BitVec 64) (m : Memory) : Prop where
  first : (program base).fetchMem m (base + 28) = some (.addSubImm .W64 .ADD .x1 .x0 616 false)
  second : (program base).fetchMem m (base + 32) = some (.addSubImm .W64 .ADD .x0 .x0 704 false)
  branch : (program base).fetchMem m (base + 36) = some (.bl delta)

def savedPair (a b : Reg) : Prop :=
  (a = .gpr 19 ∧ b = .gpr 20) ∨ (a = .gpr 21 ∧ b = .gpr 22) ∨
  (a = .gpr 23 ∧ b = .gpr 24) ∨ (a = .gpr 25 ∧ b = .gpr 26) ∨
  (a = .gpr 27 ∧ b = .gpr 28)

def restoreOne (base : BitVec 64) (s : State) (off : BitVec 64) (a b : Reg) : State :=
  (program base).evalInst (.ldp .W64 false a b (.Offset .sp off)) s

def restoreFive (base : BitVec 64) (s : State) : State :=
  let s1 := restoreOne base s 80 (.gpr 27) (.gpr 28)
  let s2 := restoreOne base s1 64 (.gpr 25) (.gpr 26)
  let s3 := restoreOne base s2 48 (.gpr 23) (.gpr 24)
  let s4 := restoreOne base s3 32 (.gpr 21) (.gpr 22)
  restoreOne base s4 16 (.gpr 19) (.gpr 20)

def restoreFull (base : BitVec 64) (s : State) : State :=
  let r := restoreFive base s
  let r := (program base).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) r
  (program base).evalInst (.ret .lr) r

structure RestoreImage (base : BitVec 64) (m : Memory) : Prop where
  fetch1 : (program base).fetchMem m (base + 40) = some (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80))
  fetch2 : (program base).fetchMem m (base + 44) = some (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64))
  fetch3 : (program base).fetchMem m (base + 48) = some (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48))
  fetch4 : (program base).fetchMem m (base + 52) = some (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32))
  fetch5 : (program base).fetchMem m (base + 56) = some (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16))
  finalPair : (program base).fetchMem m (base + 60) = some (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96))
  ret : (program base).fetchMem m (base + 64) = some (.ret .lr)

def RestoreReady (base : BitVec 64) (s : State) : Prop :=
  s.spAligned = true ∧
  (∀ n : Nat, n < 12 → s.mem.canRead (s.sp + BitVec.ofNat 64 (8*n)) 8 = true) ∧
  RestoreImage base s.mem

def OutOfWrites (s : State) (a : BitVec 64) : Prop :=
  let q := s.readReg64 .x0 + 616
  (a.toNat < q.toNat ∨ q.toNat + 32 ≤ a.toNat) ∧
  (a.toNat < s.sp.toNat - 416 ∨ s.sp.toNat ≤ a.toNat)

structure FrameSeparated (base : BitVec 64) (s : State) : Prop where
  stack : ∀ n < 12, ∀ i < 8, OutOfWrites s (s.sp + BitVec.ofNat 64 (8*n) + BitVec.ofNat 64 i)
  code : ∀ off : Nat, off = 40 ∨ off = 44 ∨ off = 48 ∨ off = 52 ∨ off = 56 ∨ off = 60 ∨ off = 64 →
    ∀ i < 4, OutOfWrites s (base + BitVec.ofNat 64 off + BitVec.ofNat 64 i)

def saveOther (base : BitVec 64) (s : State) (off : BitVec 64) (a b : Reg) : State :=
  (program base).evalInst (.stp .W64 a b (.Offset .sp off)) s

def saveTail (base : BitVec 64) (s : State) : State :=
  let v := (program base).evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) s
  let v := saveOther base v 16 (.gpr 19) (.gpr 20)
  let v := saveOther base v 32 (.gpr 21) (.gpr 22)
  let v := saveOther base v 48 (.gpr 23) (.gpr 24)
  let v := saveOther base v 64 (.gpr 25) (.gpr 26)
  saveOther base v 80 (.gpr 27) (.gpr 28)

def savePrologue (base : BitVec 64) (s : State) : State :=
  saveTail base ((program base).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) s)

structure SaveTailImage (base : BitVec 64) (m : Memory) : Prop where
  fp : (program base).fetchMem m (base + 4) = some (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false)
  save1 : (program base).fetchMem m (base + 8) = some (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16))
  save2 : (program base).fetchMem m (base + 12) = some (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32))
  save3 : (program base).fetchMem m (base + 16) = some (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48))
  save4 : (program base).fetchMem m (base + 20) = some (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64))
  save5 : (program base).fetchMem m (base + 24) = some (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80))
structure SaveImage (base : BitVec 64) (m : Memory) : Prop where
  first : (program base).fetchMem m base = some (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96)))
  tail : SaveTailImage base m

end Quic.TlsHash.ARM64
