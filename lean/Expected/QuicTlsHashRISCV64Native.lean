import Expected.QuicTlsHashRISCV64Execution

noncomputable section
namespace Quic.TlsHash.RISCV64.Native
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Quic.RISCV64.LinuxRAM

def inside (a start : Addr) (n : Nat) := start.toNat ≤ a.toNat ∧ a.toNat < start.toNat + n

def scope (p : Placement) (base : Addr) (m : Machine) : Scope :=
  let writes := fun a => inside a (stackPointer m - 592) 480 ∨ inside a (tlsPointer m + 616) 32
  ⟨p,m,fun a => (inside a (tlsPointer m + 704) 7464 ∨
    inside a (target .current base) Crypto.RISCV64.image.size) ∨ writes a,
    writes,target .current base,fun i => ¬ allowedWrites p m i⟩

def Initialized (m : Machine) :=
  ∀ r : Register, r ≠ .PC → r ≠ .nextPC → ¬ IsSystemRegister r → ∃ v, m.regs.get? r = some v

abbrev Rights := Addr → Option Arm64.Perm

structure Entry (p : Placement) (base : Addr) (m : Machine) (perm : Rights) : Prop
    extends EntryConditions p .current base m where
  initialized : Initialized m
  environment : Platform (scope p base m)
  shaAligned : (target .current base).toNat % 8 = 0
  shaExtent : (target .current base).toNat + Crypto.RISCV64.image.size ≤ 2^64
  shaLoaded : ∀ i < Crypto.RISCV64.image.size,
    (view p m).byteAt (target .current base + BitVec.ofNat 64 i) = Crypto.RISCV64.image[i]!.toBitVec
  shaSeparate : ∀ i < Crypto.RISCV64.image.size,
    ¬ allowedWrites p m (p.physical (target .current base + BitVec.ofNat 64 i)).toNat
  reads : ∀ f a, (scope p base m).read a → (Arm64.Memory.ofFn f perm).canRead a 1 = true
  writes : ∀ f a, (scope p base m).write a → (Arm64.Memory.ofFn f perm).canWrite a 1 = true
  imageRead : ∀ f, (Arm64.Memory.ofFn f perm).canRead (target .current base) Crypto.RISCV64.image.size = true
  textExecute : ∀ f, (Arm64.Memory.ofFn f perm).canExec (target .current base) codeEnd = true
  imageReadOnly : ∀ f, ∀ i < Crypto.RISCV64.image.size,
    let r := (Arm64.Memory.ofFn f perm).perm (target .current base + BitVec.ofNat 64 i)
    (r.w && !r.x) = false

def countAt (p : Placement) (m : Machine) :=
  (mappedBytes (view p m) (tlsPointer m + 704 + 16) 8).toNat

def budget (size : Nat) := 155 + 7*(size % 64) + 5126*(size / 64 + (if size % 64 < 56 then 1 else 2)) +
    (if size % 64 < 56 then 0 else 1)

def Run (p : Placement) (base : Addr) (m : Machine) (pre : List Observation)
    (body : List Access) (post : List Observation) : Prop :=
  ∃ c t out, ObservedReplay .current base m pre c ∧ pre.length = 17 ∧
    (∀ a ∈ body, GrantAt (scope p base m) a) ∧
    FirstReturn c (budget (countAt p m)) body t ∧
    ObservedReplay .current base t post out ∧ post.length = 15 ∧
    out.regs.get? .PC = some (link m) ∧ out.regs.get? .x2 = m.regs.get? .x2 ∧
    out.regs.get? .x10 = some 0 ∧ (∀ i < 13, savedGpr out i = savedGpr m i) ∧
    dataBytes p out (tlsPointer m + 616) 32 = (digest p m (tlsPointer m + 704)).toList ∧
    Quic.TlsHash.RISCV64.Frame m out (allowedWrites p m)

def EqualAt (base : Addr) : Prop :=
  ∀ p a b rightsA rightsB, Entry p base a rightsA → Entry p base b rightsB →
    PublicEquivalent a b → countAt p a = countAt p b →
    ∃ pre body post, Run p base a pre body post ∧ Run p base b pre body post

end Quic.TlsHash.RISCV64.Native
