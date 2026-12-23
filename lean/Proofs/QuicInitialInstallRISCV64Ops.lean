import Proofs.QuicInitialInstallRISCV64Step

noncomputable section
namespace Quic.InitialInstall.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

variable {off n src dst lhs rhs : Nat} {v x y d : Address} {imm : BitVec 12}

abbrev rx (n : Nat) := r (BitVec.ofNat 5 n)

theorem At.addi (h : At p base s t off) (e : Entry p base s perm)
    (read : HasWord t src v) (known : ReadableReg src) (dst : Nat) (write : ValidReg dst) (imm : BitVec 12)
    (site : Certified off n (.ITYPE (imm, rx src, rx dst, .ADDI))) :
    let u := set t (offset base (off+n)) dst (v + sign_extend (m:=64) imm)
    Path base t [observe (offset base off) off t] u ∧ At p base s u (off+n) := by
  apply h.setReg e site
  exact RISCV64.addi _ _ _ _ _ write (stage_reads _ _ _ known read)

theorem At.andi (h : At p base s t off) (e : Entry p base s perm)
    (read : HasWord t src v) (known : ValidReg src) (imm : BitVec 12)
    (site : Certified off n (.ITYPE (imm, rx src, rx src, .ANDI))) :
    let u := set t (offset base (off+n)) src (v &&& sign_extend (m:=64) imm)
    Path base t [observe (offset base off) off t] u ∧ At p base s u (off+n) := by
  apply h.setReg e site
  exact RISCV64.andi _ _ _ _ _ known (stage_reads _ _ _ (.inr known) read)

theorem At.ori (h : At p base s t off) (e : Entry p base s perm)
    (read : HasWord t src v) (known : ValidReg src) (imm : BitVec 12)
    (site : Certified off n (.ITYPE (imm, rx src, rx src, .ORI))) :
    let u := set t (offset base (off+n)) src (v ||| sign_extend (m:=64) imm)
    Path base t [observe (offset base off) off t] u ∧ At p base s u (off+n) := by
  apply h.setReg e site
  exact RISCV64.ori _ _ _ _ _ known (stage_reads _ _ _ (.inr known) read)

theorem At.addReg (h : At p base s t off) (e : Entry p base s perm)
    (l : HasWord t lhs x) (rgt : HasWord t rhs y) (kl : ReadableReg lhs) (kr : ReadableReg rhs)
    (dst : Nat) (write : ValidReg dst) (site : Certified off n (.RTYPE (rx rhs, rx lhs, rx dst, .ADD))) :
    let u := set t (offset base (off+n)) dst (x + y)
    Path base t [observe (offset base off) off t] u ∧ At p base s u (off+n) := by
  apply h.setReg e site
  exact RISCV64.addReg _ _ _ _ _ _ write (stage_reads _ _ _ kl l) (stage_reads _ _ _ kr rgt)

theorem At.subReg (h : At p base s t off) (e : Entry p base s perm)
    (l : HasWord t lhs x) (rgt : HasWord t rhs y) (kl : ReadableReg lhs) (kr : ReadableReg rhs)
    (dst : Nat) (write : ValidReg dst) (site : Certified off n (.RTYPE (rx rhs, rx lhs, rx dst, .SUB))) :
    let u := set t (offset base (off+n)) dst (x - y)
    Path base t [observe (offset base off) off t] u ∧ At p base s u (off+n) := by
  apply h.setReg e site
  exact RISCV64.subReg _ _ _ _ _ _ write (stage_reads _ _ _ kl l) (stage_reads _ _ _ kr rgt)

theorem At.orReg (h : At p base s t off) (e : Entry p base s perm)
    (l : HasWord t lhs x) (rgt : HasWord t rhs y) (kl : ReadableReg lhs) (kr : ReadableReg rhs)
    (dst : Nat) (write : ValidReg dst) (site : Certified off n (.RTYPE (rx rhs, rx lhs, rx dst, .OR))) :
    let u := set t (offset base (off+n)) dst (x ||| y)
    Path base t [observe (offset base off) off t] u ∧ At p base s u (off+n) := by
  apply h.setReg e site
  exact RISCV64.orReg _ _ _ _ _ _ write (stage_reads _ _ _ kl l) (stage_reads _ _ _ kr rgt)

theorem At.store1 (h : At p base s t off) (e : Entry p base s perm)
    (ptr : HasWord t lhs x) (val : HasWord t rhs y) (kl : ReadableReg lhs) (kr : ReadableReg rhs)
    (imm : BitVec 12) (site : Certified off n (.STORE (imm,rx rhs,rx lhs,1)))
    (addr : x + sign_extend (m:=64) imm = d) (ok : writeAt p s d 1) (al : d.toNat % 1 = 0) :
    let u := RISCV64.store p t (offset base (off+n)) d 1 (y.setWidth (8 * 1))
    Path base t [observe (offset base off) off t] u ∧ At p base s u (off+n) := by
  subst d
  apply h.store e site ok
  exact RISCV64.store1 e (stageFrame h _) imm _ _ x y
    (stage_reads _ _ _ kl ptr) (stage_reads _ _ _ kr val) ok al

theorem At.load1 (h : At p base s t off) (e : Entry p base s perm)
    (ptr : HasWord t src v) (known : ReadableReg src) (dst : Nat) (write : ValidReg dst)
    (imm : BitVec 12) (site : Certified off n (.LOAD (imm,rx src,rx dst,true,1)))
    (addr : v + sign_extend (m:=64) imm = d) (ok : readAt p s d 1) (al : d.toNat % 1 = 0) :
    let u := set t (offset base (off+n)) dst ((mappedBytes (view p t) d 1).zeroExtend 64)
    Path base t [observe (offset base off) off t] u ∧ At p base s u (off+n) := by
  subst d
  apply h.setReg e site
  exact load_byte e (stageFrame h _) imm _ _ v
    (stage_reads _ _ _ known ptr) write ok al

theorem At.store8 (h : At p base s t off) (e : Entry p base s perm)
    (ptr : HasWord t lhs x) (val : HasWord t rhs y) (kl : ReadableReg lhs) (kr : ReadableReg rhs)
    (imm : BitVec 12) (site : Certified off n (.STORE (imm,rx rhs,rx lhs,8)))
    (addr : x + sign_extend (m:=64) imm = d) (ok : writeAt p s d 8) (al : d.toNat % 8 = 0) :
    let u := RISCV64.store p t (offset base (off+n)) d 8 (y.setWidth (8 * 8))
    Path base t [observe (offset base off) off t] u ∧ At p base s u (off+n) := by
  subst d
  apply h.store e site ok
  exact RISCV64.store8 e (stageFrame h _) imm _ _ x y
    (stage_reads _ _ _ kl ptr) (stage_reads _ _ _ kr val) ok al

theorem At.load8 (h : At p base s t off) (e : Entry p base s perm)
    (ptr : HasWord t src v) (known : ReadableReg src) (dst : Nat) (write : ValidReg dst)
    (imm : BitVec 12) (site : Certified off n (.LOAD (imm,rx src,rx dst,false,8)))
    (addr : v + sign_extend (m:=64) imm = d) (ok : readAt p s d 8) (al : d.toNat % 8 = 0) :
    let u := set t (offset base (off+n)) dst (mappedBytes (view p t) d 8)
    Path base t [observe (offset base off) off t] u ∧ At p base s u (off+n) := by
  subst d
  apply h.setReg e site
  exact load_word e (stageFrame h _) imm _ _ v
    (stage_reads _ _ _ known ptr) write ok al

end Quic.InitialInstall.RISCV64
