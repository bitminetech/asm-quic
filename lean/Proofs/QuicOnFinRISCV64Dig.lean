import Proofs.QuicOnFinRISCV64Test

noncomputable section
namespace Quic.OnFin.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.OnFin.Registered
open Quic.HkdfExtract (atByte within plus inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.HeapFree.RISCV64 (Condition branch_effect)
open Quic.FinishedMac (Outside)
open Quic.ExpandLabel (collect collect_eq)
variable {dest : Nat} {d : Address}


def part (s : RAMMachine) (i : Nat) := offset (tls s+616) i

theorem partAligned (e : Entry p base s perm) (hi : i+8 ≤ 32) (al : i%8 = 0) :
    (part s i).toNat % 8 = 0 := by
  have size : (tls s).toNat+8168 ≤ 2^64 := e.buffers.tls.bound
  have := e.tlsAligned
  change (offset (offset (tls s) 616) i).toNat % 8 = 0
  rw [offsetPlus,offset,offset_nat _ _ (by omega)]
  omega

theorem partGrant (e : Entry p base s perm) (hi : i+8 ≤ 32) (al : i%8 = 0) :
    writeAt p s (part s i) 8 :=
  .inr ⟨.inr rfl,i,hi,rfl,partAligned e hi al⟩

theorem partAway (e : Entry p base s perm) (hi : i+8 ≤ 32) (hj : j < 8) :
    ¬within (bottom s) 2112 (offset (part s i) j) := by
  rw [part,offsetPlus]
  change ¬within (bottom s) 2112 (offset (offset (tls s) 616) (i+j))
  rw [offsetPlus]
  exact e.buffers.tls.away (i:=616+(i+j)) (by omega)

theorem value18 (h : HasWord t 18 v) : reg t .x18 = v := by
  change t.regs.get? .x18 = some v at h
  simp [reg,h]

theorem loadPart (e : Entry p base s perm) (h : At p base s t off)
    (ptr : HasWord t 18 (tls s)) (data : Outside (bottom s) 2112 (view p s).byteAt (view p t).byteAt)
    (k : Nat) (hk : ValidReg k) (i : Nat) (hi : i+8 ≤ 32) (al : i%8 = 0)
    (imm : BitVec 12) (site : Certified off 4 (.LOAD (imm,rx 18,rx k,false,8)))
    (addr : tls s + sign_extend (m:=64) imm = part s i)
    (obs : observe (offset base off) off t = touch base off false (part s i) 8) :
    let u := set t (offset base (off+4)) k (rd p s (part s i))
    Path base t [touch base off false (part s i) 8] u ∧ At p base s u (off+4) := by
  obtain ⟨path,pos⟩ := h.load8 e ptr (.inr (valid 18 (by decide))) k hk imm site addr
    (.inl (partGrant e hi al)) (partAligned e hi al)
  have same : mappedBytes (view p t) (part s i) 8 = rd p s (part s i) := by
    apply mapped_agrees
    exact fun j hj => data _ (partAway e hi hj)
  rw [obs,same] at path
  rw [same] at pos
  exact ⟨path,pos⟩

end Quic.OnFin.RISCV64
