import Proofs.QuicOnFinRISCV64Child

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


theorem spillInside (e : Entry p base s perm) (hi : i < 13) (hj : j < 8) :
    within (bottom s) 2112 (offset (slot s i) j) := by
  apply narrow e
  rw [slot,offsetPlus]
  exact (floor e).absolute (by omega)


theorem repairWord (e : Entry p base s perm) (h : At p base s t off)
    (ptr : HasWord t 18 (tls s)) (slots : Slots p s t)
    (r : Restored (tls s+616) (view p s).byteAt (view p u).byteAt (view p t).byteAt i)
    (val : HasWord t k (rd p s (part s i))) (hk : ValidReg k) (hi : i+8 ≤ 32) (al : i%8 = 0)
    (imm : BitVec 12) (site : Certified off 4 (.STORE (imm,rx k,rx 18,8)))
    (addr : tls s + sign_extend (m:=64) imm = part s i)
    (obs : observe (offset base off) off t = touch base off true (part s i) 8) :
    let v := store p t (offset base (off+4)) (part s i) 8 (rd p s (part s i))
    Path base t [touch base off true (part s i) 8] v ∧ At p base s v (off+4) ∧ Slots p s v ∧
      Restored (tls s+616) (view p s).byteAt (view p u).byteAt (view p v).byteAt (i+8) := by
  have grant := partGrant e hi al
  obtain ⟨path,pos⟩ := h.store8 e ptr val (.inr (valid 18 (by decide))) (.inr hk) imm site addr
    grant (partAligned e hi al)
  rw [obs] at path
  refine ⟨path,pos,?_,r.extend e.buffers.fit hi (by omega) ?_ ?_⟩
  · intro j hj
    refine Eq.trans ?_ (slots j hj)
    apply mapped_agrees
    intro l hl
    apply outside e grant
    intro b hb eq
    apply partAway e hi hb
    rw [← eq]
    exact spillInside e hj hl
  · intro j hj
    change (view p _).byteAt (part s i + BitVec.ofNat 64 j) = (view p s).byteAt (part s i + BitVec.ofNat 64 j)
    rw [← mapped_octet _ _ _ hj,← mapped_octet (view p s) _ _ hj,storedWord e grant]
    rfl
  · intro a ha
    apply outside e grant
    intro j hj eq
    apply ha
    rw [eq]
    apply inside _ hj
    change (atByte (tls s+616) i).toNat + 8 ≤ 2^64
    have fit : (tls s+616).toNat + 32 ≤ 2^64 := e.buffers.fit
    rw [indexNat fit (by omega)]
    omega

end Quic.OnFin.RISCV64
