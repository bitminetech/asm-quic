import Proofs.QuicFinishedMacRISCV64Count

noncomputable section
namespace Quic.FinishedMac.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



theorem mask (z : Address) (h : z.toNat % 8 = 0) : z &&& 7#64 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change z.toNat &&& (2^3-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact h


theorem pairAligned (e : Entry p base s perm) :
    (offset (stack s) 192 ||| (tls s+616)) &&& 7#64 = 0 := by
  have al : (offset (stack s) 192).toNat % 8 = 0 := (floor e).mod8 (i:=192) (by decide) (by decide)
  have src : (tls s + 616).toNat % 8 = 0 := alignedOffset _ e.tlsAligned 616 (by decide)
  rw [BitVec.and_or_distrib_right,mask _ src,mask _ al]
  rfl

structure ReadyCopy (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (copyPC base)
  ra : t.regs.get? .x1 = some (offset base 124)
  held : Resident p s t
  frame : Frame s t (writes p s)
  dst : HasWord t 10 (offset (stack s) 192)
  fromAddr : HasWord t 11 (tls s+616)
  arg : HasWord t 12 (offset (stack s) 384)
  count : rd p t (slot s 48) = 32
  effect : Hashed (bottom s) 1920 (pointers base s) (RISCV64.count p s) (view p s).byteAt (view p t).byteAt

def dispatchLog (base : Address) := [quiet base 110,quiet base 114,quiet base 116,quiet base 118,quiet base 120]

theorem dispatch (r : Counted p base s t) (e : Entry p base s perm) :
    ∃ u, Path base t (dispatchLog base) u ∧ ReadyCopy p base s u := by
  obtain ⟨p110,a114⟩ := r.pos.orReg e r.dst r.fromAddr (.inr (valid 10 (by decide))) (.inr (valid 11 (by decide)))
    12 (valid 12 (by decide)) site110
  have h114 := resSet a114 r.held (by decide)
  obtain ⟨p114,a116⟩ := a114.andi e (written a114 (by decide)) (valid 12 (by decide)) 7 site114
  have val : (offset (stack s) 192 ||| (tls s+616)) &&& sign_extend (m:=64) (7 : BitVec 12) = 0 := pairAligned e
  rw [val] at p114 a116
  have h116 := resSet a116 h114 (by decide)
  obtain ⟨p116,a118⟩ := a116.branch e (written a116 (by decide)) (.inr (valid 12 (by decide)))
    (zero _) (.inl rfl) .ne 12 site116 (dest:=128) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,ne_eq,not_true_eq_false,decide_false,if_false] at p116 a118
  obtain ⟨p118,a120⟩ := a118.addi e h116.skip.sp (.inr (valid 2 (by decide))) 12 (valid 12 (by decide)) 384 site118
  have h120 := resSet a120 h116.skip (by decide)
  have eq : offset base 120 + (-17608 : BitVec 21).signExtend 64 = copyPC base := by
    change base + 120 + (-17608 : Address) = base-17488
    bv_omega
  obtain ⟨p120,pc,ra,f⟩ := a120.call e (-17608) site120 eq (subEven (i:=17488) e (by decide))
  refine ⟨_,p110.trans (p114.trans (p116.trans (p118.trans p120))),pc,ra,h120.call,f,?_,?_,
    (written a120 (by decide)).call (by decide),r.count,r.effect⟩
  · exact (carried a120 (carried a116 (carried a114 r.dst (by decide)) (by decide)).skip (by decide)).call (by decide)
  · exact (carried a120 (carried a116 (carried a114 r.fromAddr (by decide)) (by decide)).skip (by decide)).call (by decide)

end Quic.FinishedMac.RISCV64
