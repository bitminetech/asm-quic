import Proofs.QuicInitialDeriveRISCV64Copy
noncomputable section
namespace Quic.InitialDerive.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



structure Counted (p : Placement) (base : Address) (s t : RAMMachine) (src : Address)
    (off k n : Nat) : Prop where
  pos : At p base s t off
  held : Held p s t
  dst : HasWord t 10 (offset (stack s) k)
  fromAddr : HasWord t 11 src
  count : rd p t (slot s 50) = BitVec.ofNat 64 n

def saltDispatchLog (base : Address) := [quiet base 68,quiet base 72,quiet base 74,quiet base 76,quiet base 78]

theorem saltDispatch (r : Counted p base s t src 68 k n) (al : src.toNat%8 = 0) (ok : k%8 = 0) (e : Entry p base s perm) :
    ∃ u, Path base t (saltDispatchLog base) u ∧ ForCopy p base s u src k n 82 ∧ u.mem = t.mem := by
  obtain ⟨p68,a72⟩ := r.pos.orReg e r.dst r.fromAddr (.inr (valid 10 (by decide))) (.inr (valid 11 (by decide)))
    12 (valid 12 (by decide)) site68
  have h72 := heldSet a72 r.held (by decide)
  obtain ⟨p72,a74⟩ := a72.andi e (written a72 (by decide)) (valid 12 (by decide)) 7 site72
  have val : (offset (stack s) k ||| src) &&& sign_extend (m:=64) (7 : BitVec 12) = 0 := by
    change (offset (stack s) k ||| src) &&& 7#64 = 0
    have align := alignedOffset _ (show (stack s).toNat%8 = 0 by have := (floor e).aligned;omega) k ok
    rw [BitVec.and_or_distrib_right,mask _ al,mask _ align];rfl
  rw [val] at p72 a74
  have h74 := heldSet a74 h72 (by decide)
  obtain ⟨p74,a76⟩ := a74.branch e (written a74 (by decide)) (.inr (valid 12 (by decide)))
    (zero _) (.inl rfl) .ne 12 site74 (dest:=86) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,ne_eq,not_true_eq_false,decide_false,if_false] at p74 a76
  obtain ⟨p76,a78⟩ := a76.addi e h74.skip.sp (.inr (valid 2 (by decide))) 12 (valid 12 (by decide)) 400 site76
  have h78 := heldSet a78 h74.skip (by decide)
  have eq : offset base 78 + (-3038 : BitVec 21).signExtend 64 = copyPC base := by
    change base + 78 + (-3038 : Address) = base-2960
    bv_omega
  obtain ⟨p78,pc,ra,f⟩ := a78.call e (-3038) site78 eq (subEven (i:=2960) e (by decide))
  refine ⟨_,p68.trans (p72.trans (p74.trans (p76.trans p78))),⟨pc,ra,h78.call,f,?_,?_,
    (written a78 (by decide)).call (by decide),r.count⟩,rfl⟩
  · exact (carried a78 (carried a74 (carried a72 r.dst (by decide)) (by decide)).skip (by decide)).call (by decide)
  · exact (carried a78 (carried a74 (carried a72 r.fromAddr (by decide)) (by decide)).skip (by decide)).call (by decide)

def cidDispatchLog (base : Address) := [quiet base 158,quiet base 162,quiet base 164,quiet base 166,quiet base 168]

theorem cidDispatch (r : Counted p base s t src 158 k n) (al : src.toNat%8 = 0) (ok : k%8 = 0) (e : Entry p base s perm) :
    ∃ u, Path base t (cidDispatchLog base) u ∧ ForCopy p base s u src k n 172 ∧ u.mem = t.mem := by
  obtain ⟨p158,a162⟩ := r.pos.orReg e r.dst r.fromAddr (.inr (valid 10 (by decide))) (.inr (valid 11 (by decide)))
    12 (valid 12 (by decide)) site158
  have h162 := heldSet a162 r.held (by decide)
  obtain ⟨p162,a164⟩ := a162.andi e (written a162 (by decide)) (valid 12 (by decide)) 7 site162
  have val : (offset (stack s) k ||| src) &&& sign_extend (m:=64) (7 : BitVec 12) = 0 := by
    change (offset (stack s) k ||| src) &&& 7#64 = 0
    have align := alignedOffset _ (show (stack s).toNat%8 = 0 by have := (floor e).aligned;omega) k ok
    rw [BitVec.and_or_distrib_right,mask _ al,mask _ align];rfl
  rw [val] at p162 a164
  have h164 := heldSet a164 h162 (by decide)
  obtain ⟨p164,a166⟩ := a164.branch e (written a164 (by decide)) (.inr (valid 12 (by decide)))
    (zero _) (.inl rfl) .ne 12 site164 (dest:=176) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,ne_eq,not_true_eq_false,decide_false,if_false] at p164 a166
  obtain ⟨p166,a168⟩ := a166.addi e h164.skip.sp (.inr (valid 2 (by decide))) 12 (valid 12 (by decide)) 400 site166
  have h168 := heldSet a168 h164.skip (by decide)
  have eq : offset base 168 + (-3128 : BitVec 21).signExtend 64 = copyPC base := by
    change base + 168 + (-3128 : Address) = base-2960
    bv_omega
  obtain ⟨p168,pc,ra,f⟩ := a168.call e (-3128) site168 eq (subEven (i:=2960) e (by decide))
  refine ⟨_,p158.trans (p162.trans (p164.trans (p166.trans p168))),⟨pc,ra,h168.call,f,?_,?_,
    (written a168 (by decide)).call (by decide),r.count⟩,rfl⟩
  · exact (carried a168 (carried a164 (carried a162 r.dst (by decide)) (by decide)).skip (by decide)).call (by decide)
  · exact (carried a168 (carried a164 (carried a162 r.fromAddr (by decide)) (by decide)).skip (by decide)).call (by decide)

end Quic.InitialDerive.RISCV64
