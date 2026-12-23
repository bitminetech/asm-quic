import Proofs.QuicInitialInstallRISCV64Scratch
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


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.HkdfExtract (plus)

open Quic.InstallKeys (Direction)
open Quic.InstallKeys.RISCV64 (wordRead)
variable {d : Direction} {done : List UInt8}


structure Counted (p : Placement) (base : Address) (s t : RAMMachine) (done : List UInt8)
    (d : Direction) (off : Nat) : Prop where
  pos : At p base s t off
  held : Held p base s t done
  dst : HasWord t 10 (target base s d)
  fromAddr : HasWord t 11 (source p base s d)
  count : rd p t (slot s 26) = 48

def rxDispatchLog (base : Address) := [quiet base 74,quiet base 78,quiet base 80,quiet base 82,quiet base 84]

theorem rxDispatch (r : Counted p base s t done d 74) (e : Entry p base s perm) :
    ∃ u, Path base t (rxDispatchLog base) u ∧ ForCopy p base s u done d 88 ∧ u.mem = t.mem := by
  obtain ⟨p74,a78⟩ := r.pos.orReg e r.dst r.fromAddr (.inr (valid 10 (by decide))) (.inr (valid 11 (by decide)))
    12 (valid 12 (by decide)) site74
  have h78 := heldSet a78 r.held (by decide)
  obtain ⟨p78,a80⟩ := a78.andi e (written a78 (by decide)) (valid 12 (by decide)) 7 site78
  have val : (target base s d ||| source p base s d) &&& sign_extend (m:=64) (7 : BitVec 12) = 0 := by
    change (target base s d ||| source p base s d) &&& 7#64 = 0
    have align : (target base s d).toNat%8 = 0 := e.buffers.aligned e.connAligned d
    have al : (source p base s d).toNat%8 = 0 := keyAligned (i:=2160) (total e) (by decide) (by decide) _ _
    rw [BitVec.and_or_distrib_right,mask _ al,mask _ align];rfl
  rw [val] at p78 a80
  have h80 := heldSet a80 h78 (by decide)
  obtain ⟨p80,a82⟩ := a80.branch e (written a80 (by decide)) (.inr (valid 12 (by decide)))
    (zero _) (.inl rfl) .ne 12 site80 (dest:=92) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,ne_eq,not_true_eq_false,decide_false,if_false] at p80 a82
  obtain ⟨p82,a84⟩ := a82.addi e h80.skip.sp (.inr (valid 2 (by decide))) 12 (valid 12 (by decide)) 208 site82
  have h84 := heldSet a84 h80.skip (by decide)
  have eq : offset base 84 + (-44212 : BitVec 21).signExtend 64 = copyPC base := by
    change base + 84 + (-44212 : Address) = base-44128
    bv_omega
  obtain ⟨p84,pc,ra,f⟩ := a84.call e (-44212) site84 eq (by have := e.aligned;simp [copyPC,BitVec.toNat_sub];omega)
  refine ⟨_,p74.trans (p78.trans (p80.trans (p82.trans p84))),⟨pc,ra,h84.call,f,?_,?_,
    (written a84 (by decide)).call (by decide),r.count⟩,rfl⟩
  · exact (carried a84 (carried a80 (carried a78 r.dst (by decide)) (by decide)).skip (by decide)).call (by decide)
  · exact (carried a84 (carried a80 (carried a78 r.fromAddr (by decide)) (by decide)).skip (by decide)).call (by decide)

def txDispatchLog (base : Address) := [quiet base 164,quiet base 168,quiet base 170,quiet base 172,quiet base 174]

theorem txDispatch (r : Counted p base s t done d 164) (e : Entry p base s perm) :
    ∃ u, Path base t (txDispatchLog base) u ∧ ForCopy p base s u done d 178 ∧ u.mem = t.mem := by
  obtain ⟨p164,a168⟩ := r.pos.orReg e r.dst r.fromAddr (.inr (valid 10 (by decide))) (.inr (valid 11 (by decide)))
    12 (valid 12 (by decide)) site164
  have h168 := heldSet a168 r.held (by decide)
  obtain ⟨p168,a170⟩ := a168.andi e (written a168 (by decide)) (valid 12 (by decide)) 7 site168
  have val : (target base s d ||| source p base s d) &&& sign_extend (m:=64) (7 : BitVec 12) = 0 := by
    change (target base s d ||| source p base s d) &&& 7#64 = 0
    have align : (target base s d).toNat%8 = 0 := e.buffers.aligned e.connAligned d
    have al : (source p base s d).toNat%8 = 0 := keyAligned (i:=2160) (total e) (by decide) (by decide) _ _
    rw [BitVec.and_or_distrib_right,mask _ al,mask _ align];rfl
  rw [val] at p168 a170
  have h170 := heldSet a170 h168 (by decide)
  obtain ⟨p170,a172⟩ := a170.branch e (written a170 (by decide)) (.inr (valid 12 (by decide)))
    (zero _) (.inl rfl) .ne 12 site170 (dest:=182) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,ne_eq,not_true_eq_false,decide_false,if_false] at p170 a172
  obtain ⟨p172,a174⟩ := a172.addi e h170.skip.sp (.inr (valid 2 (by decide))) 12 (valid 12 (by decide)) 208 site172
  have h174 := heldSet a174 h170.skip (by decide)
  have eq : offset base 174 + (-44302 : BitVec 21).signExtend 64 = copyPC base := by
    change base + 174 + (-44302 : Address) = base-44128
    bv_omega
  obtain ⟨p174,pc,ra,f⟩ := a174.call e (-44302) site174 eq (by have := e.aligned;simp [copyPC,BitVec.toNat_sub];omega)
  refine ⟨_,p164.trans (p168.trans (p170.trans (p172.trans p174))),⟨pc,ra,h174.call,f,?_,?_,
    (written a174 (by decide)).call (by decide),r.count⟩,rfl⟩
  · exact (carried a174 (carried a170 (carried a168 r.dst (by decide)) (by decide)).skip (by decide)).call (by decide)
  · exact (carried a174 (carried a170 (carried a168 r.fromAddr (by decide)) (by decide)).skip (by decide)).call (by decide)

end Quic.InitialInstall.RISCV64
