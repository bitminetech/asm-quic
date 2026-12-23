import Proofs.QuicUnprotectRISCV64Align
import Proofs.QuicUnprotectRISCV64Copy

noncomputable section
namespace Quic.Unprotect.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within Stack Delta inside plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.HeapFree.RISCV64 (Condition)

theorem atByteStore {d : BitVec 8} :
    (view p (store p t next a 1 d)).byteAt a = d := by
  change ((patch (stage t next) (p.physical a) 1 d).mem[(p.physical a).toNat]?).getD 0 = d
  simp [patch,show List.range 1 = [0] by decide,patchRAM_at]

def fastLog (base : Address) := [quiet base 86,quiet base 88]

theorem setup (e : Entry p base s perm) (h : Armed p s t) (pos : At p base s t 86) :
    ∃ u, Path base t (fastLog base) u ∧ ForCopy p base s u := by
  obtain ⟨p86,a88⟩ := pos.addi e h.sp (.inr (valid 2 (by decide))) 12 (valid 12 (by decide)) 112 site86
  have eq : offset base (86+2) + ((-4552 : BitVec 21).signExtend 64) = copyPC base := by
    unfold offset copyPC
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have al : (copyPC base).toNat%2 = 0 := by
    have := e.aligned
    simp [copyPC,BitVec.toNat_sub];omega
  obtain ⟨p88,pc,ra,fr⟩ := a88.call e (-4552) site88 eq al
  exact ⟨_,p86.trans p88,pc,ra,
    ⟨⟨((carried a88 h.sp (by decide)).call (by decide)),
      ((carried a88 h.key (by decide)).call (by decide)),
      ((carried a88 h.packet (by decide)).call (by decide)),
      ((carried a88 h.off (by decide)).call (by decide)),
      ((carried a88 h.scratch (by decide)).call (by decide)),h.slots,
      initializedCall (initializedSet h.init),h.same,
      ((carried a88 h.dst (by decide)).call (by decide)),
      ((carried a88 h.src (by decide)).call (by decide))⟩,h.count⟩,fr,
    (written a88 (by decide)).call (by decide)⟩

def resumeLog (base : Address) (s : RAMMachine) := [touch base 92 false (slot s 15) 8,quiet base 94]

theorem resume (e : Entry p base s perm) (h : Sampled p s t) (pos : At p base s t 92) :
    ∃ u, Path base t (resumeLog base s) u ∧ At p base s u 142 ∧ Sampled p s u := by
  have obs : observe (offset base 92) 92 t = touch base 92 false (slot s 15) 8 := by
    simp only [observe,reg2 h.sp];rfl
  obtain ⟨p92,a94⟩ := pos.load8 e h.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide))
    120 site92 (d:=slot s 15) rfl (slotGrant e (by decide)) (slotAligned e (by decide))
  rw [obs] at p92
  obtain ⟨p94,a142⟩ := a94.go (dest:=142) e 48 site94 (by unfold offset;rw [BitVec.add_assoc];rfl) (by decide)
  exact ⟨_,p92.trans p94,a142,
    ((carried a94 h.sp (by decide)).jump),
    ((carried a94 h.key (by decide)).jump),
    ((carried a94 h.packet (by decide)).jump),
    ((carried a94 h.off (by decide)).jump),
    ((carried a94 h.scratch (by decide)).jump),
    h.slots,initializedJump (initializedSet h.init),h.copied⟩

def slowLog (base : Address) (s : RAMMachine) :=
  [touch base 96 false (slot s 14) 8,quiet base 98,quiet base 102,quiet base 104]

theorem slow (e : Entry p base s perm) (h : Armed p s t) (pos : At p base s t 96)
    (unaligned : (pointers s).source.toNat % 8 ≠ 0) :
    ∃ u, Path base t (slowLog base s) u ∧ At p base s u 124 ∧ Armed p s u ∧ HasWord u 12 16 := by
  have obs : observe (offset base 96) 96 t = touch base 96 false (slot s 14) 8 := by
    simp only [observe,reg2 h.sp];rfl
  obtain ⟨p96,a98⟩ := pos.load8 e h.sp (.inr (valid 2 (by decide))) 12 (valid 12 (by decide))
    112 site96 (d:=slot s 14) rfl (slotGrant e (by decide)) (slotAligned e (by decide))
  have len : mappedBytes (view p t) (slot s 14) 8 = 16 := h.count
  rw [len] at p96 a98
  rw [obs] at p96
  obtain ⟨p98,a102⟩ := a98.orReg e (carried a98 h.dst (by decide)) (carried a98 h.src (by decide))
    (.inr (valid 10 (by decide))) (.inr (valid 11 (by decide))) 13 (valid 13 (by decide)) site98
  obtain ⟨p102,a104⟩ := a102.andi e (written a102 (by decide)) (valid 13 (by decide)) 7 site102
  obtain ⟨p104,a124⟩ := a104.branch (dest:=124) e (written a104 (by decide)) (.inr (valid 13 (by decide)))
    (zero _) (.inl rfl) .ne 20 site104 (by unfold offset;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [branchTest e,decide_eq_true unaligned,if_true] at p104 a124
  exact ⟨_,p96.trans (p98.trans (p102.trans p104)),a124,
    ⟨⟨((carried a104 (carried a102 (carried a98 h.sp (by decide)) (by decide)) (by decide)).jump),
      ((carried a104 (carried a102 (carried a98 h.key (by decide)) (by decide)) (by decide)).jump),
      ((carried a104 (carried a102 (carried a98 h.packet (by decide)) (by decide)) (by decide)).jump),
      ((carried a104 (carried a102 (carried a98 h.off (by decide)) (by decide)) (by decide)).jump),
      ((carried a104 (carried a102 (carried a98 h.scratch (by decide)) (by decide)) (by decide)).jump),h.slots,
      initializedJump (initializedSet (initializedSet (initializedSet h.init))),h.same,
      ((carried a104 (carried a102 (carried a98 h.dst (by decide)) (by decide)) (by decide)).jump),
      ((carried a104 (carried a102 (carried a98 h.src (by decide)) (by decide)) (by decide)).jump)⟩,h.count⟩,
    ((carried a104 (carried a102 (written a98 (by decide)) (by decide)) (by decide)).jump)⟩

end Quic.Unprotect.RISCV64
