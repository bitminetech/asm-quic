import Proofs.QuicUnprotectRISCV64Sample
import Expected.QuicUnprotectRISCV64Grants
import Proofs.QuicHpCoreRISCV64Equal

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




structure Ready (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (childPC base)
  ra : t.regs.get? .x1 = some (offset base 170)
  key : HasWord t 10 (pointers s).hp.key
  sample : HasWord t 11 (pointers s).hp.sample
  mask : HasWord t 12 (pointers s).hp.mask
  frame : Frame s t (writes p s)
  held : Sampled p s t

def launchLog (base : Address) := [quiet base 142,quiet base 146,quiet base 148,quiet base 152,
  quiet base 156,quiet base 158,quiet base 162,quiet base 166]

theorem launch (e : Entry p base s perm) (h : Sampled p s t) (pos : At p base s t 142) :
    ∃ u, Path base t (launchLog base) u ∧ Ready p base s u := by
  obtain ⟨p142,a146⟩ := pos.addi e h.key (.inr (valid 9 (by decide))) 10 (valid 10 (by decide)) 32 site142
  obtain ⟨p146,a148⟩ := a146.upper e site146
  obtain ⟨p148,a152⟩ := a148.addi e (written a148 (by decide)) (.inr (valid 6 (by decide)))
    6 (valid 6 (by decide)) (-728) site148
  obtain ⟨p152,a156⟩ := a152.addReg e
    (carried a152 (carried a148 (carried a146 h.scratch (by decide)) (by decide)) (by decide))
    (written a152 (by decide)) (.inr (valid 22 (by decide))) (.inr (valid 6 (by decide)))
    11 (valid 11 (by decide)) site152
  obtain ⟨p156,a158⟩ := a156.upper e site156
  obtain ⟨p158,a162⟩ := a158.addi e (written a158 (by decide)) (.inr (valid 6 (by decide)))
    6 (valid 6 (by decide)) (-712) site158
  obtain ⟨p162,a166⟩ := a162.addReg e
    (carried a162 (carried a158 (carried a156 (carried a152 (carried a148 (carried a146 h.scratch (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide))
    (written a162 (by decide)) (.inr (valid 22 (by decide))) (.inr (valid 6 (by decide)))
    12 (valid 12 (by decide)) site162
  have eq : offset base 166 + ((-1254 : BitVec 21).signExtend 64) = childPC base := by
    unfold offset childPC
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have al : (childPC base).toNat%2 = 0 := by
    have := e.aligned
    simp [childPC,BitVec.toNat_sub];omega
  obtain ⟨p166,pc,ra,fr⟩ := a166.call e (-1254) site166 eq al
  exact ⟨_,(p142.trans (p146.trans (p148.trans (p152.trans (p156.trans (p158.trans (p162.trans p166))))))),pc,ra,
    ((carried a166 (carried a162 (carried a158 (carried a156 (carried a152 (carried a148 (written a146 (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)).call (by decide)),
    ((carried a166 (carried a162 (carried a158 (written a156 (by decide)) (by decide)) (by decide)) (by decide)).call (by decide)),
    ((written a166 (by decide)).call (by decide)),fr,
    ((carried a166 (carried a162 (carried a158 (carried a156 (carried a152 (carried a148 (carried a146 h.sp (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)).call (by decide)),
    ((carried a166 (carried a162 (carried a158 (carried a156 (carried a152 (carried a148 (carried a146 h.key (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)).call (by decide)),
    ((carried a166 (carried a162 (carried a158 (carried a156 (carried a152 (carried a148 (carried a146 h.packet (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)).call (by decide)),
    ((carried a166 (carried a162 (carried a158 (carried a156 (carried a152 (carried a148 (carried a146 h.off (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)).call (by decide)),
    ((carried a166 (carried a162 (carried a158 (carried a156 (carried a152 (carried a148 (carried a146 h.scratch (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)).call (by decide)),
    h.slots,(initializedCall (initializedSet (initializedSet (initializedSet (initializedSet (initializedSet (initializedSet (initializedSet h.init)))))))),h.copied⟩

end Quic.Unprotect.RISCV64
