import Proofs.QuicFinishedMacRISCV64Init
import Proofs.QuicFinishedMacRISCV64Upper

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



structure Ready (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (expandPC base)
  ra : t.regs.get? .x1 = some (offset base 88)
  held : Held p s t
  headers : Headers p s t
  frame : Frame s t (writes p s)
  key : HasWord t 10 (secret s)
  literal : HasWord t 11 (base+14647)
  len : HasWord t 12 8
  ctx : HasWord t 13 0
  cnt : HasWord t 14 0
  size : HasWord t 15 32
  dst : HasWord t 16 (offset (bottom s) 1656)

def setupLog (base : Address) := [quiet base 60,quiet base 62,quiet base 66,quiet base 70,
  quiet base 72,quiet base 74,quiet base 76,quiet base 80,quiet base 84]

theorem setup (e : Entry p base s perm) (a60 : At p base s t 60) (h : Held p s t)
    (hdr : Headers p s t) : ∃ u, Path base t (setupLog base) u ∧ Ready p base s u := by
  obtain ⟨p60,a62⟩ := a60.addReg e (zero _) h.arg (.inl rfl) (.inr (valid 19 (by decide)))
    10 (valid 10 (by decide)) site60
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p60 a62
  have h62 := heldSet a62 h (by decide)
  obtain ⟨p62,a66⟩ := a62.upper e site62
  have h66 := heldSet a66 h62 (by decide)
  obtain ⟨p66,a70⟩ := a66.addi e (written a66 (by decide)) (.inr (valid 11 (by decide)))
    11 (valid 11 (by decide)) (-1799) site66
  have lit : offset base 62 + 16384 + sign_extend (m:=64) (-1799 : BitVec 12) = base+14647 := by
    change base + 62 + 16384 + (-1799 : Address) = base+14647
    bv_omega
  rw [lit] at p66 a70
  have h70 := heldSet a70 h66 (by decide)
  obtain ⟨p70,a72⟩ := a70.addi e (zero _) (.inl rfl) 12 (valid 12 (by decide)) 8 site70
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p70 a72
  have h72 := heldSet a72 h70 (by decide)
  obtain ⟨p72,a74⟩ := a72.addi e (zero _) (.inl rfl) 13 (valid 13 (by decide)) 0 site72
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p72 a74
  have h74 := heldSet a74 h72 (by decide)
  obtain ⟨p74,a76⟩ := a74.addi e (zero _) (.inl rfl) 14 (valid 14 (by decide)) 0 site74
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p74 a76
  have h76 := heldSet a76 h74 (by decide)
  obtain ⟨p76,a80⟩ := a76.addi e (zero _) (.inl rfl) 15 (valid 15 (by decide)) 32 site76
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p76 a80
  have h80 := heldSet a80 h76 (by decide)
  obtain ⟨p80,a84⟩ := a80.addi e h80.sp (.inr (valid 2 (by decide))) 16 (valid 16 (by decide)) 136 site80
  have dest : stack s + sign_extend (m:=64) (136 : BitVec 12) = offset (bottom s) 1656 := by
    rw [← stackAt];exact offsetPlus _ 1520 136
  rw [dest] at p80 a84
  have h84 := heldSet a84 h80 (by decide)
  have destPC : offset base 84 + (-15412 : BitVec 21).signExtend 64 = expandPC base := by
    change base + 84 + (-15412 : Address) = base - 15328
    bv_omega
  obtain ⟨p84,pc,ra,f⟩ := a84.call e (-15412) site84 destPC (subEven (i:=15328) e (by decide))
  refine ⟨_,p60.trans (p62.trans (p66.trans (p70.trans (p72.trans (p74.trans (p76.trans (p80.trans p84))))))),
    pc,ra,h84.call,⟨hdr.salt,hdr.ikm⟩,f,?_,?_,?_,?_,?_,?_,?_⟩
  · refine HasWord.call ?_ (by decide)
    exact carried a84 (carried a80 (carried a76 (carried a74 (carried a72 (carried a70 (carried a66 (written a62 (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
  · refine HasWord.call ?_ (by decide)
    exact carried a84 (carried a80 (carried a76 (carried a74 (carried a72 (written a70 (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
  · refine HasWord.call ?_ (by decide)
    exact carried a84 (carried a80 (carried a76 (carried a74 (written a72 (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
  · refine HasWord.call ?_ (by decide)
    exact carried a84 (carried a80 (carried a76 (written a74 (by decide)) (by decide)) (by decide)) (by decide)
  · refine HasWord.call ?_ (by decide)
    exact carried a84 (carried a80 (written a76 (by decide)) (by decide)) (by decide)
  · refine HasWord.call ?_ (by decide)
    exact carried a84 (written a80 (by decide)) (by decide)
  · refine HasWord.call ?_ (by decide)
    exact written a84 (by decide)

end Quic.FinishedMac.RISCV64
