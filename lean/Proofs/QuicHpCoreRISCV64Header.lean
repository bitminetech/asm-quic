import Proofs.QuicHpCoreRISCV64Read
noncomputable section
namespace Quic.HpCore.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HpCore.Registered
open Quic.HkdfExtract (atByte within Stack Delta inside plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}




def headerLog (base : Address) (s : RAMMachine) :=
  [quiet base 42,
   touch base 44 true (slot s 16) 8,
   quiet base 46,
   touch base 50 true (slot s 14) 8,
   quiet base 52,
   touch base 54 true (slot s 15) 8,
   touch base 56 true (slot s 17) 8,
   touch base 58 true (slot s 18) 8,
   quiet base 60,
   touch base 64 true (slot s 19) 8]

def headerWords (p : Placement) (s : RAMMachine) :=
  (19,40)::(18,0)::(17,0)::(15,24)::(14,40)::(16,16)::counterWords p s

theorem stageHeader (e : Entry p base s perm) (h : Staging p base s t 42 (counterWords p s)) :
    ∃ u, Path base t (headerLog base s) u ∧ Staging p base s u 66 (headerWords p s) := by
  obtain ⟨p42,a42⟩ := h.atPC.addi e (zero _) (.inl rfl) 5 (valid 5 (by decide)) 16 site42
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p42 a42
  have f42 := h.update a42 (by decide) (by decide) (by decide)
  obtain ⟨p44,f44⟩ := f42.storeWord (i:=16) e (written a42 (by decide)) (.inr (valid 5 (by decide))) site44
    (by decide) (by decide) (by simp [counterWords])
  simp only [observe, reg2 f42.sp] at p44
  obtain ⟨p46,a46⟩ := f44.atPC.addi e (zero _) (.inl rfl) 31 (valid 31 (by decide)) 40 site46
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p46 a46
  have f46 := f44.update a46 (by decide) (by decide) (by decide)
  obtain ⟨p50,f50⟩ := f46.storeWord (i:=14) e (written a46 (by decide)) (.inr (valid 31 (by decide))) site50
    (by decide) (by decide) (by simp [counterWords])
  simp only [observe, reg2 f46.sp] at p50
  obtain ⟨p52,a52⟩ := f50.atPC.addi e (zero _) (.inl rfl) 31 (valid 31 (by decide)) 24 site52
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p52 a52
  have f52 := f50.update a52 (by decide) (by decide) (by decide)
  obtain ⟨p54,f54⟩ := f52.storeWord (i:=15) e (written a52 (by decide)) (.inr (valid 31 (by decide))) site54
    (by decide) (by decide) (by simp [counterWords])
  simp only [observe, reg2 f52.sp] at p54
  obtain ⟨p56,f56⟩ := f54.storeWord (i:=17) e (zero _) (.inl rfl) site56
    (by decide) (by decide) (by simp [counterWords])
  simp only [observe, reg2 f54.sp] at p56
  obtain ⟨p58,f58⟩ := f56.storeWord (i:=18) e (zero _) (.inl rfl) site58
    (by decide) (by decide) (by simp [counterWords])
  simp only [observe, reg2 f56.sp] at p58
  obtain ⟨p60,a60⟩ := f58.atPC.addi e (zero _) (.inl rfl) 5 (valid 5 (by decide)) 40 site60
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p60 a60
  have f60 := f58.update a60 (by decide) (by decide) (by decide)
  obtain ⟨p64,f64⟩ := f60.storeWord (i:=19) e (written a60 (by decide)) (.inr (valid 5 (by decide))) site64
    (by decide) (by decide) (by simp [counterWords])
  simp only [observe, reg2 f60.sp] at p64
  exact ⟨_,p42.trans (p44.trans (p46.trans (p50.trans (p52.trans (p54.trans (p56.trans (p58.trans (p60.trans (p64))))))))),f64⟩

#print axioms stageHeader

end Quic.HpCore.RISCV64
