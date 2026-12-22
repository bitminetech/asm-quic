import Proofs.QuicDeriveKeysRISCV64Ready
noncomputable section
namespace Quic.DeriveKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.DeriveKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine} {k : Part} {done : List UInt8}

def ivLog (base : Address) := [quiet base 56,quiet base 58,quiet base 62,quiet base 66,quiet base 68,quiet base 70,quiet base 72,quiet base 74,quiet base 78]

theorem ivPath (e : Entry p base s perm) (h : Held p base s t done)
    (pos : At p base s t 56) :
    ∃ u, Path base t (ivLog base) u ∧ Ready p base s u .iv done := by
  let t1 := set t (offset base 58) 10 (srcPtr s)
  have r1 : HasWord t 9 (srcPtr s) := by
    exact h.src
  obtain ⟨p1,a1⟩ := pos.move e r1 (valid 9 (by decide)) 10 (valid 10 (by decide)) site56
  let t2 := set t1 (offset base 62) 11 (offset base 58 + 4096)
  obtain ⟨p2,a2⟩ := a1.upper e site58
  let t3 := set t2 (offset base 66) 11 (atByte (base+4150) 8)
  have r3 : HasWord t2 11 (offset base 58 + 4096) := by
    exact wrote _ _ _ _ (by decide)
  obtain ⟨p3,a3⟩ := a2.addi e r3 (.inr (valid 11 (by decide))) 11 (valid 11 (by decide)) (4) site62
  have val3 : (offset base 58 + 4096 : Address) + sign_extend (m:=64) (4 : BitVec 12) = (atByte (base+4150) 8 : Address) := by
    simp only [atByte,offset,BitVec.add_assoc];rfl
  rw [val3] at p3 a3
  let t4 := set t3 (offset base 68) 12 (7)
  obtain ⟨p4,a4⟩ := a3.addi e (zero t3) (.inl rfl) 12 (valid 12 (by decide)) (7) site66
  have val4 : (0 : Address) + sign_extend (m:=64) (7 : BitVec 12) = (7 : Address) := rfl
  rw [val4] at p4 a4
  let t5 := set t4 (offset base 70) 13 (0)
  obtain ⟨p5,a5⟩ := a4.addi e (zero t4) (.inl rfl) 13 (valid 13 (by decide)) (0) site68
  have val5 : (0 : Address) + sign_extend (m:=64) (0 : BitVec 12) = (0 : Address) := rfl
  rw [val5] at p5 a5
  let t6 := set t5 (offset base 72) 14 (0)
  obtain ⟨p6,a6⟩ := a5.addi e (zero t5) (.inl rfl) 14 (valid 14 (by decide)) (0) site70
  have val6 : (0 : Address) + sign_extend (m:=64) (0 : BitVec 12) = (0 : Address) := rfl
  rw [val6] at p6 a6
  let t7 := set t6 (offset base 74) 15 (12)
  obtain ⟨p7,a7⟩ := a6.addi e (zero t6) (.inl rfl) 15 (valid 15 (by decide)) (12) site72
  have val7 : (0 : Address) + sign_extend (m:=64) (12 : BitVec 12) = (12 : Address) := rfl
  rw [val7] at p7 a7
  let t8 := set t7 (offset base 78) 16 (atByte (dstPtr s) 16)
  have r8 : HasWord t7 18 (dstPtr s) := by
    iterate 7 refine HasWord.keep ?_ (by decide)
    exact h.dst
  obtain ⟨p8,a8⟩ := a7.addi e r8 (.inr (valid 18 (by decide))) 16 (valid 16 (by decide)) (16) site74
  have val8 : (dstPtr s : Address) + sign_extend (m:=64) (16 : BitVec 12) = (atByte (dstPtr s) 16 : Address) := rfl
  rw [val8] at p8 a8
  have call := a8.expandCall e site78 (by simp only [expandPC,offset,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl)
  refine ⟨expanded base 82 t8,p1.trans (p2.trans (p3.trans (p4.trans (p5.trans (p6.trans (p7.trans (p8.trans (call)))))))),
    ⟨?_,?_,?_,?_,h.slots,?_⟩,read_put _ _ _,(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change HasWord (expanded base 82 t8) 2 (stack s)
    refine expandedWord ?_ (by decide)
    iterate 8 refine HasWord.keep ?_ (by decide)
    exact h.sp
  · change HasWord (expanded base 82 t8) 9 (srcPtr s)
    refine expandedWord ?_ (by decide)
    iterate 8 refine HasWord.keep ?_ (by decide)
    exact h.src
  · change HasWord (expanded base 82 t8) 18 (dstPtr s)
    refine expandedWord ?_ (by decide)
    iterate 8 refine HasWord.keep ?_ (by decide)
    exact h.dst
  · unfold expanded t8 t7 t6 t5 t4 t3 t2 t1 set stage
    repeat apply Native.initialized_put
    exact h.init
  · exact h.progress
  · exact frame_put (frame_put (frame_put (stageFrame a8 _) .nextPC _ rfl) .x1 _ rfl) .PC _ rfl
  · change HasWord (expanded base 82 t8) 10 (srcPtr s)
    refine expandedWord ?_ (by decide)
    iterate 7 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · change HasWord (expanded base 82 t8) 11 (atByte (base+4150) 8)
    refine expandedWord ?_ (by decide)
    iterate 5 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · change HasWord (expanded base 82 t8) 12 (7)
    refine expandedWord ?_ (by decide)
    iterate 4 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · change HasWord (expanded base 82 t8) 13 (0)
    refine expandedWord ?_ (by decide)
    iterate 3 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · change HasWord (expanded base 82 t8) 14 (0)
    refine expandedWord ?_ (by decide)
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · change HasWord (expanded base 82 t8) 15 (12)
    refine expandedWord ?_ (by decide)
    iterate 1 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · change HasWord (expanded base 82 t8) 16 (atByte (dstPtr s) 16)
    refine expandedWord ?_ (by decide)
    exact wrote _ _ _ _ (by decide)

end Quic.DeriveKeys.RISCV64
