import Proofs.QuicNextRxKeysRISCV64Ready
noncomputable section
namespace Quic.NextRxKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.NextRxKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}



def rxLog (base : Address) := [quiet base 44,quiet base 48,quiet base 52,quiet base 54,
  quiet base 56,quiet base 58,quiet base 62,quiet base 66]

theorem rxPath (e : Entry p base s perm) (h : Held p s t) (mem : same p s t)
    (pos : At p base s t 44) (src : HasWord t 10 (source (pointers base s) (view p s).byteAt)) :
    ∃ u, Path base t (rxLog base) u ∧ First p base s u := by
  let t4 := set t (offset base 48) 11 (offset base 44 + 12288)
  obtain ⟨p4,a4⟩ := pos.upper e site44
  let t5 := set t4 (offset base 52) 11 (base+13983)
  have r5 : HasWord t4 11 (offset base 44 + 12288) := by
    exact wrote _ _ _ _ (by decide)
  obtain ⟨p5,a5⟩ := a4.addi e r5 (.inr (valid 11 (by decide))) 11 (valid 11 (by decide)) (1651) site48
  have val5 : (offset base 44 + 12288 : Address) + sign_extend (m:=64) (1651 : BitVec 12) = (base+13983 : Address) := by
    simp only [atByte,offset,BitVec.add_assoc];rfl
  rw [val5] at p5 a5
  let t6 := set t5 (offset base 54) 12 (7)
  obtain ⟨p6,a6⟩ := a5.addi e (zero t5) (.inl rfl) 12 (valid 12 (by decide)) (7) site52
  have val6 : (0 : Address) + sign_extend (m:=64) (7 : BitVec 12) = (7 : Address) := rfl
  rw [val6] at p6 a6
  let t7 := set t6 (offset base 56) 13 (0)
  obtain ⟨p7,a7⟩ := a6.addi e (zero t6) (.inl rfl) 13 (valid 13 (by decide)) (0) site54
  have val7 : (0 : Address) + sign_extend (m:=64) (0 : BitVec 12) = (0 : Address) := rfl
  rw [val7] at p7 a7
  let t8 := set t7 (offset base 58) 14 (0)
  obtain ⟨p8,a8⟩ := a7.addi e (zero t7) (.inl rfl) 14 (valid 14 (by decide)) (0) site56
  have val8 : (0 : Address) + sign_extend (m:=64) (0 : BitVec 12) = (0 : Address) := rfl
  rw [val8] at p8 a8
  let t9 := set t8 (offset base 62) 15 (32)
  obtain ⟨p9,a9⟩ := a8.addi e (zero t8) (.inl rfl) 15 (valid 15 (by decide)) (32) site58
  have val9 : (0 : Address) + sign_extend (m:=64) (32 : BitVec 12) = (32 : Address) := rfl
  rw [val9] at p9 a9
  let t10 := set t9 (offset base 66) 16 (tmp s)
  have r10 : HasWord t9 2 (stack s) := by
    iterate 6 refine HasWord.keep ?_ (by decide)
    exact h.sp
  obtain ⟨p10,a10⟩ := a9.addi e r10 (.inr (valid 2 (by decide))) 16 (valid 16 (by decide)) 112 site62
  have call := a10.expandCall e site66 (by simp only [expandPC,offset,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl)
  refine ⟨expanded base 70 t10,p4.trans (p5.trans (p6.trans (p7.trans (p8.trans (p9.trans (p10.trans call)))))),
    ⟨?_,?_,?_,h.slots⟩,mem,read_put _ _ _,(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact expandedWord (r10.keep (by decide)) (by decide)
  · refine expandedWord ?_ (by decide)
    iterate 7 refine HasWord.keep ?_ (by decide)
    exact h.owner
  · unfold expanded t10 t9 t8 t7 t6 t5 t4 set stage
    repeat apply Native.initialized_put
    exact h.init
  · exact frame_put (frame_put (frame_put (stageFrame a10 _) .nextPC _ rfl) .x1 _ rfl) .PC _ rfl
  · change HasWord (expanded base 70 t10) 10 (source (pointers base s) (view p s).byteAt)
    refine expandedWord ?_ (by decide)
    iterate 7 refine HasWord.keep ?_ (by decide)
    exact src
  · change HasWord (expanded base 70 t10) 11 (base+13983)
    refine expandedWord ?_ (by decide)
    iterate 5 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · change HasWord (expanded base 70 t10) 12 (7)
    refine expandedWord ?_ (by decide)
    iterate 4 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · change HasWord (expanded base 70 t10) 13 (0)
    refine expandedWord ?_ (by decide)
    iterate 3 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · change HasWord (expanded base 70 t10) 14 (0)
    refine expandedWord ?_ (by decide)
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · change HasWord (expanded base 70 t10) 15 (32)
    refine expandedWord ?_ (by decide)
    iterate 1 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · change HasWord (expanded base 70 t10) 16 (tmp s)
    refine expandedWord ?_ (by decide)
    exact wrote _ _ _ _ (by decide)

def txLog (base : Address) := [quiet base 70,quiet base 72,quiet base 76]

theorem txPath (e : Entry p base s perm) (h : Middle p base s t) :
    ∃ u, Path base t (txLog base) u ∧ Second p base s u := by
  obtain ⟨p1,a1⟩ := h.pos.addi e h.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 112 site70
  obtain ⟨p2,a2⟩ := a1.addi e (h.owner.keep (by decide)) (.inr (valid 9 (by decide)))
    11 (valid 11 (by decide)) 1896 site72
  have call := a2.deriveCall e site76 (by simp only [childPC,offset,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl)
  refine ⟨_,p1.trans (p2.trans call),⟨?_,?_,?_,h.slots⟩,read_put _ _ _,
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),
    frame_put (frame_put (frame_put (stageFrame a2 _) .nextPC _ rfl) .x1 _ rfl) .PC _ rfl,
    ?_,?_,h.progress⟩
  · exact invokedWord ((h.sp.keep (by decide)).keep (by decide)) (by decide)
  · exact invokedWord ((h.owner.keep (by decide)).keep (by decide)) (by decide)
  · unfold invoked set stage
    repeat apply Native.initialized_put
    exact h.init
  · exact invokedWord (carried a2 (written a1 (by decide)) (by decide)) (by decide)
  · exact invokedWord (written a2 (by decide)) (by decide)

end Quic.NextRxKeys.RISCV64
