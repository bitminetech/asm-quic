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

def keyLog (base : Address) := [quiet base 28,quiet base 30,quiet base 32,quiet base 34,quiet base 38,quiet base 42,quiet base 44,quiet base 46,quiet base 48,quiet base 50,quiet base 52]

theorem keyPath (e : Entry p base s perm) (h : Pushed p base s t 13) :
    ∃ u, Path base t (keyLog base) u ∧ Ready p base s u .key [] := by
  let t1 := set t (offset base 30) 9 (srcPtr s)
  have r1 : HasWord t 10 (srcPtr s) := by
    exact h.secret
  obtain ⟨p1,a1⟩ := h.pos.move e r1 (valid 10 (by decide)) 9 (valid 9 (by decide)) site28
  let t2 := set t1 (offset base 32) 18 (dstPtr s)
  have r2 : HasWord t1 11 (dstPtr s) := by
    iterate 1 refine HasWord.keep ?_ (by decide)
    exact h.dst
  obtain ⟨p2,a2⟩ := a1.move e r2 (valid 11 (by decide)) 18 (valid 18 (by decide)) site30
  let t3 := set t2 (offset base 34) 10 (srcPtr s)
  have r3 : HasWord t2 9 (srcPtr s) := by
    iterate 1 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  obtain ⟨p3,a3⟩ := a2.move e r3 (valid 9 (by decide)) 10 (valid 10 (by decide)) site32
  let t4 := set t3 (offset base 38) 11 (offset base 34 + 4096)
  obtain ⟨p4,a4⟩ := a3.upper e site34
  let t5 := set t4 (offset base 42) 11 (atByte (base+4150) 0)
  have r5 : HasWord t4 11 (offset base 34 + 4096) := by
    exact wrote _ _ _ _ (by decide)
  obtain ⟨p5,a5⟩ := a4.addi e r5 (.inr (valid 11 (by decide))) 11 (valid 11 (by decide)) (20) site38
  have val5 : (offset base 34 + 4096 : Address) + sign_extend (m:=64) (20 : BitVec 12) = (atByte (base+4150) 0 : Address) := by
    simp only [atByte,offset,BitVec.add_assoc];rfl
  rw [val5] at p5 a5
  let t6 := set t5 (offset base 44) 12 (8)
  obtain ⟨p6,a6⟩ := a5.addi e (zero t5) (.inl rfl) 12 (valid 12 (by decide)) (8) site42
  have val6 : (0 : Address) + sign_extend (m:=64) (8 : BitVec 12) = (8 : Address) := rfl
  rw [val6] at p6 a6
  let t7 := set t6 (offset base 46) 13 (0)
  obtain ⟨p7,a7⟩ := a6.addi e (zero t6) (.inl rfl) 13 (valid 13 (by decide)) (0) site44
  have val7 : (0 : Address) + sign_extend (m:=64) (0 : BitVec 12) = (0 : Address) := rfl
  rw [val7] at p7 a7
  let t8 := set t7 (offset base 48) 14 (0)
  obtain ⟨p8,a8⟩ := a7.addi e (zero t7) (.inl rfl) 14 (valid 14 (by decide)) (0) site46
  have val8 : (0 : Address) + sign_extend (m:=64) (0 : BitVec 12) = (0 : Address) := rfl
  rw [val8] at p8 a8
  let t9 := set t8 (offset base 50) 15 (16)
  obtain ⟨p9,a9⟩ := a8.addi e (zero t8) (.inl rfl) 15 (valid 15 (by decide)) (16) site48
  have val9 : (0 : Address) + sign_extend (m:=64) (16 : BitVec 12) = (16 : Address) := rfl
  rw [val9] at p9 a9
  let t10 := set t9 (offset base 52) 16 (dstPtr s)
  have r10 : HasWord t9 18 (dstPtr s) := by
    iterate 7 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  obtain ⟨p10,a10⟩ := a9.move e r10 (valid 18 (by decide)) 16 (valid 16 (by decide)) site50
  have call := a10.expandCall e site52 (by simp only [expandPC,offset,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl)
  refine ⟨expanded base 56 t10,p1.trans (p2.trans (p3.trans (p4.trans (p5.trans (p6.trans (p7.trans (p8.trans (p9.trans (p10.trans (call)))))))))),
    ⟨?_,?_,?_,?_,h.slots,?_⟩,read_put _ _ _,(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change HasWord (expanded base 56 t10) 2 (stack s)
    refine expandedWord ?_ (by decide)
    iterate 10 refine HasWord.keep ?_ (by decide)
    exact h.sp
  · change HasWord (expanded base 56 t10) 9 (srcPtr s)
    refine expandedWord ?_ (by decide)
    iterate 9 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · change HasWord (expanded base 56 t10) 18 (dstPtr s)
    refine expandedWord ?_ (by decide)
    iterate 8 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · unfold expanded t10 t9 t8 t7 t6 t5 t4 t3 t2 t1 set stage
    repeat apply Native.initialized_put
    exact h.init
  · have keep := pushed e h
    exact keep
  · exact frame_put (frame_put (frame_put (stageFrame a10 _) .nextPC _ rfl) .x1 _ rfl) .PC _ rfl
  · change HasWord (expanded base 56 t10) 10 (srcPtr s)
    refine expandedWord ?_ (by decide)
    iterate 7 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · change HasWord (expanded base 56 t10) 11 (atByte (base+4150) 0)
    refine expandedWord ?_ (by decide)
    iterate 5 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · change HasWord (expanded base 56 t10) 12 (8)
    refine expandedWord ?_ (by decide)
    iterate 4 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · change HasWord (expanded base 56 t10) 13 (0)
    refine expandedWord ?_ (by decide)
    iterate 3 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · change HasWord (expanded base 56 t10) 14 (0)
    refine expandedWord ?_ (by decide)
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · change HasWord (expanded base 56 t10) 15 (16)
    refine expandedWord ?_ (by decide)
    iterate 1 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · change HasWord (expanded base 56 t10) 16 (atByte (dstPtr s) 0)
    rw [show atByte (dstPtr s) 0 = dstPtr s by simp [atByte]]
    refine expandedWord ?_ (by decide)
    exact wrote _ _ _ _ (by decide)

end Quic.DeriveKeys.RISCV64
