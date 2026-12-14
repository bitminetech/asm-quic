import Proofs.QuicHeapAllocRISCV64Invariant

noncomputable section
namespace Quic.HeapAlloc.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 5400000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers} {m : Bytes}

theorem grow (e : LoadedEntry l a) {n k top : Nat} (small : blockBytes k < n+16)
    (fit : n+16 ≤ blockBytes top) (bound : top < 64)
    (h : Hold l a (.sizing n top k) m s) :
    Goes l a s .grow (.sizing n top (k+1)) m := by
  let p := buffers l.actualEntry a
  obtain ⟨pc,mem,r13,r11,r14,r15,r10,r12⟩ := h

  have max := block_max bound
  obtain ⟨s28,run28,pc28,m28,w28_13,w28_11,w28_14,w28_15,w28_10,w28_12⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+28,4,none⟩] s u ∧
        At (a := a) l u 32 ∧ bytes a u = m ∧
        HasWord u 13 (BitVec.ofNat 64 (blockBytes top)) ∧
        HasWord u 11 (BitVec.ofNat 64 (n+16)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) := by
    have step28 := one_branch e (off := 28) (lhs := 15) (rhs := 11) (dest := 44) pc (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 (blockBytes k)) (BitVec.ofNat 64 (n+16)) r15 r11 (16) .BGEU (by simp) rfl (branchTarget _ _ _ _ rfl) (by decide)
    dsimp only at step28
    have take28 : branchCond (BitVec.ofNat 64 (blockBytes k)) (BitVec.ofNat 64 (n+16)) .BGEU = false := by
      simp only [branchCond,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n+16 < 2^64),
        Nat.mod_eq_of_lt (by omega : blockBytes k < 2^64),decide_eq_false_iff_not]; omega
    simp only [take28,Bool.false_eq_true,if_false,if_true] at step28
    let s28 := skipStep l.actualEntry 28 s
    have run28 := step28.1
    have m28 := (bytes_mem_congr (a := a) (s := s28) (t := s) rfl).trans mem
    have w28_13 : HasWord s28 13 (BitVec.ofNat 64 (blockBytes top)) :=
      skip_keeps r13 (by decide) (by decide)
    have w28_11 : HasWord s28 11 (BitVec.ofNat 64 (n+16)) :=
      skip_keeps r11 (by decide) (by decide)
    have w28_14 : HasWord s28 14 (BitVec.ofNat 64 (k)) :=
      skip_keeps r14 (by decide) (by decide)
    have w28_15 : HasWord s28 15 (BitVec.ofNat 64 (blockBytes k)) :=
      skip_keeps r15 (by decide) (by decide)
    have w28_10 : HasWord s28 10 (p.state) :=
      skip_keeps r10 (by decide) (by decide)
    have w28_12 : HasWord s28 12 (p.payload) :=
      skip_keeps r12 (by decide) (by decide)
    exact ⟨s28,run28,step28.2,m28,w28_13,w28_11,w28_14,w28_15,w28_10,w28_12⟩
  obtain ⟨s32,run32,pc32,m32,w32_13,w32_11,w32_14,w32_15,w32_10,w32_12⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+32,4,none⟩] s28 u ∧
        At (a := a) l u 36 ∧ bytes a u = m ∧
        HasWord u 13 (BitVec.ofNat 64 (blockBytes top)) ∧
        HasWord u 11 (BitVec.ofNat 64 (n+16)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes (k+1))) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) := by
    have step32 := one_add e (off := 32) (lhs := 15) (rhs := 15) (dst := 15) pc28 (by decide) (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 (blockBytes k)) (BitVec.ofNat 64 (blockBytes k)) w28_15 w28_15 rfl
    dsimp only at step32
    have value32 : (BitVec.ofNat 64 (blockBytes k)) + (BitVec.ofNat 64 (blockBytes k)) = BitVec.ofNat 64 (blockBytes (k+1)) := by
      rw [block_double,Nat.mul_two,BitVec.ofNat_add]
    rw [value32] at step32
    let s32 := regStep l.actualEntry 32 s28 15 (BitVec.ofNat 64 (blockBytes (k+1)))
    have run32 := step32.1
    have m32 := (bytes_mem_congr (a := a) (s := s32) (t := s28) rfl).trans m28
    have w32_13 : HasWord s32 13 (BitVec.ofNat 64 (blockBytes top)) :=
      regStep_keeps w28_13 (by decide) (by decide) (by decide)
    have w32_11 : HasWord s32 11 (BitVec.ofNat 64 (n+16)) :=
      regStep_keeps w28_11 (by decide) (by decide) (by decide)
    have w32_14 : HasWord s32 14 (BitVec.ofNat 64 (k)) :=
      regStep_keeps w28_14 (by decide) (by decide) (by decide)
    have w32_15 : HasWord s32 15 (BitVec.ofNat 64 (blockBytes (k+1))) :=
      word_set (by decide) _
    have w32_10 : HasWord s32 10 (p.state) :=
      regStep_keeps w28_10 (by decide) (by decide) (by decide)
    have w32_12 : HasWord s32 12 (p.payload) :=
      regStep_keeps w28_12 (by decide) (by decide) (by decide)
    exact ⟨s32,run32,step32.2,m32,w32_13,w32_11,w32_14,w32_15,w32_10,w32_12⟩
  obtain ⟨s36,run36,pc36,m36,w36_13,w36_11,w36_14,w36_15,w36_10,w36_12⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+36,4,none⟩] s32 u ∧
        At (a := a) l u 40 ∧ bytes a u = m ∧
        HasWord u 13 (BitVec.ofNat 64 (blockBytes top)) ∧
        HasWord u 11 (BitVec.ofNat 64 (n+16)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k+1)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes (k+1))) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) := by
    have step36 := one_addi e (off := 36) (src := 14) (dst := 14) pc32 (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 (k)) w32_14 (1) rfl
    have value36 : (BitVec.ofNat 64 (k)) + sign_extend (m := 64) (1 : BitVec 12) = BitVec.ofNat 64 (k+1) := by
      rw [BitVec.ofNat_add]; rfl
    rw [value36] at step36
    let s36 := regStep l.actualEntry 36 s32 14 (BitVec.ofNat 64 (k+1))
    have run36 := step36.1
    have m36 := (bytes_mem_congr (a := a) (s := s36) (t := s32) rfl).trans m32
    have w36_13 : HasWord s36 13 (BitVec.ofNat 64 (blockBytes top)) :=
      regStep_keeps w32_13 (by decide) (by decide) (by decide)
    have w36_11 : HasWord s36 11 (BitVec.ofNat 64 (n+16)) :=
      regStep_keeps w32_11 (by decide) (by decide) (by decide)
    have w36_14 : HasWord s36 14 (BitVec.ofNat 64 (k+1)) :=
      word_set (by decide) _
    have w36_15 : HasWord s36 15 (BitVec.ofNat 64 (blockBytes (k+1))) :=
      regStep_keeps w32_15 (by decide) (by decide) (by decide)
    have w36_10 : HasWord s36 10 (p.state) :=
      regStep_keeps w32_10 (by decide) (by decide) (by decide)
    have w36_12 : HasWord s36 12 (p.payload) :=
      regStep_keeps w32_12 (by decide) (by decide) (by decide)
    exact ⟨s36,run36,step36.2,m36,w36_13,w36_11,w36_14,w36_15,w36_10,w36_12⟩
  obtain ⟨s40,run40,pc40,m40,w40_13,w40_11,w40_14,w40_15,w40_10,w40_12⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+40,4,none⟩] s36 u ∧
        At (a := a) l u 28 ∧ bytes a u = m ∧
        HasWord u 13 (BitVec.ofNat 64 (blockBytes top)) ∧
        HasWord u 11 (BitVec.ofNat 64 (n+16)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k+1)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes (k+1))) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) := by
    have step40 := one_jal e (off := 40) (dest := 28) pc36 (by decide) (-12) rfl (branchTarget _ _ _ _ rfl) (by decide)
    let s40 := jumpStep l.actualEntry 40 s36 (address l.actualEntry 28)
    have run40 := step40.1
    have m40 := (bytes_mem_congr (a := a) (s := s40) (t := s36) rfl).trans m36
    have w40_13 : HasWord s40 13 (BitVec.ofNat 64 (blockBytes top)) :=
      jump_keeps w36_13 (by decide) (by decide)
    have w40_11 : HasWord s40 11 (BitVec.ofNat 64 (n+16)) :=
      jump_keeps w36_11 (by decide) (by decide)
    have w40_14 : HasWord s40 14 (BitVec.ofNat 64 (k+1)) :=
      jump_keeps w36_14 (by decide) (by decide)
    have w40_15 : HasWord s40 15 (BitVec.ofNat 64 (blockBytes (k+1))) :=
      jump_keeps w36_15 (by decide) (by decide)
    have w40_10 : HasWord s40 10 (p.state) :=
      jump_keeps w36_10 (by decide) (by decide)
    have w40_12 : HasWord s40 12 (p.payload) :=
      jump_keeps w36_12 (by decide) (by decide)
    exact ⟨s40,run40,step40.2,m40,w40_13,w40_11,w40_14,w40_15,w40_10,w40_12⟩
  exact ⟨s40,steps_append run28 (steps_append run32 (steps_append run36 (run40))),pc40,m40,w40_13,w40_11,w40_14,w40_15,w40_10,w40_12⟩

theorem seek (e : LoadedEntry l a) {n k top : Nat} (fits : n+16 ≤ blockBytes k) (bound : k < 64)
    (h : Hold l a (.sizing n top k) m s) :
    Goes l a s .seek (.scan top k k) m := by
  let p := buffers l.actualEntry a
  obtain ⟨pc,mem,r13,r11,r14,r15,r10,r12⟩ := h

  have max := block_max bound
  obtain ⟨s28,run28,pc28,m28,w28_13,w28_14,w28_15,w28_10,w28_12⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+28,4,none⟩] s u ∧
        At (a := a) l u 44 ∧ bytes a u = m ∧
        HasWord u 13 (BitVec.ofNat 64 (blockBytes top)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) := by
    have step28 := one_branch e (off := 28) (lhs := 15) (rhs := 11) (dest := 44) pc (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 (blockBytes k)) (BitVec.ofNat 64 (n+16)) r15 r11 (16) .BGEU (by simp) rfl (branchTarget _ _ _ _ rfl) (by decide)
    dsimp only at step28
    have take28 : branchCond (BitVec.ofNat 64 (blockBytes k)) (BitVec.ofNat 64 (n+16)) .BGEU = true := by
      simp only [branchCond,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n+16 < 2^64),
        Nat.mod_eq_of_lt (by omega : blockBytes k < 2^64),decide_eq_true_eq]; omega
    simp only [take28,Bool.false_eq_true,if_false,if_true] at step28
    let s28 := jumpStep l.actualEntry 28 s (address l.actualEntry 44)
    have run28 := step28.1
    have m28 := (bytes_mem_congr (a := a) (s := s28) (t := s) rfl).trans mem
    have w28_13 : HasWord s28 13 (BitVec.ofNat 64 (blockBytes top)) :=
      jump_keeps r13 (by decide) (by decide)
    have w28_14 : HasWord s28 14 (BitVec.ofNat 64 (k)) :=
      jump_keeps r14 (by decide) (by decide)
    have w28_15 : HasWord s28 15 (BitVec.ofNat 64 (blockBytes k)) :=
      jump_keeps r15 (by decide) (by decide)
    have w28_10 : HasWord s28 10 (p.state) :=
      jump_keeps r10 (by decide) (by decide)
    have w28_12 : HasWord s28 12 (p.payload) :=
      jump_keeps r12 (by decide) (by decide)
    exact ⟨s28,run28,step28.2,m28,w28_13,w28_14,w28_15,w28_10,w28_12⟩
  obtain ⟨s44,run44,pc44,m44,w44_13,w44_14,w44_15,w44_10,w44_12,w44_16⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+44,4,none⟩] s28 u ∧
        At (a := a) l u 48 ∧ bytes a u = m ∧
        HasWord u 13 (BitVec.ofNat 64 (blockBytes top)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 16 (BitVec.ofNat 64 (k)) := by
    have step44 := one_addi e (off := 44) (src := 14) (dst := 16) pc28 (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 (k)) w28_14 (0) rfl
    have value44 : (BitVec.ofNat 64 (k)) + sign_extend (m := 64) (0 : BitVec 12) = BitVec.ofNat 64 (k) := by
      exact BitVec.add_zero _
    rw [value44] at step44
    let s44 := regStep l.actualEntry 44 s28 16 (BitVec.ofNat 64 (k))
    have run44 := step44.1
    have m44 := (bytes_mem_congr (a := a) (s := s44) (t := s28) rfl).trans m28
    have w44_13 : HasWord s44 13 (BitVec.ofNat 64 (blockBytes top)) :=
      regStep_keeps w28_13 (by decide) (by decide) (by decide)
    have w44_14 : HasWord s44 14 (BitVec.ofNat 64 (k)) :=
      regStep_keeps w28_14 (by decide) (by decide) (by decide)
    have w44_15 : HasWord s44 15 (BitVec.ofNat 64 (blockBytes k)) :=
      regStep_keeps w28_15 (by decide) (by decide) (by decide)
    have w44_10 : HasWord s44 10 (p.state) :=
      regStep_keeps w28_10 (by decide) (by decide) (by decide)
    have w44_12 : HasWord s44 12 (p.payload) :=
      regStep_keeps w28_12 (by decide) (by decide) (by decide)
    have w44_16 : HasWord s44 16 (BitVec.ofNat 64 (k)) :=
      word_set (by decide) _
    exact ⟨s44,run44,step44.2,m44,w44_13,w44_14,w44_15,w44_10,w44_12,w44_16⟩
  obtain ⟨s48,run48,pc48,m48,w48_13,w48_14,w48_15,w48_10,w48_12,w48_16,w48_17⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+48,4,none⟩] s44 u ∧
        At (a := a) l u 52 ∧ bytes a u = m ∧
        HasWord u 13 (BitVec.ofNat 64 (blockBytes top)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 16 (BitVec.ofNat 64 (k)) ∧
        HasWord u 17 (p.state+968) := by
    have step48 := one_addi e (off := 48) (src := 10) (dst := 17) pc44 (by decide) (by decide) (by decide)
      (p.state) w44_10 (968) rfl
    have value48 : (p.state) + sign_extend (m := 64) (968 : BitVec 12) = p.state+968 := by
      rfl
    rw [value48] at step48
    let s48 := regStep l.actualEntry 48 s44 17 (p.state+968)
    have run48 := step48.1
    have m48 := (bytes_mem_congr (a := a) (s := s48) (t := s44) rfl).trans m44
    have w48_13 : HasWord s48 13 (BitVec.ofNat 64 (blockBytes top)) :=
      regStep_keeps w44_13 (by decide) (by decide) (by decide)
    have w48_14 : HasWord s48 14 (BitVec.ofNat 64 (k)) :=
      regStep_keeps w44_14 (by decide) (by decide) (by decide)
    have w48_15 : HasWord s48 15 (BitVec.ofNat 64 (blockBytes k)) :=
      regStep_keeps w44_15 (by decide) (by decide) (by decide)
    have w48_10 : HasWord s48 10 (p.state) :=
      regStep_keeps w44_10 (by decide) (by decide) (by decide)
    have w48_12 : HasWord s48 12 (p.payload) :=
      regStep_keeps w44_12 (by decide) (by decide) (by decide)
    have w48_16 : HasWord s48 16 (BitVec.ofNat 64 (k)) :=
      regStep_keeps w44_16 (by decide) (by decide) (by decide)
    have w48_17 : HasWord s48 17 (p.state+968) :=
      word_set (by decide) _
    exact ⟨s48,run48,step48.2,m48,w48_13,w48_14,w48_15,w48_10,w48_12,w48_16,w48_17⟩
  obtain ⟨s52,run52,pc52,m52,w52_13,w52_14,w52_15,w52_10,w52_12,w52_16,w52_17,w52_5⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+52,4,none⟩] s48 u ∧
        At (a := a) l u 56 ∧ bytes a u = m ∧
        HasWord u 13 (BitVec.ofNat 64 (blockBytes top)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 16 (BitVec.ofNat 64 (k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) := by
    have step52 := one_addi e (off := 52) (src := 0) (dst := 5) pc48 (by decide) (by decide) (by decide)
      (0) (by rfl) (-1) rfl
    have value52 : (0) + sign_extend (m := 64) (-1 : BitVec 12) = BitVec.ofNat 64 (noBlock) := by
      rfl
    rw [value52] at step52
    let s52 := regStep l.actualEntry 52 s48 5 (BitVec.ofNat 64 (noBlock))
    have run52 := step52.1
    have m52 := (bytes_mem_congr (a := a) (s := s52) (t := s48) rfl).trans m48
    have w52_13 : HasWord s52 13 (BitVec.ofNat 64 (blockBytes top)) :=
      regStep_keeps w48_13 (by decide) (by decide) (by decide)
    have w52_14 : HasWord s52 14 (BitVec.ofNat 64 (k)) :=
      regStep_keeps w48_14 (by decide) (by decide) (by decide)
    have w52_15 : HasWord s52 15 (BitVec.ofNat 64 (blockBytes k)) :=
      regStep_keeps w48_15 (by decide) (by decide) (by decide)
    have w52_10 : HasWord s52 10 (p.state) :=
      regStep_keeps w48_10 (by decide) (by decide) (by decide)
    have w52_12 : HasWord s52 12 (p.payload) :=
      regStep_keeps w48_12 (by decide) (by decide) (by decide)
    have w52_16 : HasWord s52 16 (BitVec.ofNat 64 (k)) :=
      regStep_keeps w48_16 (by decide) (by decide) (by decide)
    have w52_17 : HasWord s52 17 (p.state+968) :=
      regStep_keeps w48_17 (by decide) (by decide) (by decide)
    have w52_5 : HasWord s52 5 (BitVec.ofNat 64 (noBlock)) :=
      word_set (by decide) _
    exact ⟨s52,run52,step52.2,m52,w52_13,w52_14,w52_15,w52_10,w52_12,w52_16,w52_17,w52_5⟩
  exact ⟨s52,steps_append run28 (steps_append run44 (steps_append run48 (run52))),pc52,m52,w52_13,w52_16,w52_14,w52_15,w52_17,w52_5,w52_10,w52_12⟩

end Quic.HeapAlloc.RISCV64
