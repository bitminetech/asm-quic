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

theorem skip (e : LoadedEntry l a) {top want k : Nat}
    (fixed : fixedBytes ≤ a.extent) (compare : k < top) (bound : top < 64)
    (absent : packed (buffers l.actualEntry a) m (headField k) = noBlock)
    (h : Hold l a (.scan top want k) m s) :
    Goes l a s (.skip k) (.scan top want (k+1)) m := by
  let p := buffers l.actualEntry a
  obtain ⟨pc,mem,r13,r16,r14,r15,r17,r5,r10,r12⟩ := h

  have room := Nat.le_trans (head_fits (order := k) (by omega)) fixed
  obtain ⟨s56,run56,pc56,m56,w56_13,w56_16,w56_14,w56_15,w56_17,w56_5,w56_10,w56_12,w56_6⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+56,4,none⟩] s u ∧
        At (a := a) l u 60 ∧ bytes a u = m ∧
        HasWord u 13 (BitVec.ofNat 64 (blockBytes top)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 6 (BitVec.ofNat 64 k * 8) := by
    have step56 := one_slli e (off := 56) (src := 14) (dst := 6) pc (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 (k)) r14 (3) rfl
    have value56 : (BitVec.ofNat 64 (k)) <<< ((3 : BitVec 6).toNat) = BitVec.ofNat 64 k * 8 := by
      exact shlThree k
    rw [value56] at step56
    let s56 := regStep l.actualEntry 56 s 6 (BitVec.ofNat 64 k * 8)
    have run56 := step56.1
    have m56 := (bytes_mem_congr (a := a) (s := s56) (t := s) rfl).trans mem
    have w56_13 : HasWord s56 13 (BitVec.ofNat 64 (blockBytes top)) :=
      regStep_keeps r13 (by decide) (by decide) (by decide)
    have w56_16 : HasWord s56 16 (BitVec.ofNat 64 (want)) :=
      regStep_keeps r16 (by decide) (by decide) (by decide)
    have w56_14 : HasWord s56 14 (BitVec.ofNat 64 (k)) :=
      regStep_keeps r14 (by decide) (by decide) (by decide)
    have w56_15 : HasWord s56 15 (BitVec.ofNat 64 (blockBytes k)) :=
      regStep_keeps r15 (by decide) (by decide) (by decide)
    have w56_17 : HasWord s56 17 (p.state+968) :=
      regStep_keeps r17 (by decide) (by decide) (by decide)
    have w56_5 : HasWord s56 5 (BitVec.ofNat 64 (noBlock)) :=
      regStep_keeps r5 (by decide) (by decide) (by decide)
    have w56_10 : HasWord s56 10 (p.state) :=
      regStep_keeps r10 (by decide) (by decide) (by decide)
    have w56_12 : HasWord s56 12 (p.payload) :=
      regStep_keeps r12 (by decide) (by decide) (by decide)
    have w56_6 : HasWord s56 6 (BitVec.ofNat 64 k * 8) :=
      word_set (by decide) _
    exact ⟨s56,run56,step56.2,m56,w56_13,w56_16,w56_14,w56_15,w56_17,w56_5,w56_10,w56_12,w56_6⟩
  obtain ⟨s60,run60,pc60,m60,w60_13,w60_16,w60_14,w60_15,w60_17,w60_5,w60_10,w60_12,w60_6⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+60,4,none⟩] s56 u ∧
        At (a := a) l u 64 ∧ bytes a u = m ∧
        HasWord u 13 (BitVec.ofNat 64 (blockBytes top)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 6 (p.state + BitVec.ofNat 64 (headField k)) := by
    have step60 := one_add e (off := 60) (lhs := 17) (rhs := 6) (dst := 6) pc56 (by decide) (by decide) (by decide) (by decide)
      (p.state+968) (BitVec.ofNat 64 k * 8) w56_17 w56_6 rfl
    dsimp only at step60
    have value60 : (p.state+968) + (BitVec.ofNat 64 k * 8) = p.state + BitVec.ofNat 64 (headField k) := by
      exact slotAddr p k
    rw [value60] at step60
    let s60 := regStep l.actualEntry 60 s56 6 (p.state + BitVec.ofNat 64 (headField k))
    have run60 := step60.1
    have m60 := (bytes_mem_congr (a := a) (s := s60) (t := s56) rfl).trans m56
    have w60_13 : HasWord s60 13 (BitVec.ofNat 64 (blockBytes top)) :=
      regStep_keeps w56_13 (by decide) (by decide) (by decide)
    have w60_16 : HasWord s60 16 (BitVec.ofNat 64 (want)) :=
      regStep_keeps w56_16 (by decide) (by decide) (by decide)
    have w60_14 : HasWord s60 14 (BitVec.ofNat 64 (k)) :=
      regStep_keeps w56_14 (by decide) (by decide) (by decide)
    have w60_15 : HasWord s60 15 (BitVec.ofNat 64 (blockBytes k)) :=
      regStep_keeps w56_15 (by decide) (by decide) (by decide)
    have w60_17 : HasWord s60 17 (p.state+968) :=
      regStep_keeps w56_17 (by decide) (by decide) (by decide)
    have w60_5 : HasWord s60 5 (BitVec.ofNat 64 (noBlock)) :=
      regStep_keeps w56_5 (by decide) (by decide) (by decide)
    have w60_10 : HasWord s60 10 (p.state) :=
      regStep_keeps w56_10 (by decide) (by decide) (by decide)
    have w60_12 : HasWord s60 12 (p.payload) :=
      regStep_keeps w56_12 (by decide) (by decide) (by decide)
    have w60_6 : HasWord s60 6 (p.state + BitVec.ofNat 64 (headField k)) :=
      word_set (by decide) _
    exact ⟨s60,run60,step60.2,m60,w60_13,w60_16,w60_14,w60_15,w60_17,w60_5,w60_10,w60_12,w60_6⟩
  obtain ⟨s64,run64,pc64,m64,w64_13,w64_16,w64_14,w64_15,w64_17,w64_5,w64_10,w64_12,w64_7⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+64,4,some (.read,p.state + BitVec.ofNat 64 (headField k),8)⟩] s60 u ∧
        At (a := a) l u 68 ∧ bytes a u = m ∧
        HasWord u 13 (BitVec.ofNat 64 (blockBytes top)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 7 (BitVec.ofNat 64 (noBlock)) := by
    have step64 := one_load8 e (off := 64) (src := 6) (dst := 7) pc60 (by decide) (by decide) (by decide)
      (p.state + BitVec.ofNat 64 (headField k)) w60_6 (0) (p.state + BitVec.ofNat 64 (headField k)) rfl (by exact BitVec.add_zero _)
      (state_read e (off := headField k) (room) (head_aligned k))
    dsimp only at step64
    have value64 : mappedBytes (mapping a s60) (p.state + BitVec.ofNat 64 (headField k)) 8 = BitVec.ofNat 64 (noBlock) := by
      rw [mappedWord e room m60,absent]
    rw [value64] at step64
    let s64 := regStep l.actualEntry 64 s60 7 (BitVec.ofNat 64 (noBlock))
    have run64 := step64.1
    have obs64 : observe (address l.actualEntry 64) 64 s60 =
        ⟨p.entry+64,4,some (.read,p.state + BitVec.ofNat 64 (headField k),8)⟩ := by
      have word : s60.regs.get? .x6 = some (p.state + BitVec.ofNat 64 (headField k)) := w60_6
      simp only [observe,reg,word,Option.getD_some]
      rfl
    rw [obs64] at run64
    have m64 := (bytes_mem_congr (a := a) (s := s64) (t := s60) rfl).trans m60
    have w64_13 : HasWord s64 13 (BitVec.ofNat 64 (blockBytes top)) :=
      regStep_keeps w60_13 (by decide) (by decide) (by decide)
    have w64_16 : HasWord s64 16 (BitVec.ofNat 64 (want)) :=
      regStep_keeps w60_16 (by decide) (by decide) (by decide)
    have w64_14 : HasWord s64 14 (BitVec.ofNat 64 (k)) :=
      regStep_keeps w60_14 (by decide) (by decide) (by decide)
    have w64_15 : HasWord s64 15 (BitVec.ofNat 64 (blockBytes k)) :=
      regStep_keeps w60_15 (by decide) (by decide) (by decide)
    have w64_17 : HasWord s64 17 (p.state+968) :=
      regStep_keeps w60_17 (by decide) (by decide) (by decide)
    have w64_5 : HasWord s64 5 (BitVec.ofNat 64 (noBlock)) :=
      regStep_keeps w60_5 (by decide) (by decide) (by decide)
    have w64_10 : HasWord s64 10 (p.state) :=
      regStep_keeps w60_10 (by decide) (by decide) (by decide)
    have w64_12 : HasWord s64 12 (p.payload) :=
      regStep_keeps w60_12 (by decide) (by decide) (by decide)
    have w64_7 : HasWord s64 7 (BitVec.ofNat 64 (noBlock)) :=
      word_set (by decide) _
    exact ⟨s64,run64,step64.2,m64,w64_13,w64_16,w64_14,w64_15,w64_17,w64_5,w64_10,w64_12,w64_7⟩
  obtain ⟨s68,run68,pc68,m68,w68_13,w68_16,w68_14,w68_15,w68_17,w68_5,w68_10,w68_12⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+68,4,none⟩] s64 u ∧
        At (a := a) l u 72 ∧ bytes a u = m ∧
        HasWord u 13 (BitVec.ofNat 64 (blockBytes top)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) := by
    have step68 := one_branch e (off := 68) (lhs := 7) (rhs := 5) (dest := 88) pc64 (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 (noBlock)) (BitVec.ofNat 64 (noBlock)) w64_7 w64_5 (20) .BNE (by simp) rfl (branchTarget _ _ _ _ rfl) (by decide)
    dsimp only at step68
    have take68 : branchCond (BitVec.ofNat 64 (noBlock)) (BitVec.ofNat 64 (noBlock)) .BNE = false := by
      simp [branchCond]
    simp only [take68,Bool.false_eq_true,if_false,if_true] at step68
    let s68 := skipStep l.actualEntry 68 s64
    have run68 := step68.1
    have m68 := (bytes_mem_congr (a := a) (s := s68) (t := s64) rfl).trans m64
    have w68_13 : HasWord s68 13 (BitVec.ofNat 64 (blockBytes top)) :=
      skip_keeps w64_13 (by decide) (by decide)
    have w68_16 : HasWord s68 16 (BitVec.ofNat 64 (want)) :=
      skip_keeps w64_16 (by decide) (by decide)
    have w68_14 : HasWord s68 14 (BitVec.ofNat 64 (k)) :=
      skip_keeps w64_14 (by decide) (by decide)
    have w68_15 : HasWord s68 15 (BitVec.ofNat 64 (blockBytes k)) :=
      skip_keeps w64_15 (by decide) (by decide)
    have w68_17 : HasWord s68 17 (p.state+968) :=
      skip_keeps w64_17 (by decide) (by decide)
    have w68_5 : HasWord s68 5 (BitVec.ofNat 64 (noBlock)) :=
      skip_keeps w64_5 (by decide) (by decide)
    have w68_10 : HasWord s68 10 (p.state) :=
      skip_keeps w64_10 (by decide) (by decide)
    have w68_12 : HasWord s68 12 (p.payload) :=
      skip_keeps w64_12 (by decide) (by decide)
    exact ⟨s68,run68,step68.2,m68,w68_13,w68_16,w68_14,w68_15,w68_17,w68_5,w68_10,w68_12⟩

  have strict := block_lt_block.mpr compare
  have max := block_max bound
  obtain ⟨s72,run72,pc72,m72,w72_13,w72_16,w72_14,w72_15,w72_17,w72_5,w72_10,w72_12⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+72,4,none⟩] s68 u ∧
        At (a := a) l u 76 ∧ bytes a u = m ∧
        HasWord u 13 (BitVec.ofNat 64 (blockBytes top)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) := by
    have step72 := one_branch e (off := 72) (lhs := 15) (rhs := 13) (dest := 216) pc68 (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 (blockBytes k)) (BitVec.ofNat 64 (blockBytes top)) w68_15 w68_13 (144) .BEQ (by simp) rfl (branchTarget _ _ _ _ rfl) (by decide)
    dsimp only at step72
    have take72 : branchCond (BitVec.ofNat 64 (blockBytes k)) (BitVec.ofNat 64 (blockBytes top)) .BEQ = false := by
      simp [branchCond,smallEq (show blockBytes k < 2^64 by omega) (show blockBytes top < 2^64 by omega),Nat.ne_of_lt strict]
    simp only [take72,Bool.false_eq_true,if_false,if_true] at step72
    let s72 := skipStep l.actualEntry 72 s68
    have run72 := step72.1
    have m72 := (bytes_mem_congr (a := a) (s := s72) (t := s68) rfl).trans m68
    have w72_13 : HasWord s72 13 (BitVec.ofNat 64 (blockBytes top)) :=
      skip_keeps w68_13 (by decide) (by decide)
    have w72_16 : HasWord s72 16 (BitVec.ofNat 64 (want)) :=
      skip_keeps w68_16 (by decide) (by decide)
    have w72_14 : HasWord s72 14 (BitVec.ofNat 64 (k)) :=
      skip_keeps w68_14 (by decide) (by decide)
    have w72_15 : HasWord s72 15 (BitVec.ofNat 64 (blockBytes k)) :=
      skip_keeps w68_15 (by decide) (by decide)
    have w72_17 : HasWord s72 17 (p.state+968) :=
      skip_keeps w68_17 (by decide) (by decide)
    have w72_5 : HasWord s72 5 (BitVec.ofNat 64 (noBlock)) :=
      skip_keeps w68_5 (by decide) (by decide)
    have w72_10 : HasWord s72 10 (p.state) :=
      skip_keeps w68_10 (by decide) (by decide)
    have w72_12 : HasWord s72 12 (p.payload) :=
      skip_keeps w68_12 (by decide) (by decide)
    exact ⟨s72,run72,step72.2,m72,w72_13,w72_16,w72_14,w72_15,w72_17,w72_5,w72_10,w72_12⟩
  obtain ⟨s76,run76,pc76,m76,w76_13,w76_16,w76_14,w76_15,w76_17,w76_5,w76_10,w76_12⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+76,4,none⟩] s72 u ∧
        At (a := a) l u 80 ∧ bytes a u = m ∧
        HasWord u 13 (BitVec.ofNat 64 (blockBytes top)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes (k+1))) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) := by
    have step76 := one_add e (off := 76) (lhs := 15) (rhs := 15) (dst := 15) pc72 (by decide) (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 (blockBytes k)) (BitVec.ofNat 64 (blockBytes k)) w72_15 w72_15 rfl
    dsimp only at step76
    have value76 : (BitVec.ofNat 64 (blockBytes k)) + (BitVec.ofNat 64 (blockBytes k)) = BitVec.ofNat 64 (blockBytes (k+1)) := by
      rw [block_double,Nat.mul_two,BitVec.ofNat_add]
    rw [value76] at step76
    let s76 := regStep l.actualEntry 76 s72 15 (BitVec.ofNat 64 (blockBytes (k+1)))
    have run76 := step76.1
    have m76 := (bytes_mem_congr (a := a) (s := s76) (t := s72) rfl).trans m72
    have w76_13 : HasWord s76 13 (BitVec.ofNat 64 (blockBytes top)) :=
      regStep_keeps w72_13 (by decide) (by decide) (by decide)
    have w76_16 : HasWord s76 16 (BitVec.ofNat 64 (want)) :=
      regStep_keeps w72_16 (by decide) (by decide) (by decide)
    have w76_14 : HasWord s76 14 (BitVec.ofNat 64 (k)) :=
      regStep_keeps w72_14 (by decide) (by decide) (by decide)
    have w76_15 : HasWord s76 15 (BitVec.ofNat 64 (blockBytes (k+1))) :=
      word_set (by decide) _
    have w76_17 : HasWord s76 17 (p.state+968) :=
      regStep_keeps w72_17 (by decide) (by decide) (by decide)
    have w76_5 : HasWord s76 5 (BitVec.ofNat 64 (noBlock)) :=
      regStep_keeps w72_5 (by decide) (by decide) (by decide)
    have w76_10 : HasWord s76 10 (p.state) :=
      regStep_keeps w72_10 (by decide) (by decide) (by decide)
    have w76_12 : HasWord s76 12 (p.payload) :=
      regStep_keeps w72_12 (by decide) (by decide) (by decide)
    exact ⟨s76,run76,step76.2,m76,w76_13,w76_16,w76_14,w76_15,w76_17,w76_5,w76_10,w76_12⟩
  obtain ⟨s80,run80,pc80,m80,w80_13,w80_16,w80_14,w80_15,w80_17,w80_5,w80_10,w80_12⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+80,4,none⟩] s76 u ∧
        At (a := a) l u 84 ∧ bytes a u = m ∧
        HasWord u 13 (BitVec.ofNat 64 (blockBytes top)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k+1)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes (k+1))) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) := by
    have step80 := one_addi e (off := 80) (src := 14) (dst := 14) pc76 (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 (k)) w76_14 (1) rfl
    have value80 : (BitVec.ofNat 64 (k)) + sign_extend (m := 64) (1 : BitVec 12) = BitVec.ofNat 64 (k+1) := by
      rw [BitVec.ofNat_add]; rfl
    rw [value80] at step80
    let s80 := regStep l.actualEntry 80 s76 14 (BitVec.ofNat 64 (k+1))
    have run80 := step80.1
    have m80 := (bytes_mem_congr (a := a) (s := s80) (t := s76) rfl).trans m76
    have w80_13 : HasWord s80 13 (BitVec.ofNat 64 (blockBytes top)) :=
      regStep_keeps w76_13 (by decide) (by decide) (by decide)
    have w80_16 : HasWord s80 16 (BitVec.ofNat 64 (want)) :=
      regStep_keeps w76_16 (by decide) (by decide) (by decide)
    have w80_14 : HasWord s80 14 (BitVec.ofNat 64 (k+1)) :=
      word_set (by decide) _
    have w80_15 : HasWord s80 15 (BitVec.ofNat 64 (blockBytes (k+1))) :=
      regStep_keeps w76_15 (by decide) (by decide) (by decide)
    have w80_17 : HasWord s80 17 (p.state+968) :=
      regStep_keeps w76_17 (by decide) (by decide) (by decide)
    have w80_5 : HasWord s80 5 (BitVec.ofNat 64 (noBlock)) :=
      regStep_keeps w76_5 (by decide) (by decide) (by decide)
    have w80_10 : HasWord s80 10 (p.state) :=
      regStep_keeps w76_10 (by decide) (by decide) (by decide)
    have w80_12 : HasWord s80 12 (p.payload) :=
      regStep_keeps w76_12 (by decide) (by decide) (by decide)
    exact ⟨s80,run80,step80.2,m80,w80_13,w80_16,w80_14,w80_15,w80_17,w80_5,w80_10,w80_12⟩
  obtain ⟨s84,run84,pc84,m84,w84_13,w84_16,w84_14,w84_15,w84_17,w84_5,w84_10,w84_12⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+84,4,none⟩] s80 u ∧
        At (a := a) l u 56 ∧ bytes a u = m ∧
        HasWord u 13 (BitVec.ofNat 64 (blockBytes top)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k+1)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes (k+1))) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) := by
    have step84 := one_jal e (off := 84) (dest := 56) pc80 (by decide) (-28) rfl (branchTarget _ _ _ _ rfl) (by decide)
    let s84 := jumpStep l.actualEntry 84 s80 (address l.actualEntry 56)
    have run84 := step84.1
    have m84 := (bytes_mem_congr (a := a) (s := s84) (t := s80) rfl).trans m80
    have w84_13 : HasWord s84 13 (BitVec.ofNat 64 (blockBytes top)) :=
      jump_keeps w80_13 (by decide) (by decide)
    have w84_16 : HasWord s84 16 (BitVec.ofNat 64 (want)) :=
      jump_keeps w80_16 (by decide) (by decide)
    have w84_14 : HasWord s84 14 (BitVec.ofNat 64 (k+1)) :=
      jump_keeps w80_14 (by decide) (by decide)
    have w84_15 : HasWord s84 15 (BitVec.ofNat 64 (blockBytes (k+1))) :=
      jump_keeps w80_15 (by decide) (by decide)
    have w84_17 : HasWord s84 17 (p.state+968) :=
      jump_keeps w80_17 (by decide) (by decide)
    have w84_5 : HasWord s84 5 (BitVec.ofNat 64 (noBlock)) :=
      jump_keeps w80_5 (by decide) (by decide)
    have w84_10 : HasWord s84 10 (p.state) :=
      jump_keeps w80_10 (by decide) (by decide)
    have w84_12 : HasWord s84 12 (p.payload) :=
      jump_keeps w80_12 (by decide) (by decide)
    exact ⟨s84,run84,step84.2,m84,w84_13,w84_16,w84_14,w84_15,w84_17,w84_5,w84_10,w84_12⟩
  exact ⟨s84,steps_append run56 (steps_append run60 (steps_append run64 (steps_append run68 (steps_append run72 (steps_append run76 (steps_append run80 (run84))))))),pc84,m84,w84_13,w84_16,w84_14,w84_15,w84_17,w84_5,w84_10,w84_12⟩

theorem exhausted (e : LoadedEntry l a) {top want k : Nat}
    (fixed : fixedBytes ≤ a.extent) (compare : k = top) (bound : top < 64)
    (absent : packed (buffers l.actualEntry a) m (headField k) = noBlock)
    (h : Hold l a (.scan top want k) m s) :
    Goes l a s (.exhausted k) .empty m := by
  let p := buffers l.actualEntry a
  obtain ⟨pc,mem,r13,r16,r14,r15,r17,r5,r10,r12⟩ := h

  have room := Nat.le_trans (head_fits (order := k) (by omega)) fixed
  obtain ⟨s56,run56,pc56,m56,w56_13,w56_16,w56_14,w56_15,w56_17,w56_5,w56_10,w56_12,w56_6⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+56,4,none⟩] s u ∧
        At (a := a) l u 60 ∧ bytes a u = m ∧
        HasWord u 13 (BitVec.ofNat 64 (blockBytes top)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 6 (BitVec.ofNat 64 k * 8) := by
    have step56 := one_slli e (off := 56) (src := 14) (dst := 6) pc (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 (k)) r14 (3) rfl
    have value56 : (BitVec.ofNat 64 (k)) <<< ((3 : BitVec 6).toNat) = BitVec.ofNat 64 k * 8 := by
      exact shlThree k
    rw [value56] at step56
    let s56 := regStep l.actualEntry 56 s 6 (BitVec.ofNat 64 k * 8)
    have run56 := step56.1
    have m56 := (bytes_mem_congr (a := a) (s := s56) (t := s) rfl).trans mem
    have w56_13 : HasWord s56 13 (BitVec.ofNat 64 (blockBytes top)) :=
      regStep_keeps r13 (by decide) (by decide) (by decide)
    have w56_16 : HasWord s56 16 (BitVec.ofNat 64 (want)) :=
      regStep_keeps r16 (by decide) (by decide) (by decide)
    have w56_14 : HasWord s56 14 (BitVec.ofNat 64 (k)) :=
      regStep_keeps r14 (by decide) (by decide) (by decide)
    have w56_15 : HasWord s56 15 (BitVec.ofNat 64 (blockBytes k)) :=
      regStep_keeps r15 (by decide) (by decide) (by decide)
    have w56_17 : HasWord s56 17 (p.state+968) :=
      regStep_keeps r17 (by decide) (by decide) (by decide)
    have w56_5 : HasWord s56 5 (BitVec.ofNat 64 (noBlock)) :=
      regStep_keeps r5 (by decide) (by decide) (by decide)
    have w56_10 : HasWord s56 10 (p.state) :=
      regStep_keeps r10 (by decide) (by decide) (by decide)
    have w56_12 : HasWord s56 12 (p.payload) :=
      regStep_keeps r12 (by decide) (by decide) (by decide)
    have w56_6 : HasWord s56 6 (BitVec.ofNat 64 k * 8) :=
      word_set (by decide) _
    exact ⟨s56,run56,step56.2,m56,w56_13,w56_16,w56_14,w56_15,w56_17,w56_5,w56_10,w56_12,w56_6⟩
  obtain ⟨s60,run60,pc60,m60,w60_13,w60_16,w60_14,w60_15,w60_17,w60_5,w60_10,w60_12,w60_6⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+60,4,none⟩] s56 u ∧
        At (a := a) l u 64 ∧ bytes a u = m ∧
        HasWord u 13 (BitVec.ofNat 64 (blockBytes top)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 6 (p.state + BitVec.ofNat 64 (headField k)) := by
    have step60 := one_add e (off := 60) (lhs := 17) (rhs := 6) (dst := 6) pc56 (by decide) (by decide) (by decide) (by decide)
      (p.state+968) (BitVec.ofNat 64 k * 8) w56_17 w56_6 rfl
    dsimp only at step60
    have value60 : (p.state+968) + (BitVec.ofNat 64 k * 8) = p.state + BitVec.ofNat 64 (headField k) := by
      exact slotAddr p k
    rw [value60] at step60
    let s60 := regStep l.actualEntry 60 s56 6 (p.state + BitVec.ofNat 64 (headField k))
    have run60 := step60.1
    have m60 := (bytes_mem_congr (a := a) (s := s60) (t := s56) rfl).trans m56
    have w60_13 : HasWord s60 13 (BitVec.ofNat 64 (blockBytes top)) :=
      regStep_keeps w56_13 (by decide) (by decide) (by decide)
    have w60_16 : HasWord s60 16 (BitVec.ofNat 64 (want)) :=
      regStep_keeps w56_16 (by decide) (by decide) (by decide)
    have w60_14 : HasWord s60 14 (BitVec.ofNat 64 (k)) :=
      regStep_keeps w56_14 (by decide) (by decide) (by decide)
    have w60_15 : HasWord s60 15 (BitVec.ofNat 64 (blockBytes k)) :=
      regStep_keeps w56_15 (by decide) (by decide) (by decide)
    have w60_17 : HasWord s60 17 (p.state+968) :=
      regStep_keeps w56_17 (by decide) (by decide) (by decide)
    have w60_5 : HasWord s60 5 (BitVec.ofNat 64 (noBlock)) :=
      regStep_keeps w56_5 (by decide) (by decide) (by decide)
    have w60_10 : HasWord s60 10 (p.state) :=
      regStep_keeps w56_10 (by decide) (by decide) (by decide)
    have w60_12 : HasWord s60 12 (p.payload) :=
      regStep_keeps w56_12 (by decide) (by decide) (by decide)
    have w60_6 : HasWord s60 6 (p.state + BitVec.ofNat 64 (headField k)) :=
      word_set (by decide) _
    exact ⟨s60,run60,step60.2,m60,w60_13,w60_16,w60_14,w60_15,w60_17,w60_5,w60_10,w60_12,w60_6⟩
  obtain ⟨s64,run64,pc64,m64,w64_13,w64_16,w64_14,w64_15,w64_17,w64_5,w64_10,w64_12,w64_7⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+64,4,some (.read,p.state + BitVec.ofNat 64 (headField k),8)⟩] s60 u ∧
        At (a := a) l u 68 ∧ bytes a u = m ∧
        HasWord u 13 (BitVec.ofNat 64 (blockBytes top)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 7 (BitVec.ofNat 64 (noBlock)) := by
    have step64 := one_load8 e (off := 64) (src := 6) (dst := 7) pc60 (by decide) (by decide) (by decide)
      (p.state + BitVec.ofNat 64 (headField k)) w60_6 (0) (p.state + BitVec.ofNat 64 (headField k)) rfl (by exact BitVec.add_zero _)
      (state_read e (off := headField k) (room) (head_aligned k))
    dsimp only at step64
    have value64 : mappedBytes (mapping a s60) (p.state + BitVec.ofNat 64 (headField k)) 8 = BitVec.ofNat 64 (noBlock) := by
      rw [mappedWord e room m60,absent]
    rw [value64] at step64
    let s64 := regStep l.actualEntry 64 s60 7 (BitVec.ofNat 64 (noBlock))
    have run64 := step64.1
    have obs64 : observe (address l.actualEntry 64) 64 s60 =
        ⟨p.entry+64,4,some (.read,p.state + BitVec.ofNat 64 (headField k),8)⟩ := by
      have word : s60.regs.get? .x6 = some (p.state + BitVec.ofNat 64 (headField k)) := w60_6
      simp only [observe,reg,word,Option.getD_some]
      rfl
    rw [obs64] at run64
    have m64 := (bytes_mem_congr (a := a) (s := s64) (t := s60) rfl).trans m60
    have w64_13 : HasWord s64 13 (BitVec.ofNat 64 (blockBytes top)) :=
      regStep_keeps w60_13 (by decide) (by decide) (by decide)
    have w64_16 : HasWord s64 16 (BitVec.ofNat 64 (want)) :=
      regStep_keeps w60_16 (by decide) (by decide) (by decide)
    have w64_14 : HasWord s64 14 (BitVec.ofNat 64 (k)) :=
      regStep_keeps w60_14 (by decide) (by decide) (by decide)
    have w64_15 : HasWord s64 15 (BitVec.ofNat 64 (blockBytes k)) :=
      regStep_keeps w60_15 (by decide) (by decide) (by decide)
    have w64_17 : HasWord s64 17 (p.state+968) :=
      regStep_keeps w60_17 (by decide) (by decide) (by decide)
    have w64_5 : HasWord s64 5 (BitVec.ofNat 64 (noBlock)) :=
      regStep_keeps w60_5 (by decide) (by decide) (by decide)
    have w64_10 : HasWord s64 10 (p.state) :=
      regStep_keeps w60_10 (by decide) (by decide) (by decide)
    have w64_12 : HasWord s64 12 (p.payload) :=
      regStep_keeps w60_12 (by decide) (by decide) (by decide)
    have w64_7 : HasWord s64 7 (BitVec.ofNat 64 (noBlock)) :=
      word_set (by decide) _
    exact ⟨s64,run64,step64.2,m64,w64_13,w64_16,w64_14,w64_15,w64_17,w64_5,w64_10,w64_12,w64_7⟩
  obtain ⟨s68,run68,pc68,m68,w68_13,w68_16,w68_14,w68_15,w68_17,w68_5,w68_10,w68_12⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+68,4,none⟩] s64 u ∧
        At (a := a) l u 72 ∧ bytes a u = m ∧
        HasWord u 13 (BitVec.ofNat 64 (blockBytes top)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) := by
    have step68 := one_branch e (off := 68) (lhs := 7) (rhs := 5) (dest := 88) pc64 (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 (noBlock)) (BitVec.ofNat 64 (noBlock)) w64_7 w64_5 (20) .BNE (by simp) rfl (branchTarget _ _ _ _ rfl) (by decide)
    dsimp only at step68
    have take68 : branchCond (BitVec.ofNat 64 (noBlock)) (BitVec.ofNat 64 (noBlock)) .BNE = false := by
      simp [branchCond]
    simp only [take68,Bool.false_eq_true,if_false,if_true] at step68
    let s68 := skipStep l.actualEntry 68 s64
    have run68 := step68.1
    have m68 := (bytes_mem_congr (a := a) (s := s68) (t := s64) rfl).trans m64
    have w68_13 : HasWord s68 13 (BitVec.ofNat 64 (blockBytes top)) :=
      skip_keeps w64_13 (by decide) (by decide)
    have w68_16 : HasWord s68 16 (BitVec.ofNat 64 (want)) :=
      skip_keeps w64_16 (by decide) (by decide)
    have w68_14 : HasWord s68 14 (BitVec.ofNat 64 (k)) :=
      skip_keeps w64_14 (by decide) (by decide)
    have w68_15 : HasWord s68 15 (BitVec.ofNat 64 (blockBytes k)) :=
      skip_keeps w64_15 (by decide) (by decide)
    have w68_17 : HasWord s68 17 (p.state+968) :=
      skip_keeps w64_17 (by decide) (by decide)
    have w68_5 : HasWord s68 5 (BitVec.ofNat 64 (noBlock)) :=
      skip_keeps w64_5 (by decide) (by decide)
    have w68_10 : HasWord s68 10 (p.state) :=
      skip_keeps w64_10 (by decide) (by decide)
    have w68_12 : HasWord s68 12 (p.payload) :=
      skip_keeps w64_12 (by decide) (by decide)
    exact ⟨s68,run68,step68.2,m68,w68_13,w68_16,w68_14,w68_15,w68_17,w68_5,w68_10,w68_12⟩
  obtain ⟨s72,run72,pc72,m72,w72_10,w72_12⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+72,4,none⟩] s68 u ∧
        At (a := a) l u 216 ∧ bytes a u = m ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) := by
    have step72 := one_branch e (off := 72) (lhs := 15) (rhs := 13) (dest := 216) pc68 (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 (blockBytes k)) (BitVec.ofNat 64 (blockBytes top)) w68_15 w68_13 (144) .BEQ (by simp) rfl (branchTarget _ _ _ _ rfl) (by decide)
    dsimp only at step72
    have take72 : branchCond (BitVec.ofNat 64 (blockBytes k)) (BitVec.ofNat 64 (blockBytes top)) .BEQ = true := by
      simp [branchCond,compare]
    simp only [take72,Bool.false_eq_true,if_false,if_true] at step72
    let s72 := jumpStep l.actualEntry 72 s68 (address l.actualEntry 216)
    have run72 := step72.1
    have m72 := (bytes_mem_congr (a := a) (s := s72) (t := s68) rfl).trans m68
    have w72_10 : HasWord s72 10 (p.state) :=
      jump_keeps w68_10 (by decide) (by decide)
    have w72_12 : HasWord s72 12 (p.payload) :=
      jump_keeps w68_12 (by decide) (by decide)
    exact ⟨s72,run72,step72.2,m72,w72_10,w72_12⟩
  exact ⟨s72,steps_append run56 (steps_append run60 (steps_append run64 (steps_append run68 (run72)))),pc72,m72,w72_10,w72_12⟩

end Quic.HeapAlloc.RISCV64
