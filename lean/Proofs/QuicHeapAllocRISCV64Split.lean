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

theorem divide (e : LoadedEntry l a) {start offset want k : Nat}
    (bound : k+1 < 64) (lower : want ≤ k)
    (aligned : (start+offset+blockBytes k)%8 = 0)
    (fits : start+offset+blockBytes k+24 ≤ a.extent) (header : fixedBytes ≤ a.extent)
    (h : Hold l a (.splitting start offset want (k+1)) m s) :
    Goes l a s (.divide start offset k) (.splitting start offset want k)
      (commit (buffers l.actualEntry a) m (splitWrites start offset k)) := by
  let p := buffers l.actualEntry a
  obtain ⟨pc,mem,r13,r11,r16,r14,r15,r17,r5,r10,r12⟩ := h
  obtain ⟨s128,run128,pc128,m128,w128_13,w128_11,w128_16,w128_14,w128_15,w128_17,w128_5,w128_10,w128_12⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+128,4,none⟩] s u ∧
        At (a := a) l u 132 ∧ bytes a u = m ∧
        HasWord u 13 (p.state + BitVec.ofNat 64 (start)) ∧
        HasWord u 11 (p.state + BitVec.ofNat 64 (start+offset)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 ((k+1))) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes (k+1))) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) := by
    have step128 := one_branch e (off := 128) (lhs := 14) (rhs := 16) (dest := 184) pc (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 ((k+1))) (BitVec.ofNat 64 (want)) r14 r16 (56) .BEQ (by simp) rfl (branchTarget _ _ _ _ rfl) (by decide)
    dsimp only at step128
    have take128 : branchCond (BitVec.ofNat 64 ((k+1))) (BitVec.ofNat 64 (want)) .BEQ = false := by
      simp [branchCond,smallEq (show k+1 < 2^64 by omega) (show want < 2^64 by omega),show k+1 ≠ want by omega]
    simp only [take128,Bool.false_eq_true,if_false,if_true] at step128
    let s128 := skipStep l.actualEntry 128 s
    have run128 := step128.1
    have m128 := (bytes_mem_congr (a := a) (s := s128) (t := s) rfl).trans mem
    have w128_13 : HasWord s128 13 (p.state + BitVec.ofNat 64 (start)) :=
      skip_keeps r13 (by decide) (by decide)
    have w128_11 : HasWord s128 11 (p.state + BitVec.ofNat 64 (start+offset)) :=
      skip_keeps r11 (by decide) (by decide)
    have w128_16 : HasWord s128 16 (BitVec.ofNat 64 (want)) :=
      skip_keeps r16 (by decide) (by decide)
    have w128_14 : HasWord s128 14 (BitVec.ofNat 64 ((k+1))) :=
      skip_keeps r14 (by decide) (by decide)
    have w128_15 : HasWord s128 15 (BitVec.ofNat 64 (blockBytes (k+1))) :=
      skip_keeps r15 (by decide) (by decide)
    have w128_17 : HasWord s128 17 (p.state+968) :=
      skip_keeps r17 (by decide) (by decide)
    have w128_5 : HasWord s128 5 (BitVec.ofNat 64 (noBlock)) :=
      skip_keeps r5 (by decide) (by decide)
    have w128_10 : HasWord s128 10 (p.state) :=
      skip_keeps r10 (by decide) (by decide)
    have w128_12 : HasWord s128 12 (p.payload) :=
      skip_keeps r12 (by decide) (by decide)
    exact ⟨s128,run128,step128.2,m128,w128_13,w128_11,w128_16,w128_14,w128_15,w128_17,w128_5,w128_10,w128_12⟩
  obtain ⟨s132,run132,pc132,m132,w132_13,w132_11,w132_16,w132_14,w132_15,w132_17,w132_5,w132_10,w132_12⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+132,4,none⟩] s128 u ∧
        At (a := a) l u 136 ∧ bytes a u = m ∧
        HasWord u 13 (p.state + BitVec.ofNat 64 (start)) ∧
        HasWord u 11 (p.state + BitVec.ofNat 64 (start+offset)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes (k+1))) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) := by
    have step132 := one_addi e (off := 132) (src := 14) (dst := 14) pc128 (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 ((k+1))) w128_14 (-1) rfl
    have value132 : (BitVec.ofNat 64 ((k+1))) + sign_extend (m := 64) (-1 : BitVec 12) = BitVec.ofNat 64 (k) := by
      rw [show sign_extend (m := 64) (-1 : BitVec 12) = (-1 : Address) by decide +kernel,← BitVec.sub_eq_add_neg,BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
    rw [value132] at step132
    let s132 := regStep l.actualEntry 132 s128 14 (BitVec.ofNat 64 (k))
    have run132 := step132.1
    have m132 := (bytes_mem_congr (a := a) (s := s132) (t := s128) rfl).trans m128
    have w132_13 : HasWord s132 13 (p.state + BitVec.ofNat 64 (start)) :=
      regStep_keeps w128_13 (by decide) (by decide) (by decide)
    have w132_11 : HasWord s132 11 (p.state + BitVec.ofNat 64 (start+offset)) :=
      regStep_keeps w128_11 (by decide) (by decide) (by decide)
    have w132_16 : HasWord s132 16 (BitVec.ofNat 64 (want)) :=
      regStep_keeps w128_16 (by decide) (by decide) (by decide)
    have w132_14 : HasWord s132 14 (BitVec.ofNat 64 (k)) :=
      word_set (by decide) _
    have w132_15 : HasWord s132 15 (BitVec.ofNat 64 (blockBytes (k+1))) :=
      regStep_keeps w128_15 (by decide) (by decide) (by decide)
    have w132_17 : HasWord s132 17 (p.state+968) :=
      regStep_keeps w128_17 (by decide) (by decide) (by decide)
    have w132_5 : HasWord s132 5 (BitVec.ofNat 64 (noBlock)) :=
      regStep_keeps w128_5 (by decide) (by decide) (by decide)
    have w132_10 : HasWord s132 10 (p.state) :=
      regStep_keeps w128_10 (by decide) (by decide) (by decide)
    have w132_12 : HasWord s132 12 (p.payload) :=
      regStep_keeps w128_12 (by decide) (by decide) (by decide)
    exact ⟨s132,run132,step132.2,m132,w132_13,w132_11,w132_16,w132_14,w132_15,w132_17,w132_5,w132_10,w132_12⟩
  obtain ⟨s136,run136,pc136,m136,w136_13,w136_11,w136_16,w136_14,w136_15,w136_17,w136_5,w136_10,w136_12⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+136,4,none⟩] s132 u ∧
        At (a := a) l u 140 ∧ bytes a u = m ∧
        HasWord u 13 (p.state + BitVec.ofNat 64 (start)) ∧
        HasWord u 11 (p.state + BitVec.ofNat 64 (start+offset)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) := by
    have step136 := one_srli e (off := 136) (src := 15) (dst := 15) pc132 (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 (blockBytes (k+1))) w132_15 (1) rfl
    have value136 : (BitVec.ofNat 64 (blockBytes (k+1))) >>> ((1 : BitVec 6).toNat) = BitVec.ofNat 64 (blockBytes k) := by
      exact shift_block (by omega) bound
    rw [value136] at step136
    let s136 := regStep l.actualEntry 136 s132 15 (BitVec.ofNat 64 (blockBytes k))
    have run136 := step136.1
    have m136 := (bytes_mem_congr (a := a) (s := s136) (t := s132) rfl).trans m132
    have w136_13 : HasWord s136 13 (p.state + BitVec.ofNat 64 (start)) :=
      regStep_keeps w132_13 (by decide) (by decide) (by decide)
    have w136_11 : HasWord s136 11 (p.state + BitVec.ofNat 64 (start+offset)) :=
      regStep_keeps w132_11 (by decide) (by decide) (by decide)
    have w136_16 : HasWord s136 16 (BitVec.ofNat 64 (want)) :=
      regStep_keeps w132_16 (by decide) (by decide) (by decide)
    have w136_14 : HasWord s136 14 (BitVec.ofNat 64 (k)) :=
      regStep_keeps w132_14 (by decide) (by decide) (by decide)
    have w136_15 : HasWord s136 15 (BitVec.ofNat 64 (blockBytes k)) :=
      word_set (by decide) _
    have w136_17 : HasWord s136 17 (p.state+968) :=
      regStep_keeps w132_17 (by decide) (by decide) (by decide)
    have w136_5 : HasWord s136 5 (BitVec.ofNat 64 (noBlock)) :=
      regStep_keeps w132_5 (by decide) (by decide) (by decide)
    have w136_10 : HasWord s136 10 (p.state) :=
      regStep_keeps w132_10 (by decide) (by decide) (by decide)
    have w136_12 : HasWord s136 12 (p.payload) :=
      regStep_keeps w132_12 (by decide) (by decide) (by decide)
    exact ⟨s136,run136,step136.2,m136,w136_13,w136_11,w136_16,w136_14,w136_15,w136_17,w136_5,w136_10,w136_12⟩
  obtain ⟨s140,run140,pc140,m140,w140_13,w140_11,w140_16,w140_14,w140_15,w140_17,w140_5,w140_10,w140_12,w140_6⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+140,4,none⟩] s136 u ∧
        At (a := a) l u 144 ∧ bytes a u = m ∧
        HasWord u 13 (p.state + BitVec.ofNat 64 (start)) ∧
        HasWord u 11 (p.state + BitVec.ofNat 64 (start+offset)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 6 (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k))) := by
    have step140 := one_add e (off := 140) (lhs := 11) (rhs := 15) (dst := 6) pc136 (by decide) (by decide) (by decide) (by decide)
      (p.state + BitVec.ofNat 64 (start+offset)) (BitVec.ofNat 64 (blockBytes k)) w136_11 w136_15 rfl
    dsimp only at step140
    have value140 : (p.state + BitVec.ofNat 64 (start+offset)) + (BitVec.ofNat 64 (blockBytes k)) = p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)) := by
      rw [stateAdd,Nat.add_assoc]
    rw [value140] at step140
    let s140 := regStep l.actualEntry 140 s136 6 (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)))
    have run140 := step140.1
    have m140 := (bytes_mem_congr (a := a) (s := s140) (t := s136) rfl).trans m136
    have w140_13 : HasWord s140 13 (p.state + BitVec.ofNat 64 (start)) :=
      regStep_keeps w136_13 (by decide) (by decide) (by decide)
    have w140_11 : HasWord s140 11 (p.state + BitVec.ofNat 64 (start+offset)) :=
      regStep_keeps w136_11 (by decide) (by decide) (by decide)
    have w140_16 : HasWord s140 16 (BitVec.ofNat 64 (want)) :=
      regStep_keeps w136_16 (by decide) (by decide) (by decide)
    have w140_14 : HasWord s140 14 (BitVec.ofNat 64 (k)) :=
      regStep_keeps w136_14 (by decide) (by decide) (by decide)
    have w140_15 : HasWord s140 15 (BitVec.ofNat 64 (blockBytes k)) :=
      regStep_keeps w136_15 (by decide) (by decide) (by decide)
    have w140_17 : HasWord s140 17 (p.state+968) :=
      regStep_keeps w136_17 (by decide) (by decide) (by decide)
    have w140_5 : HasWord s140 5 (BitVec.ofNat 64 (noBlock)) :=
      regStep_keeps w136_5 (by decide) (by decide) (by decide)
    have w140_10 : HasWord s140 10 (p.state) :=
      regStep_keeps w136_10 (by decide) (by decide) (by decide)
    have w140_12 : HasWord s140 12 (p.payload) :=
      regStep_keeps w136_12 (by decide) (by decide) (by decide)
    have w140_6 : HasWord s140 6 (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k))) :=
      word_set (by decide) _
    exact ⟨s140,run140,step140.2,m140,w140_13,w140_11,w140_16,w140_14,w140_15,w140_17,w140_5,w140_10,w140_12,w140_6⟩
  obtain ⟨s144,run144,pc144,m144,w144_13,w144_11,w144_16,w144_14,w144_15,w144_17,w144_5,w144_10,w144_12,w144_6⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+144,4,some (.write,p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)),4)⟩] s140 u ∧
        At (a := a) l u 148 ∧ bytes a u = (relocate p ⟨start+(offset+blockBytes k),4,k⟩).apply (m) ∧
        HasWord u 13 (p.state + BitVec.ofNat 64 (start)) ∧
        HasWord u 11 (p.state + BitVec.ofNat 64 (start+offset)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 6 (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k))) := by
    have scope144 := grantStore e (d := start+(offset+blockBytes k)) (w := 4) (by decide) (by omega) (by omega)
    have step144 := one_store4 e (off := 144) (base := 6) (src := 14) pc140 (by decide) (by decide) (by decide)
      (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k))) (BitVec.ofNat 64 (k)) (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k))) w140_6 w140_14 (0) rfl
      (by exact BitVec.add_zero _) scope144.1 scope144.2
    dsimp only at step144
    let s144 := storeStep l.actualEntry 144 s140 (a.physical (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)))) 4 ((BitVec.ofNat 64 (k)).setWidth (8*4))
    have run144 := step144.1
    have obs144 : observe (address l.actualEntry 144) 144 s140 =
        ⟨p.entry+144,4,some (.write,p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)),4)⟩ := by
      have word : s140.regs.get? .x6 = some (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k))) := w140_6
      simp only [observe,reg,word,Option.getD_some]
      rfl
    rw [obs144] at run144
    have m144 := writeMemory e (s := s140) (off := 144) (d := start+(offset+blockBytes k)) (w := 4) (k) (by decide)
      (by omega) scope144.1 m140
    have w144_13 : HasWord s144 13 (p.state + BitVec.ofNat 64 (start)) :=
      store_keeps w140_13 (by decide) (by decide)
    have w144_11 : HasWord s144 11 (p.state + BitVec.ofNat 64 (start+offset)) :=
      store_keeps w140_11 (by decide) (by decide)
    have w144_16 : HasWord s144 16 (BitVec.ofNat 64 (want)) :=
      store_keeps w140_16 (by decide) (by decide)
    have w144_14 : HasWord s144 14 (BitVec.ofNat 64 (k)) :=
      store_keeps w140_14 (by decide) (by decide)
    have w144_15 : HasWord s144 15 (BitVec.ofNat 64 (blockBytes k)) :=
      store_keeps w140_15 (by decide) (by decide)
    have w144_17 : HasWord s144 17 (p.state+968) :=
      store_keeps w140_17 (by decide) (by decide)
    have w144_5 : HasWord s144 5 (BitVec.ofNat 64 (noBlock)) :=
      store_keeps w140_5 (by decide) (by decide)
    have w144_10 : HasWord s144 10 (p.state) :=
      store_keeps w140_10 (by decide) (by decide)
    have w144_12 : HasWord s144 12 (p.payload) :=
      store_keeps w140_12 (by decide) (by decide)
    have w144_6 : HasWord s144 6 (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k))) :=
      store_keeps w140_6 (by decide) (by decide)
    exact ⟨s144,run144,step144.2,m144,w144_13,w144_11,w144_16,w144_14,w144_15,w144_17,w144_5,w144_10,w144_12,w144_6⟩
  obtain ⟨s148,run148,pc148,m148,w148_13,w148_11,w148_16,w148_14,w148_15,w148_17,w148_5,w148_10,w148_12,w148_6,w148_7⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+148,4,none⟩] s144 u ∧
        At (a := a) l u 152 ∧ bytes a u = (relocate p ⟨start+(offset+blockBytes k),4,k⟩).apply (m) ∧
        HasWord u 13 (p.state + BitVec.ofNat 64 (start)) ∧
        HasWord u 11 (p.state + BitVec.ofNat 64 (start+offset)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 6 (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k))) ∧
        HasWord u 7 (BitVec.ofNat 64 (1)) := by
    have step148 := one_addi e (off := 148) (src := 0) (dst := 7) pc144 (by decide) (by decide) (by decide)
      (0) (by rfl) (1) rfl
    have value148 : (0) + sign_extend (m := 64) (1 : BitVec 12) = BitVec.ofNat 64 (1) := by
      rfl
    rw [value148] at step148
    let s148 := regStep l.actualEntry 148 s144 7 (BitVec.ofNat 64 (1))
    have run148 := step148.1
    have m148 := (bytes_mem_congr (a := a) (s := s148) (t := s144) rfl).trans m144
    have w148_13 : HasWord s148 13 (p.state + BitVec.ofNat 64 (start)) :=
      regStep_keeps w144_13 (by decide) (by decide) (by decide)
    have w148_11 : HasWord s148 11 (p.state + BitVec.ofNat 64 (start+offset)) :=
      regStep_keeps w144_11 (by decide) (by decide) (by decide)
    have w148_16 : HasWord s148 16 (BitVec.ofNat 64 (want)) :=
      regStep_keeps w144_16 (by decide) (by decide) (by decide)
    have w148_14 : HasWord s148 14 (BitVec.ofNat 64 (k)) :=
      regStep_keeps w144_14 (by decide) (by decide) (by decide)
    have w148_15 : HasWord s148 15 (BitVec.ofNat 64 (blockBytes k)) :=
      regStep_keeps w144_15 (by decide) (by decide) (by decide)
    have w148_17 : HasWord s148 17 (p.state+968) :=
      regStep_keeps w144_17 (by decide) (by decide) (by decide)
    have w148_5 : HasWord s148 5 (BitVec.ofNat 64 (noBlock)) :=
      regStep_keeps w144_5 (by decide) (by decide) (by decide)
    have w148_10 : HasWord s148 10 (p.state) :=
      regStep_keeps w144_10 (by decide) (by decide) (by decide)
    have w148_12 : HasWord s148 12 (p.payload) :=
      regStep_keeps w144_12 (by decide) (by decide) (by decide)
    have w148_6 : HasWord s148 6 (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k))) :=
      regStep_keeps w144_6 (by decide) (by decide) (by decide)
    have w148_7 : HasWord s148 7 (BitVec.ofNat 64 (1)) :=
      word_set (by decide) _
    exact ⟨s148,run148,step148.2,m148,w148_13,w148_11,w148_16,w148_14,w148_15,w148_17,w148_5,w148_10,w148_12,w148_6,w148_7⟩
  obtain ⟨s152,run152,pc152,m152,w152_13,w152_11,w152_16,w152_14,w152_15,w152_17,w152_5,w152_10,w152_12,w152_6⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+152,4,some (.write,p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)+4),4)⟩] s148 u ∧
        At (a := a) l u 156 ∧ bytes a u = (relocate p ⟨start+(offset+blockBytes k)+4,4,1⟩).apply ((relocate p ⟨start+(offset+blockBytes k),4,k⟩).apply (m)) ∧
        HasWord u 13 (p.state + BitVec.ofNat 64 (start)) ∧
        HasWord u 11 (p.state + BitVec.ofNat 64 (start+offset)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 6 (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k))) := by
    have scope152 := grantStore e (d := start+(offset+blockBytes k)+4) (w := 4) (by decide) (by omega) (by omega)
    have step152 := one_store4 e (off := 152) (base := 6) (src := 7) pc148 (by decide) (by decide) (by decide)
      (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k))) (BitVec.ofNat 64 (1)) (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)+4)) w148_6 w148_7 (4) rfl
      (by exact stateAdd _ _ _) scope152.1 scope152.2
    dsimp only at step152
    let s152 := storeStep l.actualEntry 152 s148 (a.physical (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)+4))) 4 ((BitVec.ofNat 64 (1)).setWidth (8*4))
    have run152 := step152.1
    have obs152 : observe (address l.actualEntry 152) 152 s148 =
        ⟨p.entry+152,4,some (.write,p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)+4),4)⟩ := by
      have word : s148.regs.get? .x6 = some (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k))) := w148_6
      simp only [observe,reg,word,Option.getD_some]
      rw [← stateAdd p _ 4]; rfl
    rw [obs152] at run152
    have m152 := writeMemory e (s := s148) (off := 152) (d := start+(offset+blockBytes k)+4) (w := 4) (1) (by decide)
      (by omega) scope152.1 m148
    have w152_13 : HasWord s152 13 (p.state + BitVec.ofNat 64 (start)) :=
      store_keeps w148_13 (by decide) (by decide)
    have w152_11 : HasWord s152 11 (p.state + BitVec.ofNat 64 (start+offset)) :=
      store_keeps w148_11 (by decide) (by decide)
    have w152_16 : HasWord s152 16 (BitVec.ofNat 64 (want)) :=
      store_keeps w148_16 (by decide) (by decide)
    have w152_14 : HasWord s152 14 (BitVec.ofNat 64 (k)) :=
      store_keeps w148_14 (by decide) (by decide)
    have w152_15 : HasWord s152 15 (BitVec.ofNat 64 (blockBytes k)) :=
      store_keeps w148_15 (by decide) (by decide)
    have w152_17 : HasWord s152 17 (p.state+968) :=
      store_keeps w148_17 (by decide) (by decide)
    have w152_5 : HasWord s152 5 (BitVec.ofNat 64 (noBlock)) :=
      store_keeps w148_5 (by decide) (by decide)
    have w152_10 : HasWord s152 10 (p.state) :=
      store_keeps w148_10 (by decide) (by decide)
    have w152_12 : HasWord s152 12 (p.payload) :=
      store_keeps w148_12 (by decide) (by decide)
    have w152_6 : HasWord s152 6 (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k))) :=
      store_keeps w148_6 (by decide) (by decide)
    exact ⟨s152,run152,step152.2,m152,w152_13,w152_11,w152_16,w152_14,w152_15,w152_17,w152_5,w152_10,w152_12,w152_6⟩
  obtain ⟨s156,run156,pc156,m156,w156_13,w156_11,w156_16,w156_14,w156_15,w156_17,w156_5,w156_10,w156_12,w156_6⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+156,4,some (.write,p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)+8),8)⟩] s152 u ∧
        At (a := a) l u 160 ∧ bytes a u = (relocate p ⟨start+(offset+blockBytes k)+8,8,noBlock⟩).apply ((relocate p ⟨start+(offset+blockBytes k)+4,4,1⟩).apply ((relocate p ⟨start+(offset+blockBytes k),4,k⟩).apply (m))) ∧
        HasWord u 13 (p.state + BitVec.ofNat 64 (start)) ∧
        HasWord u 11 (p.state + BitVec.ofNat 64 (start+offset)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 6 (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k))) := by
    have scope156 := grantStore e (d := start+(offset+blockBytes k)+8) (w := 8) (by decide) (by omega) (by omega)
    have step156 := one_store8 e (off := 156) (base := 6) (src := 5) pc152 (by decide) (by decide) (by decide)
      (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k))) (BitVec.ofNat 64 (noBlock)) (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)+8)) w152_6 w152_5 (8) rfl
      (by exact stateAdd _ _ _) scope156.1 scope156.2
    dsimp only at step156
    let s156 := storeStep l.actualEntry 156 s152 (a.physical (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)+8))) 8 ((BitVec.ofNat 64 (noBlock)).setWidth (8*8))
    have run156 := step156.1
    have obs156 : observe (address l.actualEntry 156) 156 s152 =
        ⟨p.entry+156,4,some (.write,p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)+8),8)⟩ := by
      have word : s152.regs.get? .x6 = some (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k))) := w152_6
      simp only [observe,reg,word,Option.getD_some]
      rw [← stateAdd p _ 8]; rfl
    rw [obs156] at run156
    have m156 := writeMemory e (s := s152) (off := 156) (d := start+(offset+blockBytes k)+8) (w := 8) (noBlock) (by decide)
      (by omega) scope156.1 m152
    have w156_13 : HasWord s156 13 (p.state + BitVec.ofNat 64 (start)) :=
      store_keeps w152_13 (by decide) (by decide)
    have w156_11 : HasWord s156 11 (p.state + BitVec.ofNat 64 (start+offset)) :=
      store_keeps w152_11 (by decide) (by decide)
    have w156_16 : HasWord s156 16 (BitVec.ofNat 64 (want)) :=
      store_keeps w152_16 (by decide) (by decide)
    have w156_14 : HasWord s156 14 (BitVec.ofNat 64 (k)) :=
      store_keeps w152_14 (by decide) (by decide)
    have w156_15 : HasWord s156 15 (BitVec.ofNat 64 (blockBytes k)) :=
      store_keeps w152_15 (by decide) (by decide)
    have w156_17 : HasWord s156 17 (p.state+968) :=
      store_keeps w152_17 (by decide) (by decide)
    have w156_5 : HasWord s156 5 (BitVec.ofNat 64 (noBlock)) :=
      store_keeps w152_5 (by decide) (by decide)
    have w156_10 : HasWord s156 10 (p.state) :=
      store_keeps w152_10 (by decide) (by decide)
    have w156_12 : HasWord s156 12 (p.payload) :=
      store_keeps w152_12 (by decide) (by decide)
    have w156_6 : HasWord s156 6 (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k))) :=
      store_keeps w152_6 (by decide) (by decide)
    exact ⟨s156,run156,step156.2,m156,w156_13,w156_11,w156_16,w156_14,w156_15,w156_17,w156_5,w156_10,w156_12,w156_6⟩
  obtain ⟨s160,run160,pc160,m160,w160_13,w160_11,w160_16,w160_14,w160_15,w160_17,w160_5,w160_10,w160_12,w160_6⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+160,4,some (.write,p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)+16),8)⟩] s156 u ∧
        At (a := a) l u 164 ∧ bytes a u = (relocate p ⟨start+(offset+blockBytes k)+16,8,noBlock⟩).apply ((relocate p ⟨start+(offset+blockBytes k)+8,8,noBlock⟩).apply ((relocate p ⟨start+(offset+blockBytes k)+4,4,1⟩).apply ((relocate p ⟨start+(offset+blockBytes k),4,k⟩).apply (m)))) ∧
        HasWord u 13 (p.state + BitVec.ofNat 64 (start)) ∧
        HasWord u 11 (p.state + BitVec.ofNat 64 (start+offset)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 6 (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k))) := by
    have scope160 := grantStore e (d := start+(offset+blockBytes k)+16) (w := 8) (by decide) (by omega) (by omega)
    have step160 := one_store8 e (off := 160) (base := 6) (src := 5) pc156 (by decide) (by decide) (by decide)
      (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k))) (BitVec.ofNat 64 (noBlock)) (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)+16)) w156_6 w156_5 (16) rfl
      (by exact stateAdd _ _ _) scope160.1 scope160.2
    dsimp only at step160
    let s160 := storeStep l.actualEntry 160 s156 (a.physical (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)+16))) 8 ((BitVec.ofNat 64 (noBlock)).setWidth (8*8))
    have run160 := step160.1
    have obs160 : observe (address l.actualEntry 160) 160 s156 =
        ⟨p.entry+160,4,some (.write,p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)+16),8)⟩ := by
      have word : s156.regs.get? .x6 = some (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k))) := w156_6
      simp only [observe,reg,word,Option.getD_some]
      rw [← stateAdd p _ 16]; rfl
    rw [obs160] at run160
    have m160 := writeMemory e (s := s156) (off := 160) (d := start+(offset+blockBytes k)+16) (w := 8) (noBlock) (by decide)
      (by omega) scope160.1 m156
    have w160_13 : HasWord s160 13 (p.state + BitVec.ofNat 64 (start)) :=
      store_keeps w156_13 (by decide) (by decide)
    have w160_11 : HasWord s160 11 (p.state + BitVec.ofNat 64 (start+offset)) :=
      store_keeps w156_11 (by decide) (by decide)
    have w160_16 : HasWord s160 16 (BitVec.ofNat 64 (want)) :=
      store_keeps w156_16 (by decide) (by decide)
    have w160_14 : HasWord s160 14 (BitVec.ofNat 64 (k)) :=
      store_keeps w156_14 (by decide) (by decide)
    have w160_15 : HasWord s160 15 (BitVec.ofNat 64 (blockBytes k)) :=
      store_keeps w156_15 (by decide) (by decide)
    have w160_17 : HasWord s160 17 (p.state+968) :=
      store_keeps w156_17 (by decide) (by decide)
    have w160_5 : HasWord s160 5 (BitVec.ofNat 64 (noBlock)) :=
      store_keeps w156_5 (by decide) (by decide)
    have w160_10 : HasWord s160 10 (p.state) :=
      store_keeps w156_10 (by decide) (by decide)
    have w160_12 : HasWord s160 12 (p.payload) :=
      store_keeps w156_12 (by decide) (by decide)
    have w160_6 : HasWord s160 6 (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k))) :=
      store_keeps w156_6 (by decide) (by decide)
    exact ⟨s160,run160,step160.2,m160,w160_13,w160_11,w160_16,w160_14,w160_15,w160_17,w160_5,w160_10,w160_12,w160_6⟩
  obtain ⟨s164,run164,pc164,m164,w164_13,w164_11,w164_16,w164_14,w164_15,w164_17,w164_5,w164_10,w164_12,w164_6⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+164,4,none⟩] s160 u ∧
        At (a := a) l u 168 ∧ bytes a u = (relocate p ⟨start+(offset+blockBytes k)+16,8,noBlock⟩).apply ((relocate p ⟨start+(offset+blockBytes k)+8,8,noBlock⟩).apply ((relocate p ⟨start+(offset+blockBytes k)+4,4,1⟩).apply ((relocate p ⟨start+(offset+blockBytes k),4,k⟩).apply (m)))) ∧
        HasWord u 13 (p.state + BitVec.ofNat 64 (start)) ∧
        HasWord u 11 (p.state + BitVec.ofNat 64 (start+offset)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 6 (BitVec.ofNat 64 (offset+blockBytes k)) := by
    have step164 := one_sub e (off := 164) (lhs := 6) (rhs := 13) (dst := 6) pc160 (by decide) (by decide) (by decide) (by decide)
      (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k))) (p.state + BitVec.ofNat 64 (start)) w160_6 w160_13 rfl
    dsimp only at step164
    have value164 : (p.state + BitVec.ofNat 64 (start+(offset+blockBytes k))) - (p.state + BitVec.ofNat 64 (start)) = BitVec.ofNat 64 (offset+blockBytes k) := by
      rw [← stateAdd, BitVec.add_comm (p.state + BitVec.ofNat 64 start),BitVec.add_sub_cancel]
    rw [value164] at step164
    let s164 := regStep l.actualEntry 164 s160 6 (BitVec.ofNat 64 (offset+blockBytes k))
    have run164 := step164.1
    have m164 := (bytes_mem_congr (a := a) (s := s164) (t := s160) rfl).trans m160
    have w164_13 : HasWord s164 13 (p.state + BitVec.ofNat 64 (start)) :=
      regStep_keeps w160_13 (by decide) (by decide) (by decide)
    have w164_11 : HasWord s164 11 (p.state + BitVec.ofNat 64 (start+offset)) :=
      regStep_keeps w160_11 (by decide) (by decide) (by decide)
    have w164_16 : HasWord s164 16 (BitVec.ofNat 64 (want)) :=
      regStep_keeps w160_16 (by decide) (by decide) (by decide)
    have w164_14 : HasWord s164 14 (BitVec.ofNat 64 (k)) :=
      regStep_keeps w160_14 (by decide) (by decide) (by decide)
    have w164_15 : HasWord s164 15 (BitVec.ofNat 64 (blockBytes k)) :=
      regStep_keeps w160_15 (by decide) (by decide) (by decide)
    have w164_17 : HasWord s164 17 (p.state+968) :=
      regStep_keeps w160_17 (by decide) (by decide) (by decide)
    have w164_5 : HasWord s164 5 (BitVec.ofNat 64 (noBlock)) :=
      regStep_keeps w160_5 (by decide) (by decide) (by decide)
    have w164_10 : HasWord s164 10 (p.state) :=
      regStep_keeps w160_10 (by decide) (by decide) (by decide)
    have w164_12 : HasWord s164 12 (p.payload) :=
      regStep_keeps w160_12 (by decide) (by decide) (by decide)
    have w164_6 : HasWord s164 6 (BitVec.ofNat 64 (offset+blockBytes k)) :=
      word_set (by decide) _
    exact ⟨s164,run164,step164.2,m164,w164_13,w164_11,w164_16,w164_14,w164_15,w164_17,w164_5,w164_10,w164_12,w164_6⟩
  obtain ⟨s168,run168,pc168,m168,w168_13,w168_11,w168_16,w168_14,w168_15,w168_17,w168_5,w168_10,w168_12,w168_6,w168_7⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+168,4,none⟩] s164 u ∧
        At (a := a) l u 172 ∧ bytes a u = (relocate p ⟨start+(offset+blockBytes k)+16,8,noBlock⟩).apply ((relocate p ⟨start+(offset+blockBytes k)+8,8,noBlock⟩).apply ((relocate p ⟨start+(offset+blockBytes k)+4,4,1⟩).apply ((relocate p ⟨start+(offset+blockBytes k),4,k⟩).apply (m)))) ∧
        HasWord u 13 (p.state + BitVec.ofNat 64 (start)) ∧
        HasWord u 11 (p.state + BitVec.ofNat 64 (start+offset)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 6 (BitVec.ofNat 64 (offset+blockBytes k)) ∧
        HasWord u 7 (BitVec.ofNat 64 k * 8) := by
    have step168 := one_slli e (off := 168) (src := 14) (dst := 7) pc164 (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 (k)) w164_14 (3) rfl
    have value168 : (BitVec.ofNat 64 (k)) <<< ((3 : BitVec 6).toNat) = BitVec.ofNat 64 k * 8 := by
      exact shlThree k
    rw [value168] at step168
    let s168 := regStep l.actualEntry 168 s164 7 (BitVec.ofNat 64 k * 8)
    have run168 := step168.1
    have m168 := (bytes_mem_congr (a := a) (s := s168) (t := s164) rfl).trans m164
    have w168_13 : HasWord s168 13 (p.state + BitVec.ofNat 64 (start)) :=
      regStep_keeps w164_13 (by decide) (by decide) (by decide)
    have w168_11 : HasWord s168 11 (p.state + BitVec.ofNat 64 (start+offset)) :=
      regStep_keeps w164_11 (by decide) (by decide) (by decide)
    have w168_16 : HasWord s168 16 (BitVec.ofNat 64 (want)) :=
      regStep_keeps w164_16 (by decide) (by decide) (by decide)
    have w168_14 : HasWord s168 14 (BitVec.ofNat 64 (k)) :=
      regStep_keeps w164_14 (by decide) (by decide) (by decide)
    have w168_15 : HasWord s168 15 (BitVec.ofNat 64 (blockBytes k)) :=
      regStep_keeps w164_15 (by decide) (by decide) (by decide)
    have w168_17 : HasWord s168 17 (p.state+968) :=
      regStep_keeps w164_17 (by decide) (by decide) (by decide)
    have w168_5 : HasWord s168 5 (BitVec.ofNat 64 (noBlock)) :=
      regStep_keeps w164_5 (by decide) (by decide) (by decide)
    have w168_10 : HasWord s168 10 (p.state) :=
      regStep_keeps w164_10 (by decide) (by decide) (by decide)
    have w168_12 : HasWord s168 12 (p.payload) :=
      regStep_keeps w164_12 (by decide) (by decide) (by decide)
    have w168_6 : HasWord s168 6 (BitVec.ofNat 64 (offset+blockBytes k)) :=
      regStep_keeps w164_6 (by decide) (by decide) (by decide)
    have w168_7 : HasWord s168 7 (BitVec.ofNat 64 k * 8) :=
      word_set (by decide) _
    exact ⟨s168,run168,step168.2,m168,w168_13,w168_11,w168_16,w168_14,w168_15,w168_17,w168_5,w168_10,w168_12,w168_6,w168_7⟩
  obtain ⟨s172,run172,pc172,m172,w172_13,w172_11,w172_16,w172_14,w172_15,w172_17,w172_5,w172_10,w172_12,w172_6,w172_7⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+172,4,none⟩] s168 u ∧
        At (a := a) l u 176 ∧ bytes a u = (relocate p ⟨start+(offset+blockBytes k)+16,8,noBlock⟩).apply ((relocate p ⟨start+(offset+blockBytes k)+8,8,noBlock⟩).apply ((relocate p ⟨start+(offset+blockBytes k)+4,4,1⟩).apply ((relocate p ⟨start+(offset+blockBytes k),4,k⟩).apply (m)))) ∧
        HasWord u 13 (p.state + BitVec.ofNat 64 (start)) ∧
        HasWord u 11 (p.state + BitVec.ofNat 64 (start+offset)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 6 (BitVec.ofNat 64 (offset+blockBytes k)) ∧
        HasWord u 7 (p.state + BitVec.ofNat 64 (headField k)) := by
    have step172 := one_add e (off := 172) (lhs := 17) (rhs := 7) (dst := 7) pc168 (by decide) (by decide) (by decide) (by decide)
      (p.state+968) (BitVec.ofNat 64 k * 8) w168_17 w168_7 rfl
    dsimp only at step172
    have value172 : (p.state+968) + (BitVec.ofNat 64 k * 8) = p.state + BitVec.ofNat 64 (headField k) := by
      exact slotAddr p k
    rw [value172] at step172
    let s172 := regStep l.actualEntry 172 s168 7 (p.state + BitVec.ofNat 64 (headField k))
    have run172 := step172.1
    have m172 := (bytes_mem_congr (a := a) (s := s172) (t := s168) rfl).trans m168
    have w172_13 : HasWord s172 13 (p.state + BitVec.ofNat 64 (start)) :=
      regStep_keeps w168_13 (by decide) (by decide) (by decide)
    have w172_11 : HasWord s172 11 (p.state + BitVec.ofNat 64 (start+offset)) :=
      regStep_keeps w168_11 (by decide) (by decide) (by decide)
    have w172_16 : HasWord s172 16 (BitVec.ofNat 64 (want)) :=
      regStep_keeps w168_16 (by decide) (by decide) (by decide)
    have w172_14 : HasWord s172 14 (BitVec.ofNat 64 (k)) :=
      regStep_keeps w168_14 (by decide) (by decide) (by decide)
    have w172_15 : HasWord s172 15 (BitVec.ofNat 64 (blockBytes k)) :=
      regStep_keeps w168_15 (by decide) (by decide) (by decide)
    have w172_17 : HasWord s172 17 (p.state+968) :=
      regStep_keeps w168_17 (by decide) (by decide) (by decide)
    have w172_5 : HasWord s172 5 (BitVec.ofNat 64 (noBlock)) :=
      regStep_keeps w168_5 (by decide) (by decide) (by decide)
    have w172_10 : HasWord s172 10 (p.state) :=
      regStep_keeps w168_10 (by decide) (by decide) (by decide)
    have w172_12 : HasWord s172 12 (p.payload) :=
      regStep_keeps w168_12 (by decide) (by decide) (by decide)
    have w172_6 : HasWord s172 6 (BitVec.ofNat 64 (offset+blockBytes k)) :=
      regStep_keeps w168_6 (by decide) (by decide) (by decide)
    have w172_7 : HasWord s172 7 (p.state + BitVec.ofNat 64 (headField k)) :=
      word_set (by decide) _
    exact ⟨s172,run172,step172.2,m172,w172_13,w172_11,w172_16,w172_14,w172_15,w172_17,w172_5,w172_10,w172_12,w172_6,w172_7⟩
  obtain ⟨s176,run176,pc176,m176,w176_13,w176_11,w176_16,w176_14,w176_15,w176_17,w176_5,w176_10,w176_12⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+176,4,some (.write,p.state + BitVec.ofNat 64 (headField k),8)⟩] s172 u ∧
        At (a := a) l u 180 ∧ bytes a u = (relocate p ⟨headField k,8,offset+blockBytes k⟩).apply ((relocate p ⟨start+(offset+blockBytes k)+16,8,noBlock⟩).apply ((relocate p ⟨start+(offset+blockBytes k)+8,8,noBlock⟩).apply ((relocate p ⟨start+(offset+blockBytes k)+4,4,1⟩).apply ((relocate p ⟨start+(offset+blockBytes k),4,k⟩).apply (m))))) ∧
        HasWord u 13 (p.state + BitVec.ofNat 64 (start)) ∧
        HasWord u 11 (p.state + BitVec.ofNat 64 (start+offset)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) := by
    have scope176 := grantStore e (d := headField k) (w := 8) (by decide) (head_aligned k) (Nat.le_trans (head_fits (by omega)) header)
    have step176 := one_store8 e (off := 176) (base := 7) (src := 6) pc172 (by decide) (by decide) (by decide)
      (p.state + BitVec.ofNat 64 (headField k)) (BitVec.ofNat 64 (offset+blockBytes k)) (p.state + BitVec.ofNat 64 (headField k)) w172_7 w172_6 (0) rfl
      (by exact BitVec.add_zero _) scope176.1 scope176.2
    dsimp only at step176
    let s176 := storeStep l.actualEntry 176 s172 (a.physical (p.state + BitVec.ofNat 64 (headField k))) 8 ((BitVec.ofNat 64 (offset+blockBytes k)).setWidth (8*8))
    have run176 := step176.1
    have obs176 : observe (address l.actualEntry 176) 176 s172 =
        ⟨p.entry+176,4,some (.write,p.state + BitVec.ofNat 64 (headField k),8)⟩ := by
      have word : s172.regs.get? .x7 = some (p.state + BitVec.ofNat 64 (headField k)) := w172_7
      simp only [observe,reg,word,Option.getD_some]
      rfl
    rw [obs176] at run176
    have m176 := writeMemory e (s := s172) (off := 176) (d := headField k) (w := 8) (offset+blockBytes k) (by decide)
      (Nat.le_trans (head_fits (by omega)) header) scope176.1 m172
    have w176_13 : HasWord s176 13 (p.state + BitVec.ofNat 64 (start)) :=
      store_keeps w172_13 (by decide) (by decide)
    have w176_11 : HasWord s176 11 (p.state + BitVec.ofNat 64 (start+offset)) :=
      store_keeps w172_11 (by decide) (by decide)
    have w176_16 : HasWord s176 16 (BitVec.ofNat 64 (want)) :=
      store_keeps w172_16 (by decide) (by decide)
    have w176_14 : HasWord s176 14 (BitVec.ofNat 64 (k)) :=
      store_keeps w172_14 (by decide) (by decide)
    have w176_15 : HasWord s176 15 (BitVec.ofNat 64 (blockBytes k)) :=
      store_keeps w172_15 (by decide) (by decide)
    have w176_17 : HasWord s176 17 (p.state+968) :=
      store_keeps w172_17 (by decide) (by decide)
    have w176_5 : HasWord s176 5 (BitVec.ofNat 64 (noBlock)) :=
      store_keeps w172_5 (by decide) (by decide)
    have w176_10 : HasWord s176 10 (p.state) :=
      store_keeps w172_10 (by decide) (by decide)
    have w176_12 : HasWord s176 12 (p.payload) :=
      store_keeps w172_12 (by decide) (by decide)
    exact ⟨s176,run176,step176.2,m176,w176_13,w176_11,w176_16,w176_14,w176_15,w176_17,w176_5,w176_10,w176_12⟩
  obtain ⟨s180,run180,pc180,m180,w180_13,w180_11,w180_16,w180_14,w180_15,w180_17,w180_5,w180_10,w180_12⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+180,4,none⟩] s176 u ∧
        At (a := a) l u 128 ∧ bytes a u = (relocate p ⟨headField k,8,offset+blockBytes k⟩).apply ((relocate p ⟨start+(offset+blockBytes k)+16,8,noBlock⟩).apply ((relocate p ⟨start+(offset+blockBytes k)+8,8,noBlock⟩).apply ((relocate p ⟨start+(offset+blockBytes k)+4,4,1⟩).apply ((relocate p ⟨start+(offset+blockBytes k),4,k⟩).apply (m))))) ∧
        HasWord u 13 (p.state + BitVec.ofNat 64 (start)) ∧
        HasWord u 11 (p.state + BitVec.ofNat 64 (start+offset)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) := by
    have step180 := one_jal e (off := 180) (dest := 128) pc176 (by decide) (-52) rfl (branchTarget _ _ _ _ rfl) (by decide)
    let s180 := jumpStep l.actualEntry 180 s176 (address l.actualEntry 128)
    have run180 := step180.1
    have m180 := (bytes_mem_congr (a := a) (s := s180) (t := s176) rfl).trans m176
    have w180_13 : HasWord s180 13 (p.state + BitVec.ofNat 64 (start)) :=
      jump_keeps w176_13 (by decide) (by decide)
    have w180_11 : HasWord s180 11 (p.state + BitVec.ofNat 64 (start+offset)) :=
      jump_keeps w176_11 (by decide) (by decide)
    have w180_16 : HasWord s180 16 (BitVec.ofNat 64 (want)) :=
      jump_keeps w176_16 (by decide) (by decide)
    have w180_14 : HasWord s180 14 (BitVec.ofNat 64 (k)) :=
      jump_keeps w176_14 (by decide) (by decide)
    have w180_15 : HasWord s180 15 (BitVec.ofNat 64 (blockBytes k)) :=
      jump_keeps w176_15 (by decide) (by decide)
    have w180_17 : HasWord s180 17 (p.state+968) :=
      jump_keeps w176_17 (by decide) (by decide)
    have w180_5 : HasWord s180 5 (BitVec.ofNat 64 (noBlock)) :=
      jump_keeps w176_5 (by decide) (by decide)
    have w180_10 : HasWord s180 10 (p.state) :=
      jump_keeps w176_10 (by decide) (by decide)
    have w180_12 : HasWord s180 12 (p.payload) :=
      jump_keeps w176_12 (by decide) (by decide)
    exact ⟨s180,run180,step180.2,m180,w180_13,w180_11,w180_16,w180_14,w180_15,w180_17,w180_5,w180_10,w180_12⟩
  exact ⟨s180,steps_append run128 (steps_append run132 (steps_append run136 (steps_append run140 (steps_append run144 (steps_append run148 (steps_append run152 (steps_append run156 (steps_append run160 (steps_append run164 (steps_append run168 (steps_append run172 (steps_append run176 (run180))))))))))))),pc180,m180,w180_13,w180_11,w180_16,w180_14,w180_15,w180_17,w180_5,w180_10,w180_12⟩

end Quic.HeapAlloc.RISCV64
