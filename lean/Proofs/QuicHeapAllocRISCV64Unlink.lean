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

theorem unlink (e : LoadedEntry l a) {want k offset next : Nat}
    (heap : Heap (stateBytes m (buffers l.actualEntry a)) a.extent)
    (bound : k < 64) (head : packed (buffers l.actualEntry a) m (headField k) = offset)
    (present : offset ≠ noBlock) (block : ⟨offset,k,true⟩ ∈ heap.blocks)
    (read : packed (buffers l.actualEntry a) m (heap.start+offset+8) = next)
    (succ : next ≠ noBlock → ⟨next,k,true⟩ ∈ heap.blocks)
    (h : Hold l a (.scan heap.top want k) m s) :
    Goes l a s (.unlink heap.start k offset next) (.splitting heap.start offset want k)
      (commit (buffers l.actualEntry a) m (takeWrites heap.start k next)) := by
  let p := buffers l.actualEntry a
  obtain ⟨pc,mem,r13,r16,r14,r15,r17,r5,r10,r12⟩ := h

  have fixed : fixedBytes ≤ a.extent := by have limits := heap.containsHeap; omega
  have startFits : 944+8 ≤ a.extent := by unfold fixedBytes at fixed; omega
  have room := Nat.le_trans (head_fits bound) fixed
  have offsetBound := readBound (buffers l.actualEntry a) m (headField k)
  rw [head] at offsetBound
  have startAligned := heap.startAligned
  obtain ⟨idxAligned,idxFits⟩ := offset_free_bounds heap block
  have nextRoom : heap.start+offset+8+8 ≤ a.extent := by omega
  have nextBound := readBound (buffers l.actualEntry a) m (heap.start+offset+8)
  rw [read] at nextBound
  obtain ⟨s56,run56,pc56,m56,w56_13,w56_16,w56_14,w56_15,w56_17,w56_5,w56_10,w56_12,w56_6⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+56,4,none⟩] s u ∧
        At (a := a) l u 60 ∧ bytes a u = m ∧
        HasWord u 13 (BitVec.ofNat 64 (blockBytes heap.top)) ∧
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
    have w56_13 : HasWord s56 13 (BitVec.ofNat 64 (blockBytes heap.top)) :=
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
        HasWord u 13 (BitVec.ofNat 64 (blockBytes heap.top)) ∧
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
    have w60_13 : HasWord s60 13 (BitVec.ofNat 64 (blockBytes heap.top)) :=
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
        HasWord u 13 (BitVec.ofNat 64 (blockBytes heap.top)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 7 (BitVec.ofNat 64 (offset)) := by
    have step64 := one_load8 e (off := 64) (src := 6) (dst := 7) pc60 (by decide) (by decide) (by decide)
      (p.state + BitVec.ofNat 64 (headField k)) w60_6 (0) (p.state + BitVec.ofNat 64 (headField k)) rfl (by exact BitVec.add_zero _)
      (state_read e (off := headField k) (room) (head_aligned k))
    dsimp only at step64
    have value64 : mappedBytes (mapping a s60) (p.state + BitVec.ofNat 64 (headField k)) 8 = BitVec.ofNat 64 (offset) := by
      rw [mappedWord e room m60,head]
    rw [value64] at step64
    let s64 := regStep l.actualEntry 64 s60 7 (BitVec.ofNat 64 (offset))
    have run64 := step64.1
    have obs64 : observe (address l.actualEntry 64) 64 s60 =
        ⟨p.entry+64,4,some (.read,p.state + BitVec.ofNat 64 (headField k),8)⟩ := by
      have word : s60.regs.get? .x6 = some (p.state + BitVec.ofNat 64 (headField k)) := w60_6
      simp only [observe,reg,word,Option.getD_some]
      rfl
    rw [obs64] at run64
    have m64 := (bytes_mem_congr (a := a) (s := s64) (t := s60) rfl).trans m60
    have w64_13 : HasWord s64 13 (BitVec.ofNat 64 (blockBytes heap.top)) :=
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
    have w64_7 : HasWord s64 7 (BitVec.ofNat 64 (offset)) :=
      word_set (by decide) _
    exact ⟨s64,run64,step64.2,m64,w64_13,w64_16,w64_14,w64_15,w64_17,w64_5,w64_10,w64_12,w64_7⟩
  obtain ⟨s68,run68,pc68,m68,w68_13,w68_16,w68_14,w68_15,w68_17,w68_5,w68_10,w68_12,w68_7⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+68,4,none⟩] s64 u ∧
        At (a := a) l u 88 ∧ bytes a u = m ∧
        HasWord u 13 (BitVec.ofNat 64 (blockBytes heap.top)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 7 (BitVec.ofNat 64 (offset)) := by
    have step68 := one_branch e (off := 68) (lhs := 7) (rhs := 5) (dest := 88) pc64 (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 (offset)) (BitVec.ofNat 64 (noBlock)) w64_7 w64_5 (20) .BNE (by simp) rfl (branchTarget _ _ _ _ rfl) (by decide)
    dsimp only at step68
    have take68 : branchCond (BitVec.ofNat 64 (offset)) (BitVec.ofNat 64 (noBlock)) .BNE = true := by
      simp [branchCond,smallEq offsetBound (show noBlock < 2^64 by decide),present]
    simp only [take68,Bool.false_eq_true,if_false,if_true] at step68
    let s68 := jumpStep l.actualEntry 68 s64 (address l.actualEntry 88)
    have run68 := step68.1
    have m68 := (bytes_mem_congr (a := a) (s := s68) (t := s64) rfl).trans m64
    have w68_13 : HasWord s68 13 (BitVec.ofNat 64 (blockBytes heap.top)) :=
      jump_keeps w64_13 (by decide) (by decide)
    have w68_16 : HasWord s68 16 (BitVec.ofNat 64 (want)) :=
      jump_keeps w64_16 (by decide) (by decide)
    have w68_14 : HasWord s68 14 (BitVec.ofNat 64 (k)) :=
      jump_keeps w64_14 (by decide) (by decide)
    have w68_15 : HasWord s68 15 (BitVec.ofNat 64 (blockBytes k)) :=
      jump_keeps w64_15 (by decide) (by decide)
    have w68_17 : HasWord s68 17 (p.state+968) :=
      jump_keeps w64_17 (by decide) (by decide)
    have w68_5 : HasWord s68 5 (BitVec.ofNat 64 (noBlock)) :=
      jump_keeps w64_5 (by decide) (by decide)
    have w68_10 : HasWord s68 10 (p.state) :=
      jump_keeps w64_10 (by decide) (by decide)
    have w68_12 : HasWord s68 12 (p.payload) :=
      jump_keeps w64_12 (by decide) (by decide)
    have w68_7 : HasWord s68 7 (BitVec.ofNat 64 (offset)) :=
      jump_keeps w64_7 (by decide) (by decide)
    exact ⟨s68,run68,step68.2,m68,w68_13,w68_16,w68_14,w68_15,w68_17,w68_5,w68_10,w68_12,w68_7⟩
  obtain ⟨s88,run88,pc88,m88,w88_13,w88_16,w88_14,w88_15,w88_17,w88_5,w88_10,w88_12,w88_7⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+88,4,some (.read,p.state + BitVec.ofNat 64 (944),8)⟩] s68 u ∧
        At (a := a) l u 92 ∧ bytes a u = m ∧
        HasWord u 13 (BitVec.ofNat 64 (heap.start)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 7 (BitVec.ofNat 64 (offset)) := by
    have step88 := one_load8 e (off := 88) (src := 10) (dst := 13) pc68 (by decide) (by decide) (by decide)
      (p.state) w68_10 (944) (p.state + BitVec.ofNat 64 (944)) rfl (by rfl)
      (state_read e (off := 944) (startFits) (by decide))
    dsimp only at step88
    have value88 : mappedBytes (mapping a s68) (p.state + BitVec.ofNat 64 (944)) 8 = BitVec.ofNat 64 (heap.start) := by
      exact (mappedWord e startFits m68).trans (congrArg (BitVec.ofNat 64) heap.startWord)
    rw [value88] at step88
    let s88 := regStep l.actualEntry 88 s68 13 (BitVec.ofNat 64 (heap.start))
    have run88 := step88.1
    have obs88 : observe (address l.actualEntry 88) 88 s68 =
        ⟨p.entry+88,4,some (.read,p.state + BitVec.ofNat 64 (944),8)⟩ := by
      have word : s68.regs.get? .x10 = some (p.state) := w68_10
      simp only [observe,reg,word,Option.getD_some]
      rfl
    rw [obs88] at run88
    have m88 := (bytes_mem_congr (a := a) (s := s88) (t := s68) rfl).trans m68
    have w88_13 : HasWord s88 13 (BitVec.ofNat 64 (heap.start)) :=
      word_set (by decide) _
    have w88_16 : HasWord s88 16 (BitVec.ofNat 64 (want)) :=
      regStep_keeps w68_16 (by decide) (by decide) (by decide)
    have w88_14 : HasWord s88 14 (BitVec.ofNat 64 (k)) :=
      regStep_keeps w68_14 (by decide) (by decide) (by decide)
    have w88_15 : HasWord s88 15 (BitVec.ofNat 64 (blockBytes k)) :=
      regStep_keeps w68_15 (by decide) (by decide) (by decide)
    have w88_17 : HasWord s88 17 (p.state+968) :=
      regStep_keeps w68_17 (by decide) (by decide) (by decide)
    have w88_5 : HasWord s88 5 (BitVec.ofNat 64 (noBlock)) :=
      regStep_keeps w68_5 (by decide) (by decide) (by decide)
    have w88_10 : HasWord s88 10 (p.state) :=
      regStep_keeps w68_10 (by decide) (by decide) (by decide)
    have w88_12 : HasWord s88 12 (p.payload) :=
      regStep_keeps w68_12 (by decide) (by decide) (by decide)
    have w88_7 : HasWord s88 7 (BitVec.ofNat 64 (offset)) :=
      regStep_keeps w68_7 (by decide) (by decide) (by decide)
    exact ⟨s88,run88,step88.2,m88,w88_13,w88_16,w88_14,w88_15,w88_17,w88_5,w88_10,w88_12,w88_7⟩
  obtain ⟨s92,run92,pc92,m92,w92_13,w92_16,w92_14,w92_15,w92_17,w92_5,w92_10,w92_12,w92_7⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+92,4,none⟩] s88 u ∧
        At (a := a) l u 96 ∧ bytes a u = m ∧
        HasWord u 13 (p.state + BitVec.ofNat 64 (heap.start)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 7 (BitVec.ofNat 64 (offset)) := by
    have step92 := one_add e (off := 92) (lhs := 10) (rhs := 13) (dst := 13) pc88 (by decide) (by decide) (by decide) (by decide)
      (p.state) (BitVec.ofNat 64 (heap.start)) w88_10 w88_13 rfl
    dsimp only at step92
    have value92 : (p.state) + (BitVec.ofNat 64 (heap.start)) = p.state + BitVec.ofNat 64 (heap.start) := by
      rfl
    rw [value92] at step92
    let s92 := regStep l.actualEntry 92 s88 13 (p.state + BitVec.ofNat 64 (heap.start))
    have run92 := step92.1
    have m92 := (bytes_mem_congr (a := a) (s := s92) (t := s88) rfl).trans m88
    have w92_13 : HasWord s92 13 (p.state + BitVec.ofNat 64 (heap.start)) :=
      word_set (by decide) _
    have w92_16 : HasWord s92 16 (BitVec.ofNat 64 (want)) :=
      regStep_keeps w88_16 (by decide) (by decide) (by decide)
    have w92_14 : HasWord s92 14 (BitVec.ofNat 64 (k)) :=
      regStep_keeps w88_14 (by decide) (by decide) (by decide)
    have w92_15 : HasWord s92 15 (BitVec.ofNat 64 (blockBytes k)) :=
      regStep_keeps w88_15 (by decide) (by decide) (by decide)
    have w92_17 : HasWord s92 17 (p.state+968) :=
      regStep_keeps w88_17 (by decide) (by decide) (by decide)
    have w92_5 : HasWord s92 5 (BitVec.ofNat 64 (noBlock)) :=
      regStep_keeps w88_5 (by decide) (by decide) (by decide)
    have w92_10 : HasWord s92 10 (p.state) :=
      regStep_keeps w88_10 (by decide) (by decide) (by decide)
    have w92_12 : HasWord s92 12 (p.payload) :=
      regStep_keeps w88_12 (by decide) (by decide) (by decide)
    have w92_7 : HasWord s92 7 (BitVec.ofNat 64 (offset)) :=
      regStep_keeps w88_7 (by decide) (by decide) (by decide)
    exact ⟨s92,run92,step92.2,m92,w92_13,w92_16,w92_14,w92_15,w92_17,w92_5,w92_10,w92_12,w92_7⟩
  obtain ⟨s96,run96,pc96,m96,w96_13,w96_16,w96_14,w96_15,w96_17,w96_5,w96_10,w96_12,w96_11⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+96,4,none⟩] s92 u ∧
        At (a := a) l u 100 ∧ bytes a u = m ∧
        HasWord u 13 (p.state + BitVec.ofNat 64 (heap.start)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 11 (p.state + BitVec.ofNat 64 (heap.start+offset)) := by
    have step96 := one_add e (off := 96) (lhs := 13) (rhs := 7) (dst := 11) pc92 (by decide) (by decide) (by decide) (by decide)
      (p.state + BitVec.ofNat 64 (heap.start)) (BitVec.ofNat 64 (offset)) w92_13 w92_7 rfl
    dsimp only at step96
    have value96 : (p.state + BitVec.ofNat 64 (heap.start)) + (BitVec.ofNat 64 (offset)) = p.state + BitVec.ofNat 64 (heap.start+offset) := by
      exact stateAdd _ _ _
    rw [value96] at step96
    let s96 := regStep l.actualEntry 96 s92 11 (p.state + BitVec.ofNat 64 (heap.start+offset))
    have run96 := step96.1
    have m96 := (bytes_mem_congr (a := a) (s := s96) (t := s92) rfl).trans m92
    have w96_13 : HasWord s96 13 (p.state + BitVec.ofNat 64 (heap.start)) :=
      regStep_keeps w92_13 (by decide) (by decide) (by decide)
    have w96_16 : HasWord s96 16 (BitVec.ofNat 64 (want)) :=
      regStep_keeps w92_16 (by decide) (by decide) (by decide)
    have w96_14 : HasWord s96 14 (BitVec.ofNat 64 (k)) :=
      regStep_keeps w92_14 (by decide) (by decide) (by decide)
    have w96_15 : HasWord s96 15 (BitVec.ofNat 64 (blockBytes k)) :=
      regStep_keeps w92_15 (by decide) (by decide) (by decide)
    have w96_17 : HasWord s96 17 (p.state+968) :=
      regStep_keeps w92_17 (by decide) (by decide) (by decide)
    have w96_5 : HasWord s96 5 (BitVec.ofNat 64 (noBlock)) :=
      regStep_keeps w92_5 (by decide) (by decide) (by decide)
    have w96_10 : HasWord s96 10 (p.state) :=
      regStep_keeps w92_10 (by decide) (by decide) (by decide)
    have w96_12 : HasWord s96 12 (p.payload) :=
      regStep_keeps w92_12 (by decide) (by decide) (by decide)
    have w96_11 : HasWord s96 11 (p.state + BitVec.ofNat 64 (heap.start+offset)) :=
      word_set (by decide) _
    exact ⟨s96,run96,step96.2,m96,w96_13,w96_16,w96_14,w96_15,w96_17,w96_5,w96_10,w96_12,w96_11⟩
  obtain ⟨s100,run100,pc100,m100,w100_13,w100_16,w100_14,w100_15,w100_17,w100_5,w100_10,w100_12,w100_11,w100_6⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+100,4,some (.read,p.state + BitVec.ofNat 64 (heap.start+offset+8),8)⟩] s96 u ∧
        At (a := a) l u 104 ∧ bytes a u = m ∧
        HasWord u 13 (p.state + BitVec.ofNat 64 (heap.start)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 11 (p.state + BitVec.ofNat 64 (heap.start+offset)) ∧
        HasWord u 6 (BitVec.ofNat 64 (next)) := by
    have step100 := one_load8 e (off := 100) (src := 11) (dst := 6) pc96 (by decide) (by decide) (by decide)
      (p.state + BitVec.ofNat 64 (heap.start+offset)) w96_11 (8) (p.state + BitVec.ofNat 64 (heap.start+offset+8)) rfl (by exact stateAdd _ _ _)
      (state_read e (off := heap.start+offset+8) (nextRoom) (by omega))
    dsimp only at step100
    have value100 : mappedBytes (mapping a s96) (p.state + BitVec.ofNat 64 (heap.start+offset+8)) 8 = BitVec.ofNat 64 (next) := by
      rw [mappedWord e nextRoom m96,read]
    rw [value100] at step100
    let s100 := regStep l.actualEntry 100 s96 6 (BitVec.ofNat 64 (next))
    have run100 := step100.1
    have obs100 : observe (address l.actualEntry 100) 100 s96 =
        ⟨p.entry+100,4,some (.read,p.state + BitVec.ofNat 64 (heap.start+offset+8),8)⟩ := by
      have word : s96.regs.get? .x11 = some (p.state + BitVec.ofNat 64 (heap.start+offset)) := w96_11
      simp only [observe,reg,word,Option.getD_some]
      rw [← stateAdd p _ 8]; rfl
    rw [obs100] at run100
    have m100 := (bytes_mem_congr (a := a) (s := s100) (t := s96) rfl).trans m96
    have w100_13 : HasWord s100 13 (p.state + BitVec.ofNat 64 (heap.start)) :=
      regStep_keeps w96_13 (by decide) (by decide) (by decide)
    have w100_16 : HasWord s100 16 (BitVec.ofNat 64 (want)) :=
      regStep_keeps w96_16 (by decide) (by decide) (by decide)
    have w100_14 : HasWord s100 14 (BitVec.ofNat 64 (k)) :=
      regStep_keeps w96_14 (by decide) (by decide) (by decide)
    have w100_15 : HasWord s100 15 (BitVec.ofNat 64 (blockBytes k)) :=
      regStep_keeps w96_15 (by decide) (by decide) (by decide)
    have w100_17 : HasWord s100 17 (p.state+968) :=
      regStep_keeps w96_17 (by decide) (by decide) (by decide)
    have w100_5 : HasWord s100 5 (BitVec.ofNat 64 (noBlock)) :=
      regStep_keeps w96_5 (by decide) (by decide) (by decide)
    have w100_10 : HasWord s100 10 (p.state) :=
      regStep_keeps w96_10 (by decide) (by decide) (by decide)
    have w100_12 : HasWord s100 12 (p.payload) :=
      regStep_keeps w96_12 (by decide) (by decide) (by decide)
    have w100_11 : HasWord s100 11 (p.state + BitVec.ofNat 64 (heap.start+offset)) :=
      regStep_keeps w96_11 (by decide) (by decide) (by decide)
    have w100_6 : HasWord s100 6 (BitVec.ofNat 64 (next)) :=
      word_set (by decide) _
    exact ⟨s100,run100,step100.2,m100,w100_13,w100_16,w100_14,w100_15,w100_17,w100_5,w100_10,w100_12,w100_11,w100_6⟩
  obtain ⟨s104,run104,pc104,m104,w104_13,w104_16,w104_14,w104_15,w104_17,w104_5,w104_10,w104_12,w104_11,w104_6,w104_7⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+104,4,none⟩] s100 u ∧
        At (a := a) l u 108 ∧ bytes a u = m ∧
        HasWord u 13 (p.state + BitVec.ofNat 64 (heap.start)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 11 (p.state + BitVec.ofNat 64 (heap.start+offset)) ∧
        HasWord u 6 (BitVec.ofNat 64 (next)) ∧
        HasWord u 7 (BitVec.ofNat 64 k * 8) := by
    have step104 := one_slli e (off := 104) (src := 14) (dst := 7) pc100 (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 (k)) w100_14 (3) rfl
    have value104 : (BitVec.ofNat 64 (k)) <<< ((3 : BitVec 6).toNat) = BitVec.ofNat 64 k * 8 := by
      exact shlThree k
    rw [value104] at step104
    let s104 := regStep l.actualEntry 104 s100 7 (BitVec.ofNat 64 k * 8)
    have run104 := step104.1
    have m104 := (bytes_mem_congr (a := a) (s := s104) (t := s100) rfl).trans m100
    have w104_13 : HasWord s104 13 (p.state + BitVec.ofNat 64 (heap.start)) :=
      regStep_keeps w100_13 (by decide) (by decide) (by decide)
    have w104_16 : HasWord s104 16 (BitVec.ofNat 64 (want)) :=
      regStep_keeps w100_16 (by decide) (by decide) (by decide)
    have w104_14 : HasWord s104 14 (BitVec.ofNat 64 (k)) :=
      regStep_keeps w100_14 (by decide) (by decide) (by decide)
    have w104_15 : HasWord s104 15 (BitVec.ofNat 64 (blockBytes k)) :=
      regStep_keeps w100_15 (by decide) (by decide) (by decide)
    have w104_17 : HasWord s104 17 (p.state+968) :=
      regStep_keeps w100_17 (by decide) (by decide) (by decide)
    have w104_5 : HasWord s104 5 (BitVec.ofNat 64 (noBlock)) :=
      regStep_keeps w100_5 (by decide) (by decide) (by decide)
    have w104_10 : HasWord s104 10 (p.state) :=
      regStep_keeps w100_10 (by decide) (by decide) (by decide)
    have w104_12 : HasWord s104 12 (p.payload) :=
      regStep_keeps w100_12 (by decide) (by decide) (by decide)
    have w104_11 : HasWord s104 11 (p.state + BitVec.ofNat 64 (heap.start+offset)) :=
      regStep_keeps w100_11 (by decide) (by decide) (by decide)
    have w104_6 : HasWord s104 6 (BitVec.ofNat 64 (next)) :=
      regStep_keeps w100_6 (by decide) (by decide) (by decide)
    have w104_7 : HasWord s104 7 (BitVec.ofNat 64 k * 8) :=
      word_set (by decide) _
    exact ⟨s104,run104,step104.2,m104,w104_13,w104_16,w104_14,w104_15,w104_17,w104_5,w104_10,w104_12,w104_11,w104_6,w104_7⟩
  obtain ⟨s108,run108,pc108,m108,w108_13,w108_16,w108_14,w108_15,w108_17,w108_5,w108_10,w108_12,w108_11,w108_6,w108_7⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+108,4,none⟩] s104 u ∧
        At (a := a) l u 112 ∧ bytes a u = m ∧
        HasWord u 13 (p.state + BitVec.ofNat 64 (heap.start)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 11 (p.state + BitVec.ofNat 64 (heap.start+offset)) ∧
        HasWord u 6 (BitVec.ofNat 64 (next)) ∧
        HasWord u 7 (p.state + BitVec.ofNat 64 (headField k)) := by
    have step108 := one_add e (off := 108) (lhs := 17) (rhs := 7) (dst := 7) pc104 (by decide) (by decide) (by decide) (by decide)
      (p.state+968) (BitVec.ofNat 64 k * 8) w104_17 w104_7 rfl
    dsimp only at step108
    have value108 : (p.state+968) + (BitVec.ofNat 64 k * 8) = p.state + BitVec.ofNat 64 (headField k) := by
      exact slotAddr p k
    rw [value108] at step108
    let s108 := regStep l.actualEntry 108 s104 7 (p.state + BitVec.ofNat 64 (headField k))
    have run108 := step108.1
    have m108 := (bytes_mem_congr (a := a) (s := s108) (t := s104) rfl).trans m104
    have w108_13 : HasWord s108 13 (p.state + BitVec.ofNat 64 (heap.start)) :=
      regStep_keeps w104_13 (by decide) (by decide) (by decide)
    have w108_16 : HasWord s108 16 (BitVec.ofNat 64 (want)) :=
      regStep_keeps w104_16 (by decide) (by decide) (by decide)
    have w108_14 : HasWord s108 14 (BitVec.ofNat 64 (k)) :=
      regStep_keeps w104_14 (by decide) (by decide) (by decide)
    have w108_15 : HasWord s108 15 (BitVec.ofNat 64 (blockBytes k)) :=
      regStep_keeps w104_15 (by decide) (by decide) (by decide)
    have w108_17 : HasWord s108 17 (p.state+968) :=
      regStep_keeps w104_17 (by decide) (by decide) (by decide)
    have w108_5 : HasWord s108 5 (BitVec.ofNat 64 (noBlock)) :=
      regStep_keeps w104_5 (by decide) (by decide) (by decide)
    have w108_10 : HasWord s108 10 (p.state) :=
      regStep_keeps w104_10 (by decide) (by decide) (by decide)
    have w108_12 : HasWord s108 12 (p.payload) :=
      regStep_keeps w104_12 (by decide) (by decide) (by decide)
    have w108_11 : HasWord s108 11 (p.state + BitVec.ofNat 64 (heap.start+offset)) :=
      regStep_keeps w104_11 (by decide) (by decide) (by decide)
    have w108_6 : HasWord s108 6 (BitVec.ofNat 64 (next)) :=
      regStep_keeps w104_6 (by decide) (by decide) (by decide)
    have w108_7 : HasWord s108 7 (p.state + BitVec.ofNat 64 (headField k)) :=
      word_set (by decide) _
    exact ⟨s108,run108,step108.2,m108,w108_13,w108_16,w108_14,w108_15,w108_17,w108_5,w108_10,w108_12,w108_11,w108_6,w108_7⟩
  obtain ⟨s112,run112,pc112,m112,w112_13,w112_16,w112_14,w112_15,w112_17,w112_5,w112_10,w112_12,w112_11,w112_6⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+112,4,some (.write,p.state + BitVec.ofNat 64 (headField k),8)⟩] s108 u ∧
        At (a := a) l u 116 ∧ bytes a u = (relocate p ⟨headField k,8,next⟩).apply (m) ∧
        HasWord u 13 (p.state + BitVec.ofNat 64 (heap.start)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 14 (BitVec.ofNat 64 (k)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
        HasWord u 17 (p.state+968) ∧
        HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 11 (p.state + BitVec.ofNat 64 (heap.start+offset)) ∧
        HasWord u 6 (BitVec.ofNat 64 (next)) := by
    have scope112 := grantStore e (d := headField k) (w := 8) (by decide) (head_aligned k) (room)
    have step112 := one_store8 e (off := 112) (base := 7) (src := 6) pc108 (by decide) (by decide) (by decide)
      (p.state + BitVec.ofNat 64 (headField k)) (BitVec.ofNat 64 (next)) (p.state + BitVec.ofNat 64 (headField k)) w108_7 w108_6 (0) rfl
      (by exact BitVec.add_zero _) scope112.1 scope112.2
    dsimp only at step112
    let s112 := storeStep l.actualEntry 112 s108 (a.physical (p.state + BitVec.ofNat 64 (headField k))) 8 ((BitVec.ofNat 64 (next)).setWidth (8*8))
    have run112 := step112.1
    have obs112 : observe (address l.actualEntry 112) 112 s108 =
        ⟨p.entry+112,4,some (.write,p.state + BitVec.ofNat 64 (headField k),8)⟩ := by
      have word : s108.regs.get? .x7 = some (p.state + BitVec.ofNat 64 (headField k)) := w108_7
      simp only [observe,reg,word,Option.getD_some]
      rfl
    rw [obs112] at run112
    have m112 := writeMemory e (s := s108) (off := 112) (d := headField k) (w := 8) (next) (by decide)
      (room) scope112.1 m108
    have w112_13 : HasWord s112 13 (p.state + BitVec.ofNat 64 (heap.start)) :=
      store_keeps w108_13 (by decide) (by decide)
    have w112_16 : HasWord s112 16 (BitVec.ofNat 64 (want)) :=
      store_keeps w108_16 (by decide) (by decide)
    have w112_14 : HasWord s112 14 (BitVec.ofNat 64 (k)) :=
      store_keeps w108_14 (by decide) (by decide)
    have w112_15 : HasWord s112 15 (BitVec.ofNat 64 (blockBytes k)) :=
      store_keeps w108_15 (by decide) (by decide)
    have w112_17 : HasWord s112 17 (p.state+968) :=
      store_keeps w108_17 (by decide) (by decide)
    have w112_5 : HasWord s112 5 (BitVec.ofNat 64 (noBlock)) :=
      store_keeps w108_5 (by decide) (by decide)
    have w112_10 : HasWord s112 10 (p.state) :=
      store_keeps w108_10 (by decide) (by decide)
    have w112_12 : HasWord s112 12 (p.payload) :=
      store_keeps w108_12 (by decide) (by decide)
    have w112_11 : HasWord s112 11 (p.state + BitVec.ofNat 64 (heap.start+offset)) :=
      store_keeps w108_11 (by decide) (by decide)
    have w112_6 : HasWord s112 6 (BitVec.ofNat 64 (next)) :=
      store_keeps w108_6 (by decide) (by decide)
    exact ⟨s112,run112,step112.2,m112,w112_13,w112_16,w112_14,w112_15,w112_17,w112_5,w112_10,w112_12,w112_11,w112_6⟩

  unfold Goes
  by_cases no : next = noBlock
  · simp only [rvTrace,takeWrites,if_pos no,List.append_nil]
    obtain ⟨s116,run116,pc116,m116,w116_13,w116_16,w116_14,w116_15,w116_17,w116_5,w116_10,w116_12,w116_11⟩ :
        ∃ u, Steps l.actualEntry [⟨p.entry+116,4,none⟩] s112 u ∧
          At (a := a) l u 128 ∧ bytes a u = (relocate p ⟨headField k,8,next⟩).apply (m) ∧
          HasWord u 13 (p.state + BitVec.ofNat 64 (heap.start)) ∧
          HasWord u 16 (BitVec.ofNat 64 (want)) ∧
          HasWord u 14 (BitVec.ofNat 64 (k)) ∧
          HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
          HasWord u 17 (p.state+968) ∧
          HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
          HasWord u 10 (p.state) ∧
          HasWord u 12 (p.payload) ∧
          HasWord u 11 (p.state + BitVec.ofNat 64 (heap.start+offset)) := by
      have step116 := one_branch e (off := 116) (lhs := 6) (rhs := 5) (dest := 128) pc112 (by decide) (by decide) (by decide)
        (BitVec.ofNat 64 (next)) (BitVec.ofNat 64 (noBlock)) w112_6 w112_5 (12) .BEQ (by simp) rfl (branchTarget _ _ _ _ rfl) (by decide)
      dsimp only at step116
      have take116 : branchCond (BitVec.ofNat 64 (next)) (BitVec.ofNat 64 (noBlock)) .BEQ = true := by
        simp [branchCond,smallEq nextBound (show noBlock < 2^64 by decide),no]
      simp only [take116,Bool.false_eq_true,if_false,if_true] at step116
      let s116 := jumpStep l.actualEntry 116 s112 (address l.actualEntry 128)
      have run116 := step116.1
      have m116 := (bytes_mem_congr (a := a) (s := s116) (t := s112) rfl).trans m112
      have w116_13 : HasWord s116 13 (p.state + BitVec.ofNat 64 (heap.start)) :=
        jump_keeps w112_13 (by decide) (by decide)
      have w116_16 : HasWord s116 16 (BitVec.ofNat 64 (want)) :=
        jump_keeps w112_16 (by decide) (by decide)
      have w116_14 : HasWord s116 14 (BitVec.ofNat 64 (k)) :=
        jump_keeps w112_14 (by decide) (by decide)
      have w116_15 : HasWord s116 15 (BitVec.ofNat 64 (blockBytes k)) :=
        jump_keeps w112_15 (by decide) (by decide)
      have w116_17 : HasWord s116 17 (p.state+968) :=
        jump_keeps w112_17 (by decide) (by decide)
      have w116_5 : HasWord s116 5 (BitVec.ofNat 64 (noBlock)) :=
        jump_keeps w112_5 (by decide) (by decide)
      have w116_10 : HasWord s116 10 (p.state) :=
        jump_keeps w112_10 (by decide) (by decide)
      have w116_12 : HasWord s116 12 (p.payload) :=
        jump_keeps w112_12 (by decide) (by decide)
      have w116_11 : HasWord s116 11 (p.state + BitVec.ofNat 64 (heap.start+offset)) :=
        jump_keeps w112_11 (by decide) (by decide)
      exact ⟨s116,run116,step116.2,m116,w116_13,w116_16,w116_14,w116_15,w116_17,w116_5,w116_10,w116_12,w116_11⟩
    have trace := steps_append run56 (steps_append run60 (steps_append run64 (steps_append run68 (steps_append run88 (steps_append run92 (steps_append run96 (steps_append run100 (steps_append run104 (steps_append run108 (steps_append run112 (run116)))))))))))
    exact ⟨s116,trace,pc116,m116,w116_13,w116_11,w116_16,w116_14,w116_15,w116_17,w116_5,w116_10,w116_12⟩
  · simp only [rvTrace,takeWrites,if_neg no,List.append_nil]
    obtain ⟨s116,run116,pc116,m116,w116_13,w116_16,w116_14,w116_15,w116_17,w116_5,w116_10,w116_12,w116_11,w116_6⟩ :
        ∃ u, Steps l.actualEntry [⟨p.entry+116,4,none⟩] s112 u ∧
          At (a := a) l u 120 ∧ bytes a u = (relocate p ⟨headField k,8,next⟩).apply (m) ∧
          HasWord u 13 (p.state + BitVec.ofNat 64 (heap.start)) ∧
          HasWord u 16 (BitVec.ofNat 64 (want)) ∧
          HasWord u 14 (BitVec.ofNat 64 (k)) ∧
          HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
          HasWord u 17 (p.state+968) ∧
          HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
          HasWord u 10 (p.state) ∧
          HasWord u 12 (p.payload) ∧
          HasWord u 11 (p.state + BitVec.ofNat 64 (heap.start+offset)) ∧
          HasWord u 6 (BitVec.ofNat 64 (next)) := by
      have step116 := one_branch e (off := 116) (lhs := 6) (rhs := 5) (dest := 128) pc112 (by decide) (by decide) (by decide)
        (BitVec.ofNat 64 (next)) (BitVec.ofNat 64 (noBlock)) w112_6 w112_5 (12) .BEQ (by simp) rfl (branchTarget _ _ _ _ rfl) (by decide)
      dsimp only at step116
      have take116 : branchCond (BitVec.ofNat 64 (next)) (BitVec.ofNat 64 (noBlock)) .BEQ = false := by
        simp [branchCond,smallEq nextBound (show noBlock < 2^64 by decide),no]
      simp only [take116,Bool.false_eq_true,if_false,if_true] at step116
      let s116 := skipStep l.actualEntry 116 s112
      have run116 := step116.1
      have m116 := (bytes_mem_congr (a := a) (s := s116) (t := s112) rfl).trans m112
      have w116_13 : HasWord s116 13 (p.state + BitVec.ofNat 64 (heap.start)) :=
        skip_keeps w112_13 (by decide) (by decide)
      have w116_16 : HasWord s116 16 (BitVec.ofNat 64 (want)) :=
        skip_keeps w112_16 (by decide) (by decide)
      have w116_14 : HasWord s116 14 (BitVec.ofNat 64 (k)) :=
        skip_keeps w112_14 (by decide) (by decide)
      have w116_15 : HasWord s116 15 (BitVec.ofNat 64 (blockBytes k)) :=
        skip_keeps w112_15 (by decide) (by decide)
      have w116_17 : HasWord s116 17 (p.state+968) :=
        skip_keeps w112_17 (by decide) (by decide)
      have w116_5 : HasWord s116 5 (BitVec.ofNat 64 (noBlock)) :=
        skip_keeps w112_5 (by decide) (by decide)
      have w116_10 : HasWord s116 10 (p.state) :=
        skip_keeps w112_10 (by decide) (by decide)
      have w116_12 : HasWord s116 12 (p.payload) :=
        skip_keeps w112_12 (by decide) (by decide)
      have w116_11 : HasWord s116 11 (p.state + BitVec.ofNat 64 (heap.start+offset)) :=
        skip_keeps w112_11 (by decide) (by decide)
      have w116_6 : HasWord s116 6 (BitVec.ofNat 64 (next)) :=
        skip_keeps w112_6 (by decide) (by decide)
      exact ⟨s116,run116,step116.2,m116,w116_13,w116_16,w116_14,w116_15,w116_17,w116_5,w116_10,w116_12,w116_11,w116_6⟩

    obtain ⟨nextAligned,nextFits⟩ := offset_free_bounds heap (succ no)
    obtain ⟨s120,run120,pc120,m120,w120_13,w120_16,w120_14,w120_15,w120_17,w120_5,w120_10,w120_12,w120_11,w120_6⟩ :
        ∃ u, Steps l.actualEntry [⟨p.entry+120,4,none⟩] s116 u ∧
          At (a := a) l u 124 ∧ bytes a u = (relocate p ⟨headField k,8,next⟩).apply (m) ∧
          HasWord u 13 (p.state + BitVec.ofNat 64 (heap.start)) ∧
          HasWord u 16 (BitVec.ofNat 64 (want)) ∧
          HasWord u 14 (BitVec.ofNat 64 (k)) ∧
          HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
          HasWord u 17 (p.state+968) ∧
          HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
          HasWord u 10 (p.state) ∧
          HasWord u 12 (p.payload) ∧
          HasWord u 11 (p.state + BitVec.ofNat 64 (heap.start+offset)) ∧
          HasWord u 6 (p.state + BitVec.ofNat 64 (heap.start+next)) := by
      have step120 := one_add e (off := 120) (lhs := 13) (rhs := 6) (dst := 6) pc116 (by decide) (by decide) (by decide) (by decide)
        (p.state + BitVec.ofNat 64 (heap.start)) (BitVec.ofNat 64 (next)) w116_13 w116_6 rfl
      dsimp only at step120
      have value120 : (p.state + BitVec.ofNat 64 (heap.start)) + (BitVec.ofNat 64 (next)) = p.state + BitVec.ofNat 64 (heap.start+next) := by
        exact stateAdd _ _ _
      rw [value120] at step120
      let s120 := regStep l.actualEntry 120 s116 6 (p.state + BitVec.ofNat 64 (heap.start+next))
      have run120 := step120.1
      have m120 := (bytes_mem_congr (a := a) (s := s120) (t := s116) rfl).trans m116
      have w120_13 : HasWord s120 13 (p.state + BitVec.ofNat 64 (heap.start)) :=
        regStep_keeps w116_13 (by decide) (by decide) (by decide)
      have w120_16 : HasWord s120 16 (BitVec.ofNat 64 (want)) :=
        regStep_keeps w116_16 (by decide) (by decide) (by decide)
      have w120_14 : HasWord s120 14 (BitVec.ofNat 64 (k)) :=
        regStep_keeps w116_14 (by decide) (by decide) (by decide)
      have w120_15 : HasWord s120 15 (BitVec.ofNat 64 (blockBytes k)) :=
        regStep_keeps w116_15 (by decide) (by decide) (by decide)
      have w120_17 : HasWord s120 17 (p.state+968) :=
        regStep_keeps w116_17 (by decide) (by decide) (by decide)
      have w120_5 : HasWord s120 5 (BitVec.ofNat 64 (noBlock)) :=
        regStep_keeps w116_5 (by decide) (by decide) (by decide)
      have w120_10 : HasWord s120 10 (p.state) :=
        regStep_keeps w116_10 (by decide) (by decide) (by decide)
      have w120_12 : HasWord s120 12 (p.payload) :=
        regStep_keeps w116_12 (by decide) (by decide) (by decide)
      have w120_11 : HasWord s120 11 (p.state + BitVec.ofNat 64 (heap.start+offset)) :=
        regStep_keeps w116_11 (by decide) (by decide) (by decide)
      have w120_6 : HasWord s120 6 (p.state + BitVec.ofNat 64 (heap.start+next)) :=
        word_set (by decide) _
      exact ⟨s120,run120,step120.2,m120,w120_13,w120_16,w120_14,w120_15,w120_17,w120_5,w120_10,w120_12,w120_11,w120_6⟩
    obtain ⟨s124,run124,pc124,m124,w124_13,w124_16,w124_14,w124_15,w124_17,w124_5,w124_10,w124_12,w124_11⟩ :
        ∃ u, Steps l.actualEntry [⟨p.entry+124,4,some (.write,p.state + BitVec.ofNat 64 (heap.start+next+16),8)⟩] s120 u ∧
          At (a := a) l u 128 ∧ bytes a u = (relocate p ⟨heap.start+next+16,8,noBlock⟩).apply ((relocate p ⟨headField k,8,next⟩).apply (m)) ∧
          HasWord u 13 (p.state + BitVec.ofNat 64 (heap.start)) ∧
          HasWord u 16 (BitVec.ofNat 64 (want)) ∧
          HasWord u 14 (BitVec.ofNat 64 (k)) ∧
          HasWord u 15 (BitVec.ofNat 64 (blockBytes k)) ∧
          HasWord u 17 (p.state+968) ∧
          HasWord u 5 (BitVec.ofNat 64 (noBlock)) ∧
          HasWord u 10 (p.state) ∧
          HasWord u 12 (p.payload) ∧
          HasWord u 11 (p.state + BitVec.ofNat 64 (heap.start+offset)) := by
      have scope124 := grantStore e (d := heap.start+next+16) (w := 8) (by decide) (by omega) (by omega)
      have step124 := one_store8 e (off := 124) (base := 6) (src := 5) pc120 (by decide) (by decide) (by decide)
        (p.state + BitVec.ofNat 64 (heap.start+next)) (BitVec.ofNat 64 (noBlock)) (p.state + BitVec.ofNat 64 (heap.start+next+16)) w120_6 w120_5 (16) rfl
        (by exact stateAdd _ _ _) scope124.1 scope124.2
      dsimp only at step124
      let s124 := storeStep l.actualEntry 124 s120 (a.physical (p.state + BitVec.ofNat 64 (heap.start+next+16))) 8 ((BitVec.ofNat 64 (noBlock)).setWidth (8*8))
      have run124 := step124.1
      have obs124 : observe (address l.actualEntry 124) 124 s120 =
          ⟨p.entry+124,4,some (.write,p.state + BitVec.ofNat 64 (heap.start+next+16),8)⟩ := by
        have word : s120.regs.get? .x6 = some (p.state + BitVec.ofNat 64 (heap.start+next)) := w120_6
        simp only [observe,reg,word,Option.getD_some]
        rw [← stateAdd p _ 16]; rfl
      rw [obs124] at run124
      have m124 := writeMemory e (s := s120) (off := 124) (d := heap.start+next+16) (w := 8) (noBlock) (by decide)
        (by omega) scope124.1 m120
      have w124_13 : HasWord s124 13 (p.state + BitVec.ofNat 64 (heap.start)) :=
        store_keeps w120_13 (by decide) (by decide)
      have w124_16 : HasWord s124 16 (BitVec.ofNat 64 (want)) :=
        store_keeps w120_16 (by decide) (by decide)
      have w124_14 : HasWord s124 14 (BitVec.ofNat 64 (k)) :=
        store_keeps w120_14 (by decide) (by decide)
      have w124_15 : HasWord s124 15 (BitVec.ofNat 64 (blockBytes k)) :=
        store_keeps w120_15 (by decide) (by decide)
      have w124_17 : HasWord s124 17 (p.state+968) :=
        store_keeps w120_17 (by decide) (by decide)
      have w124_5 : HasWord s124 5 (BitVec.ofNat 64 (noBlock)) :=
        store_keeps w120_5 (by decide) (by decide)
      have w124_10 : HasWord s124 10 (p.state) :=
        store_keeps w120_10 (by decide) (by decide)
      have w124_12 : HasWord s124 12 (p.payload) :=
        store_keeps w120_12 (by decide) (by decide)
      have w124_11 : HasWord s124 11 (p.state + BitVec.ofNat 64 (heap.start+offset)) :=
        store_keeps w120_11 (by decide) (by decide)
      exact ⟨s124,run124,step124.2,m124,w124_13,w124_16,w124_14,w124_15,w124_17,w124_5,w124_10,w124_12,w124_11⟩
    have trace := steps_append run56 (steps_append run60 (steps_append run64 (steps_append run68 (steps_append run88 (steps_append run92 (steps_append run96 (steps_append run100 (steps_append run104 (steps_append run108 (steps_append run112 (steps_append run116 (steps_append run120 (run124)))))))))))))
    exact ⟨s124,trace,pc124,m124,w124_13,w124_11,w124_16,w124_14,w124_15,w124_17,w124_5,w124_10,w124_12⟩

end Quic.HeapAlloc.RISCV64
