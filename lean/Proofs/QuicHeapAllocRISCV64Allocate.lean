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

theorem allocate (e : LoadedEntry l a) {start offset want used : Nat}
    (bound : want < 64) (header : fixedBytes ≤ start)
    (aligned : (start+offset)%8 = 0) (fits : start+offset+24 ≤ a.extent)
    (value : packed (buffers l.actualEntry a) m heapUsedField = used)
    (h : Hold l a (.splitting start offset want want) m s) :
    Goes l a s (.allocate (start+offset)) (.publish (start+offset+16))
      (commit (buffers l.actualEntry a) m (allocationWrites (start+offset) want used)) := by
  let p := buffers l.actualEntry a
  obtain ⟨pc,mem,r13,r11,r16,r14,r15,r17,r5,r10,r12⟩ := h
  obtain ⟨s128,run128,pc128,m128,w128_11,w128_16,w128_15,w128_10,w128_12⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+128,4,none⟩] s u ∧
        At (a := a) l u 184 ∧ bytes a u = m ∧
        HasWord u 11 (p.state + BitVec.ofNat 64 (start+offset)) ∧
        HasWord u 16 (BitVec.ofNat 64 (want)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes want)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) := by
    have step128 := one_branch e (off := 128) (lhs := 14) (rhs := 16) (dest := 184) pc (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 (want)) (BitVec.ofNat 64 (want)) r14 r16 (56) .BEQ (by simp) rfl (branchTarget _ _ _ _ rfl) (by decide)
    dsimp only at step128
    have take128 : branchCond (BitVec.ofNat 64 (want)) (BitVec.ofNat 64 (want)) .BEQ = true := by
      simp [branchCond]
    simp only [take128,Bool.false_eq_true,if_false,if_true] at step128
    let s128 := jumpStep l.actualEntry 128 s (address l.actualEntry 184)
    have run128 := step128.1
    have m128 := (bytes_mem_congr (a := a) (s := s128) (t := s) rfl).trans mem
    have w128_11 : HasWord s128 11 (p.state + BitVec.ofNat 64 (start+offset)) :=
      jump_keeps r11 (by decide) (by decide)
    have w128_16 : HasWord s128 16 (BitVec.ofNat 64 (want)) :=
      jump_keeps r16 (by decide) (by decide)
    have w128_15 : HasWord s128 15 (BitVec.ofNat 64 (blockBytes want)) :=
      jump_keeps r15 (by decide) (by decide)
    have w128_10 : HasWord s128 10 (p.state) :=
      jump_keeps r10 (by decide) (by decide)
    have w128_12 : HasWord s128 12 (p.payload) :=
      jump_keeps r12 (by decide) (by decide)
    exact ⟨s128,run128,step128.2,m128,w128_11,w128_16,w128_15,w128_10,w128_12⟩
  obtain ⟨s184,run184,pc184,m184,w184_11,w184_15,w184_10,w184_12⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+184,4,some (.write,p.state + BitVec.ofNat 64 (start+offset),4)⟩] s128 u ∧
        At (a := a) l u 188 ∧ bytes a u = (relocate p ⟨start+offset,4,want⟩).apply (m) ∧
        HasWord u 11 (p.state + BitVec.ofNat 64 (start+offset)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes want)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) := by
    have scope184 := grantStore e (d := start+offset) (w := 4) (by decide) (by omega) (by omega)
    have step184 := one_store4 e (off := 184) (base := 11) (src := 16) pc128 (by decide) (by decide) (by decide)
      (p.state + BitVec.ofNat 64 (start+offset)) (BitVec.ofNat 64 (want)) (p.state + BitVec.ofNat 64 (start+offset)) w128_11 w128_16 (0) rfl
      (by exact BitVec.add_zero _) scope184.1 scope184.2
    dsimp only at step184
    let s184 := storeStep l.actualEntry 184 s128 (a.physical (p.state + BitVec.ofNat 64 (start+offset))) 4 ((BitVec.ofNat 64 (want)).setWidth (8*4))
    have run184 := step184.1
    have obs184 : observe (address l.actualEntry 184) 184 s128 =
        ⟨p.entry+184,4,some (.write,p.state + BitVec.ofNat 64 (start+offset),4)⟩ := by
      have word : s128.regs.get? .x11 = some (p.state + BitVec.ofNat 64 (start+offset)) := w128_11
      simp only [observe,reg,word,Option.getD_some]
      rfl
    rw [obs184] at run184
    have m184 := writeMemory e (s := s128) (off := 184) (d := start+offset) (w := 4) (want) (by decide)
      (by omega) scope184.1 m128
    have w184_11 : HasWord s184 11 (p.state + BitVec.ofNat 64 (start+offset)) :=
      store_keeps w128_11 (by decide) (by decide)
    have w184_15 : HasWord s184 15 (BitVec.ofNat 64 (blockBytes want)) :=
      store_keeps w128_15 (by decide) (by decide)
    have w184_10 : HasWord s184 10 (p.state) :=
      store_keeps w128_10 (by decide) (by decide)
    have w184_12 : HasWord s184 12 (p.payload) :=
      store_keeps w128_12 (by decide) (by decide)
    exact ⟨s184,run184,step184.2,m184,w184_11,w184_15,w184_10,w184_12⟩
  obtain ⟨s188,run188,pc188,m188,w188_11,w188_15,w188_10,w188_12⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+188,4,some (.write,p.state + BitVec.ofNat 64 (start+offset+4),4)⟩] s184 u ∧
        At (a := a) l u 192 ∧ bytes a u = (relocate p ⟨start+offset+4,4,0⟩).apply ((relocate p ⟨start+offset,4,want⟩).apply (m)) ∧
        HasWord u 11 (p.state + BitVec.ofNat 64 (start+offset)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes want)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) := by
    have scope188 := grantStore e (d := start+offset+4) (w := 4) (by decide) (by omega) (by omega)
    have step188 := one_store4 e (off := 188) (base := 11) (src := 0) pc184 (by decide) (by decide) (by decide)
      (p.state + BitVec.ofNat 64 (start+offset)) (BitVec.ofNat 64 (0)) (p.state + BitVec.ofNat 64 (start+offset+4)) w184_11 (by rfl) (4) rfl
      (by exact stateAdd _ _ _) scope188.1 scope188.2
    dsimp only at step188
    let s188 := storeStep l.actualEntry 188 s184 (a.physical (p.state + BitVec.ofNat 64 (start+offset+4))) 4 ((BitVec.ofNat 64 (0)).setWidth (8*4))
    have run188 := step188.1
    have obs188 : observe (address l.actualEntry 188) 188 s184 =
        ⟨p.entry+188,4,some (.write,p.state + BitVec.ofNat 64 (start+offset+4),4)⟩ := by
      have word : s184.regs.get? .x11 = some (p.state + BitVec.ofNat 64 (start+offset)) := w184_11
      simp only [observe,reg,word,Option.getD_some]
      rw [← stateAdd p _ 4]; rfl
    rw [obs188] at run188
    have m188 := writeMemory e (s := s184) (off := 188) (d := start+offset+4) (w := 4) (0) (by decide)
      (by omega) scope188.1 m184
    have w188_11 : HasWord s188 11 (p.state + BitVec.ofNat 64 (start+offset)) :=
      store_keeps w184_11 (by decide) (by decide)
    have w188_15 : HasWord s188 15 (BitVec.ofNat 64 (blockBytes want)) :=
      store_keeps w184_15 (by decide) (by decide)
    have w188_10 : HasWord s188 10 (p.state) :=
      store_keeps w184_10 (by decide) (by decide)
    have w188_12 : HasWord s188 12 (p.payload) :=
      store_keeps w184_12 (by decide) (by decide)
    exact ⟨s188,run188,step188.2,m188,w188_11,w188_15,w188_10,w188_12⟩

  have room : 960+8 ≤ a.extent := by unfold fixedBytes at header; omega
  have stable : packed p (commit p m [⟨start+offset,4,want⟩,⟨start+offset+4,4,0⟩]) 960 = used :=
    (usedStable p m _ want (by omega)).trans value
  obtain ⟨s192,run192,pc192,m192,w192_11,w192_15,w192_10,w192_12,w192_14⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+192,4,some (.read,p.state + BitVec.ofNat 64 (960),8)⟩] s188 u ∧
        At (a := a) l u 196 ∧ bytes a u = (relocate p ⟨start+offset+4,4,0⟩).apply ((relocate p ⟨start+offset,4,want⟩).apply (m)) ∧
        HasWord u 11 (p.state + BitVec.ofNat 64 (start+offset)) ∧
        HasWord u 15 (BitVec.ofNat 64 (blockBytes want)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 14 (BitVec.ofNat 64 (used)) := by
    have step192 := one_load8 e (off := 192) (src := 10) (dst := 14) pc188 (by decide) (by decide) (by decide)
      (p.state) w188_10 (960) (p.state + BitVec.ofNat 64 (960)) rfl (by rfl)
      (state_read e (off := 960) (room) (by decide))
    dsimp only at step192
    have value192 : mappedBytes (mapping a s188) (p.state + BitVec.ofNat 64 (960)) 8 = BitVec.ofNat 64 (used) := by
      exact (mappedWord e room m188).trans (congrArg (BitVec.ofNat 64) stable)
    rw [value192] at step192
    let s192 := regStep l.actualEntry 192 s188 14 (BitVec.ofNat 64 (used))
    have run192 := step192.1
    have obs192 : observe (address l.actualEntry 192) 192 s188 =
        ⟨p.entry+192,4,some (.read,p.state + BitVec.ofNat 64 (960),8)⟩ := by
      have word : s188.regs.get? .x10 = some (p.state) := w188_10
      simp only [observe,reg,word,Option.getD_some]
      rfl
    rw [obs192] at run192
    have m192 := (bytes_mem_congr (a := a) (s := s192) (t := s188) rfl).trans m188
    have w192_11 : HasWord s192 11 (p.state + BitVec.ofNat 64 (start+offset)) :=
      regStep_keeps w188_11 (by decide) (by decide) (by decide)
    have w192_15 : HasWord s192 15 (BitVec.ofNat 64 (blockBytes want)) :=
      regStep_keeps w188_15 (by decide) (by decide) (by decide)
    have w192_10 : HasWord s192 10 (p.state) :=
      regStep_keeps w188_10 (by decide) (by decide) (by decide)
    have w192_12 : HasWord s192 12 (p.payload) :=
      regStep_keeps w188_12 (by decide) (by decide) (by decide)
    have w192_14 : HasWord s192 14 (BitVec.ofNat 64 (used)) :=
      word_set (by decide) _
    exact ⟨s192,run192,step192.2,m192,w192_11,w192_15,w192_10,w192_12,w192_14⟩
  obtain ⟨s196,run196,pc196,m196,w196_11,w196_10,w196_12,w196_14⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+196,4,none⟩] s192 u ∧
        At (a := a) l u 200 ∧ bytes a u = (relocate p ⟨start+offset+4,4,0⟩).apply ((relocate p ⟨start+offset,4,want⟩).apply (m)) ∧
        HasWord u 11 (p.state + BitVec.ofNat 64 (start+offset)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 14 (BitVec.ofNat 64 (used+blockBytes want)) := by
    have step196 := one_add e (off := 196) (lhs := 14) (rhs := 15) (dst := 14) pc192 (by decide) (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 (used)) (BitVec.ofNat 64 (blockBytes want)) w192_14 w192_15 rfl
    dsimp only at step196
    have value196 : (BitVec.ofNat 64 (used)) + (BitVec.ofNat 64 (blockBytes want)) = BitVec.ofNat 64 (used+blockBytes want) := by
      rw [BitVec.ofNat_add]
    rw [value196] at step196
    let s196 := regStep l.actualEntry 196 s192 14 (BitVec.ofNat 64 (used+blockBytes want))
    have run196 := step196.1
    have m196 := (bytes_mem_congr (a := a) (s := s196) (t := s192) rfl).trans m192
    have w196_11 : HasWord s196 11 (p.state + BitVec.ofNat 64 (start+offset)) :=
      regStep_keeps w192_11 (by decide) (by decide) (by decide)
    have w196_10 : HasWord s196 10 (p.state) :=
      regStep_keeps w192_10 (by decide) (by decide) (by decide)
    have w196_12 : HasWord s196 12 (p.payload) :=
      regStep_keeps w192_12 (by decide) (by decide) (by decide)
    have w196_14 : HasWord s196 14 (BitVec.ofNat 64 (used+blockBytes want)) :=
      word_set (by decide) _
    exact ⟨s196,run196,step196.2,m196,w196_11,w196_10,w196_12,w196_14⟩
  obtain ⟨s200,run200,pc200,m200,w200_11,w200_10,w200_12⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+200,4,some (.write,p.state + BitVec.ofNat 64 (960),8)⟩] s196 u ∧
        At (a := a) l u 204 ∧ bytes a u = (relocate p ⟨960,8,used+blockBytes want⟩).apply ((relocate p ⟨start+offset+4,4,0⟩).apply ((relocate p ⟨start+offset,4,want⟩).apply (m))) ∧
        HasWord u 11 (p.state + BitVec.ofNat 64 (start+offset)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) := by
    have scope200 := grantStore e (d := 960) (w := 8) (by decide) (by decide) (room)
    have step200 := one_store8 e (off := 200) (base := 10) (src := 14) pc196 (by decide) (by decide) (by decide)
      (p.state) (BitVec.ofNat 64 (used+blockBytes want)) (p.state + BitVec.ofNat 64 (960)) w196_10 w196_14 (960) rfl
      (by rfl) scope200.1 scope200.2
    dsimp only at step200
    let s200 := storeStep l.actualEntry 200 s196 (a.physical (p.state + BitVec.ofNat 64 (960))) 8 ((BitVec.ofNat 64 (used+blockBytes want)).setWidth (8*8))
    have run200 := step200.1
    have obs200 : observe (address l.actualEntry 200) 200 s196 =
        ⟨p.entry+200,4,some (.write,p.state + BitVec.ofNat 64 (960),8)⟩ := by
      have word : s196.regs.get? .x10 = some (p.state) := w196_10
      simp only [observe,reg,word,Option.getD_some]
      rfl
    rw [obs200] at run200
    have m200 := writeMemory e (s := s196) (off := 200) (d := 960) (w := 8) (used+blockBytes want) (by decide)
      (room) scope200.1 m196
    have w200_11 : HasWord s200 11 (p.state + BitVec.ofNat 64 (start+offset)) :=
      store_keeps w196_11 (by decide) (by decide)
    have w200_10 : HasWord s200 10 (p.state) :=
      store_keeps w196_10 (by decide) (by decide)
    have w200_12 : HasWord s200 12 (p.payload) :=
      store_keeps w196_12 (by decide) (by decide)
    exact ⟨s200,run200,step200.2,m200,w200_11,w200_10,w200_12⟩
  obtain ⟨s204,run204,pc204,m204,w204_11,w204_10,w204_12⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+204,4,none⟩] s200 u ∧
        At (a := a) l u 208 ∧ bytes a u = (relocate p ⟨960,8,used+blockBytes want⟩).apply ((relocate p ⟨start+offset+4,4,0⟩).apply ((relocate p ⟨start+offset,4,want⟩).apply (m))) ∧
        HasWord u 11 (BitVec.ofNat 64 (start+offset)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) := by
    have step204 := one_sub e (off := 204) (lhs := 11) (rhs := 10) (dst := 11) pc200 (by decide) (by decide) (by decide) (by decide)
      (p.state + BitVec.ofNat 64 (start+offset)) (p.state) w200_11 w200_10 rfl
    dsimp only at step204
    have value204 : (p.state + BitVec.ofNat 64 (start+offset)) - (p.state) = BitVec.ofNat 64 (start+offset) := by
      rw [BitVec.add_comm p.state,BitVec.add_sub_cancel]
    rw [value204] at step204
    let s204 := regStep l.actualEntry 204 s200 11 (BitVec.ofNat 64 (start+offset))
    have run204 := step204.1
    have m204 := (bytes_mem_congr (a := a) (s := s204) (t := s200) rfl).trans m200
    have w204_11 : HasWord s204 11 (BitVec.ofNat 64 (start+offset)) :=
      word_set (by decide) _
    have w204_10 : HasWord s204 10 (p.state) :=
      regStep_keeps w200_10 (by decide) (by decide) (by decide)
    have w204_12 : HasWord s204 12 (p.payload) :=
      regStep_keeps w200_12 (by decide) (by decide) (by decide)
    exact ⟨s204,run204,step204.2,m204,w204_11,w204_10,w204_12⟩
  obtain ⟨s208,run208,pc208,m208,w208_11,w208_10,w208_12⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+208,4,none⟩] s204 u ∧
        At (a := a) l u 212 ∧ bytes a u = (relocate p ⟨960,8,used+blockBytes want⟩).apply ((relocate p ⟨start+offset+4,4,0⟩).apply ((relocate p ⟨start+offset,4,want⟩).apply (m))) ∧
        HasWord u 11 (BitVec.ofNat 64 (start+offset+16)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) := by
    have step208 := one_addi e (off := 208) (src := 11) (dst := 11) pc204 (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 (start+offset)) w204_11 (16) rfl
    have value208 : (BitVec.ofNat 64 (start+offset)) + sign_extend (m := 64) (16 : BitVec 12) = BitVec.ofNat 64 (start+offset+16) := by
      rw [BitVec.ofNat_add (n := 64) (start+offset) 16]; rfl
    rw [value208] at step208
    let s208 := regStep l.actualEntry 208 s204 11 (BitVec.ofNat 64 (start+offset+16))
    have run208 := step208.1
    have m208 := (bytes_mem_congr (a := a) (s := s208) (t := s204) rfl).trans m204
    have w208_11 : HasWord s208 11 (BitVec.ofNat 64 (start+offset+16)) :=
      word_set (by decide) _
    have w208_10 : HasWord s208 10 (p.state) :=
      regStep_keeps w204_10 (by decide) (by decide) (by decide)
    have w208_12 : HasWord s208 12 (p.payload) :=
      regStep_keeps w204_12 (by decide) (by decide) (by decide)
    exact ⟨s208,run208,step208.2,m208,w208_11,w208_10,w208_12⟩
  obtain ⟨s212,run212,pc212,m212,w212_11,w212_10,w212_12⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+212,4,none⟩] s208 u ∧
        At (a := a) l u 220 ∧ bytes a u = (relocate p ⟨960,8,used+blockBytes want⟩).apply ((relocate p ⟨start+offset+4,4,0⟩).apply ((relocate p ⟨start+offset,4,want⟩).apply (m))) ∧
        HasWord u 11 (BitVec.ofNat 64 (start+offset+16)) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) := by
    have step212 := one_jal e (off := 212) (dest := 220) pc208 (by decide) (8) rfl (branchTarget _ _ _ _ rfl) (by decide)
    let s212 := jumpStep l.actualEntry 212 s208 (address l.actualEntry 220)
    have run212 := step212.1
    have m212 := (bytes_mem_congr (a := a) (s := s212) (t := s208) rfl).trans m208
    have w212_11 : HasWord s212 11 (BitVec.ofNat 64 (start+offset+16)) :=
      jump_keeps w208_11 (by decide) (by decide)
    have w212_10 : HasWord s212 10 (p.state) :=
      jump_keeps w208_10 (by decide) (by decide)
    have w212_12 : HasWord s212 12 (p.payload) :=
      jump_keeps w208_12 (by decide) (by decide)
    exact ⟨s212,run212,step212.2,m212,w212_11,w212_10,w212_12⟩
  exact ⟨s212,steps_append run128 (steps_append run184 (steps_append run188 (steps_append run192 (steps_append run196 (steps_append run200 (steps_append run204 (steps_append run208 (run212)))))))),pc212,m212,w212_11,w212_10,w212_12⟩

end Quic.HeapAlloc.RISCV64
