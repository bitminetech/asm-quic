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

theorem prefixRun (e : LoadedEntry l a) (heap : Heap
    (stateBytes (bytes a a.initial) (buffers l.actualEntry a)) a.extent) :
    let p := buffers l.actualEntry a
    let n := requestWord (bytes a a.initial) p
    ∃ t, Steps p.entry [⟨p.entry+0,4,some (.read,p.state + 952,8)⟩,
                        ⟨p.entry+4,4,some (.read,p.requested,8)⟩] a.initial t ∧
      At (a := a) l t 8 ∧ bytes a t = bytes a a.initial ∧
      HasWord t 13 (BitVec.ofNat 64 (blockBytes heap.top)) ∧ HasWord t 11 (BitVec.ofNat 64 n) ∧
      HasWord t 10 p.state ∧ HasWord t 12 p.payload ∧ n < 2^64 := by
  let p := buffers l.actualEntry a
  let n := requestWord (bytes a a.initial) p
  let sz := mappedBytes (mapping a a.initial) (p.state + 952) 8
  let s := regStep p.entry 0 a.initial 13 sz
  let req := mappedBytes (mapping a s) p.requested 8
  let t := regStep p.entry 4 s 11 req
  have r := entry_loads e
  dsimp only at r
  have valid : p.requested.toNat + 8 ≤ 2^64 := e.leases.valid p.requestRegion (by simp [p])
  have reqN : n = req.toNat := by
    have eq := readLE_mapped a a.initial p.requested 8 valid
    rw [mapping_eq a (s := a.initial) (t := s) rfl] at eq
    exact eq
  have size : sz = BitVec.ofNat 64 (blockBytes heap.top) := by
    have room : 952+8 ≤ a.extent := by
      have fixed := heap.containsHeap
      unfold fixedBytes at fixed
      omega
    exact (mappedWord e room (s := a.initial) rfl).trans (congrArg (BitVec.ofNat 64) heap.size)
  have state : HasWord a.initial 10 p.state := e.stateReg
  have payload : HasWord a.initial 12 p.payload := e.outputReg
  have x : HasWord s 10 p.state := regStep_keeps state (by decide) (by decide) (by decide)
  have y : HasWord s 12 p.payload := regStep_keeps payload (by decide) (by decide) (by decide)
  refine ⟨t,r.1,r.2.1,bytes_mem_congr rfl,?_,?_,regStep_keeps x (by decide) (by decide) (by decide),
    regStep_keeps y (by decide) (by decide) (by decide),?_⟩
  · rw [← size]; exact r.2.2.1
  · change HasWord t 11 (BitVec.ofNat 64 n)
    rw [reqN,BitVec.ofNat_toNat]; exact r.2.2.2
  · change n < 2^64
    rw [reqN]; exact req.isLt

theorem start (e : LoadedEntry l a) (heap : Heap
    (stateBytes (bytes a a.initial) (buffers l.actualEntry a)) a.extent) :
    let p := buffers l.actualEntry a
    let n := requestWord (bytes a a.initial) p
    if blockBytes heap.top < n + 16 then Goes l a a.initial .guard .empty (bytes a a.initial)
    else Goes l a a.initial .initialize (.sizing n heap.top 6) (bytes a a.initial) := by
  let p := buffers l.actualEntry a
  let n := requestWord (bytes a a.initial) p
  have min := block_min heap.minimum
  have max := block_max heap.maximum
  obtain ⟨s,run4,pc,mem,r13,r11,r10,r12,bound⟩ := prefixRun e heap
  change n < 2^64 at bound
  dsimp only
  by_cases large : blockBytes heap.top < n + 16
  · rw [if_pos large]
    obtain ⟨s8,run8,pc8,m8,w8_13,w8_11,w8_10,w8_12,w8_14⟩ :
        ∃ u, Steps l.actualEntry [⟨p.entry+8,4,none⟩] s u ∧
          At (a := a) l u 12 ∧ bytes a u = bytes a a.initial ∧
          HasWord u 13 (BitVec.ofNat 64 (blockBytes heap.top)) ∧
          HasWord u 11 (BitVec.ofNat 64 (n)) ∧
          HasWord u 10 (p.state) ∧
          HasWord u 12 (p.payload) ∧
          HasWord u 14 (BitVec.ofNat 64 (blockBytes heap.top - 16)) := by
      have step8 := one_addi e (off := 8) (src := 13) (dst := 14) pc (by decide) (by decide) (by decide)
        (BitVec.ofNat 64 (blockBytes heap.top)) r13 (-16) rfl
      have value8 : (BitVec.ofNat 64 (blockBytes heap.top)) + sign_extend (m := 64) (-16 : BitVec 12) = BitVec.ofNat 64 (blockBytes heap.top - 16) := by
        rw [show sign_extend (m := 64) (-16 : BitVec 12) = (-16 : Address) by decide +kernel,← BitVec.sub_eq_add_neg]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,BitVec.toNat_ofNat]; change 16 ≤ _; omega),
            BitVec.toNat_ofNat,BitVec.toNat_ofNat]
        change _ - 16 = _
        omega
      rw [value8] at step8
      let s8 := regStep l.actualEntry 8 s 14 (BitVec.ofNat 64 (blockBytes heap.top - 16))
      have run8 := step8.1
      have m8 := (bytes_mem_congr (a := a) (s := s8) (t := s) rfl).trans mem
      have w8_13 : HasWord s8 13 (BitVec.ofNat 64 (blockBytes heap.top)) :=
        regStep_keeps r13 (by decide) (by decide) (by decide)
      have w8_11 : HasWord s8 11 (BitVec.ofNat 64 (n)) :=
        regStep_keeps r11 (by decide) (by decide) (by decide)
      have w8_10 : HasWord s8 10 (p.state) :=
        regStep_keeps r10 (by decide) (by decide) (by decide)
      have w8_12 : HasWord s8 12 (p.payload) :=
        regStep_keeps r12 (by decide) (by decide) (by decide)
      have w8_14 : HasWord s8 14 (BitVec.ofNat 64 (blockBytes heap.top - 16)) :=
        word_set (by decide) _
      exact ⟨s8,run8,step8.2,m8,w8_13,w8_11,w8_10,w8_12,w8_14⟩
    obtain ⟨s12,run12,pc12,m12,w12_10,w12_12⟩ :
        ∃ u, Steps l.actualEntry [⟨p.entry+12,4,none⟩] s8 u ∧
          At (a := a) l u 216 ∧ bytes a u = bytes a a.initial ∧
          HasWord u 10 (p.state) ∧
          HasWord u 12 (p.payload) := by
      have step12 := one_branch e (off := 12) (lhs := 14) (rhs := 11) (dest := 216) pc8 (by decide) (by decide) (by decide)
        (BitVec.ofNat 64 (blockBytes heap.top - 16)) (BitVec.ofNat 64 (n)) w8_14 w8_11 (204) .BLTU (by simp) rfl (branchTarget _ _ _ _ rfl) (by decide)
      dsimp only at step12
      have take12 : branchCond (BitVec.ofNat 64 (blockBytes heap.top - 16)) (BitVec.ofNat 64 (n)) .BLTU = true := by
        simp only [branchCond,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,
          Nat.mod_eq_of_lt (by omega : blockBytes heap.top - 16 < 2^64),decide_eq_true_eq,decide_eq_false_iff_not]; omega
      simp only [take12,Bool.false_eq_true,if_false,if_true] at step12
      let s12 := jumpStep l.actualEntry 12 s8 (address l.actualEntry 216)
      have run12 := step12.1
      have m12 := (bytes_mem_congr (a := a) (s := s12) (t := s8) rfl).trans m8
      have w12_10 : HasWord s12 10 (p.state) :=
        jump_keeps w8_10 (by decide) (by decide)
      have w12_12 : HasWord s12 12 (p.payload) :=
        jump_keeps w8_12 (by decide) (by decide)
      exact ⟨s12,run12,step12.2,m12,w12_10,w12_12⟩
    exact ⟨s12,steps_append run4 (steps_append run8 (run12)),pc12,m12,w12_10,w12_12⟩
  · rw [if_neg large]
    obtain ⟨s8,run8,pc8,m8,w8_13,w8_11,w8_10,w8_12,w8_14⟩ :
        ∃ u, Steps l.actualEntry [⟨p.entry+8,4,none⟩] s u ∧
          At (a := a) l u 12 ∧ bytes a u = bytes a a.initial ∧
          HasWord u 13 (BitVec.ofNat 64 (blockBytes heap.top)) ∧
          HasWord u 11 (BitVec.ofNat 64 (n)) ∧
          HasWord u 10 (p.state) ∧
          HasWord u 12 (p.payload) ∧
          HasWord u 14 (BitVec.ofNat 64 (blockBytes heap.top - 16)) := by
      have step8 := one_addi e (off := 8) (src := 13) (dst := 14) pc (by decide) (by decide) (by decide)
        (BitVec.ofNat 64 (blockBytes heap.top)) r13 (-16) rfl
      have value8 : (BitVec.ofNat 64 (blockBytes heap.top)) + sign_extend (m := 64) (-16 : BitVec 12) = BitVec.ofNat 64 (blockBytes heap.top - 16) := by
        rw [show sign_extend (m := 64) (-16 : BitVec 12) = (-16 : Address) by decide +kernel,← BitVec.sub_eq_add_neg]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,BitVec.toNat_ofNat]; change 16 ≤ _; omega),
            BitVec.toNat_ofNat,BitVec.toNat_ofNat]
        change _ - 16 = _
        omega
      rw [value8] at step8
      let s8 := regStep l.actualEntry 8 s 14 (BitVec.ofNat 64 (blockBytes heap.top - 16))
      have run8 := step8.1
      have m8 := (bytes_mem_congr (a := a) (s := s8) (t := s) rfl).trans mem
      have w8_13 : HasWord s8 13 (BitVec.ofNat 64 (blockBytes heap.top)) :=
        regStep_keeps r13 (by decide) (by decide) (by decide)
      have w8_11 : HasWord s8 11 (BitVec.ofNat 64 (n)) :=
        regStep_keeps r11 (by decide) (by decide) (by decide)
      have w8_10 : HasWord s8 10 (p.state) :=
        regStep_keeps r10 (by decide) (by decide) (by decide)
      have w8_12 : HasWord s8 12 (p.payload) :=
        regStep_keeps r12 (by decide) (by decide) (by decide)
      have w8_14 : HasWord s8 14 (BitVec.ofNat 64 (blockBytes heap.top - 16)) :=
        word_set (by decide) _
      exact ⟨s8,run8,step8.2,m8,w8_13,w8_11,w8_10,w8_12,w8_14⟩
    obtain ⟨s12,run12,pc12,m12,w12_13,w12_11,w12_10,w12_12⟩ :
        ∃ u, Steps l.actualEntry [⟨p.entry+12,4,none⟩] s8 u ∧
          At (a := a) l u 16 ∧ bytes a u = bytes a a.initial ∧
          HasWord u 13 (BitVec.ofNat 64 (blockBytes heap.top)) ∧
          HasWord u 11 (BitVec.ofNat 64 (n)) ∧
          HasWord u 10 (p.state) ∧
          HasWord u 12 (p.payload) := by
      have step12 := one_branch e (off := 12) (lhs := 14) (rhs := 11) (dest := 216) pc8 (by decide) (by decide) (by decide)
        (BitVec.ofNat 64 (blockBytes heap.top - 16)) (BitVec.ofNat 64 (n)) w8_14 w8_11 (204) .BLTU (by simp) rfl (branchTarget _ _ _ _ rfl) (by decide)
      dsimp only at step12
      have take12 : branchCond (BitVec.ofNat 64 (blockBytes heap.top - 16)) (BitVec.ofNat 64 (n)) .BLTU = false := by
        simp only [branchCond,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,
          Nat.mod_eq_of_lt (by omega : blockBytes heap.top - 16 < 2^64),decide_eq_true_eq,decide_eq_false_iff_not]; omega
      simp only [take12,Bool.false_eq_true,if_false,if_true] at step12
      let s12 := skipStep l.actualEntry 12 s8
      have run12 := step12.1
      have m12 := (bytes_mem_congr (a := a) (s := s12) (t := s8) rfl).trans m8
      have w12_13 : HasWord s12 13 (BitVec.ofNat 64 (blockBytes heap.top)) :=
        skip_keeps w8_13 (by decide) (by decide)
      have w12_11 : HasWord s12 11 (BitVec.ofNat 64 (n)) :=
        skip_keeps w8_11 (by decide) (by decide)
      have w12_10 : HasWord s12 10 (p.state) :=
        skip_keeps w8_10 (by decide) (by decide)
      have w12_12 : HasWord s12 12 (p.payload) :=
        skip_keeps w8_12 (by decide) (by decide)
      exact ⟨s12,run12,step12.2,m12,w12_13,w12_11,w12_10,w12_12⟩
    obtain ⟨s16,run16,pc16,m16,w16_13,w16_11,w16_10,w16_12⟩ :
        ∃ u, Steps l.actualEntry [⟨p.entry+16,4,none⟩] s12 u ∧
          At (a := a) l u 20 ∧ bytes a u = bytes a a.initial ∧
          HasWord u 13 (BitVec.ofNat 64 (blockBytes heap.top)) ∧
          HasWord u 11 (BitVec.ofNat 64 (n+16)) ∧
          HasWord u 10 (p.state) ∧
          HasWord u 12 (p.payload) := by
      have step16 := one_addi e (off := 16) (src := 11) (dst := 11) pc12 (by decide) (by decide) (by decide)
        (BitVec.ofNat 64 (n)) w12_11 (16) rfl
      have value16 : (BitVec.ofNat 64 (n)) + sign_extend (m := 64) (16 : BitVec 12) = BitVec.ofNat 64 (n+16) := by
        rw [BitVec.ofNat_add]; rfl
      rw [value16] at step16
      let s16 := regStep l.actualEntry 16 s12 11 (BitVec.ofNat 64 (n+16))
      have run16 := step16.1
      have m16 := (bytes_mem_congr (a := a) (s := s16) (t := s12) rfl).trans m12
      have w16_13 : HasWord s16 13 (BitVec.ofNat 64 (blockBytes heap.top)) :=
        regStep_keeps w12_13 (by decide) (by decide) (by decide)
      have w16_11 : HasWord s16 11 (BitVec.ofNat 64 (n+16)) :=
        word_set (by decide) _
      have w16_10 : HasWord s16 10 (p.state) :=
        regStep_keeps w12_10 (by decide) (by decide) (by decide)
      have w16_12 : HasWord s16 12 (p.payload) :=
        regStep_keeps w12_12 (by decide) (by decide) (by decide)
      exact ⟨s16,run16,step16.2,m16,w16_13,w16_11,w16_10,w16_12⟩
    obtain ⟨s20,run20,pc20,m20,w20_13,w20_11,w20_10,w20_12,w20_14⟩ :
        ∃ u, Steps l.actualEntry [⟨p.entry+20,4,none⟩] s16 u ∧
          At (a := a) l u 24 ∧ bytes a u = bytes a a.initial ∧
          HasWord u 13 (BitVec.ofNat 64 (blockBytes heap.top)) ∧
          HasWord u 11 (BitVec.ofNat 64 (n+16)) ∧
          HasWord u 10 (p.state) ∧
          HasWord u 12 (p.payload) ∧
          HasWord u 14 (BitVec.ofNat 64 (6)) := by
      have step20 := one_addi e (off := 20) (src := 0) (dst := 14) pc16 (by decide) (by decide) (by decide)
        (0) (by rfl) (6) rfl
      have value20 : (0) + sign_extend (m := 64) (6 : BitVec 12) = BitVec.ofNat 64 (6) := by
        rfl
      rw [value20] at step20
      let s20 := regStep l.actualEntry 20 s16 14 (BitVec.ofNat 64 (6))
      have run20 := step20.1
      have m20 := (bytes_mem_congr (a := a) (s := s20) (t := s16) rfl).trans m16
      have w20_13 : HasWord s20 13 (BitVec.ofNat 64 (blockBytes heap.top)) :=
        regStep_keeps w16_13 (by decide) (by decide) (by decide)
      have w20_11 : HasWord s20 11 (BitVec.ofNat 64 (n+16)) :=
        regStep_keeps w16_11 (by decide) (by decide) (by decide)
      have w20_10 : HasWord s20 10 (p.state) :=
        regStep_keeps w16_10 (by decide) (by decide) (by decide)
      have w20_12 : HasWord s20 12 (p.payload) :=
        regStep_keeps w16_12 (by decide) (by decide) (by decide)
      have w20_14 : HasWord s20 14 (BitVec.ofNat 64 (6)) :=
        word_set (by decide) _
      exact ⟨s20,run20,step20.2,m20,w20_13,w20_11,w20_10,w20_12,w20_14⟩
    obtain ⟨s24,run24,pc24,m24,w24_13,w24_11,w24_10,w24_12,w24_14,w24_15⟩ :
        ∃ u, Steps l.actualEntry [⟨p.entry+24,4,none⟩] s20 u ∧
          At (a := a) l u 28 ∧ bytes a u = bytes a a.initial ∧
          HasWord u 13 (BitVec.ofNat 64 (blockBytes heap.top)) ∧
          HasWord u 11 (BitVec.ofNat 64 (n+16)) ∧
          HasWord u 10 (p.state) ∧
          HasWord u 12 (p.payload) ∧
          HasWord u 14 (BitVec.ofNat 64 (6)) ∧
          HasWord u 15 (BitVec.ofNat 64 (blockBytes 6)) := by
      have step24 := one_addi e (off := 24) (src := 0) (dst := 15) pc20 (by decide) (by decide) (by decide)
        (0) (by rfl) (64) rfl
      have value24 : (0) + sign_extend (m := 64) (64 : BitVec 12) = BitVec.ofNat 64 (blockBytes 6) := by
        rfl
      rw [value24] at step24
      let s24 := regStep l.actualEntry 24 s20 15 (BitVec.ofNat 64 (blockBytes 6))
      have run24 := step24.1
      have m24 := (bytes_mem_congr (a := a) (s := s24) (t := s20) rfl).trans m20
      have w24_13 : HasWord s24 13 (BitVec.ofNat 64 (blockBytes heap.top)) :=
        regStep_keeps w20_13 (by decide) (by decide) (by decide)
      have w24_11 : HasWord s24 11 (BitVec.ofNat 64 (n+16)) :=
        regStep_keeps w20_11 (by decide) (by decide) (by decide)
      have w24_10 : HasWord s24 10 (p.state) :=
        regStep_keeps w20_10 (by decide) (by decide) (by decide)
      have w24_12 : HasWord s24 12 (p.payload) :=
        regStep_keeps w20_12 (by decide) (by decide) (by decide)
      have w24_14 : HasWord s24 14 (BitVec.ofNat 64 (6)) :=
        regStep_keeps w20_14 (by decide) (by decide) (by decide)
      have w24_15 : HasWord s24 15 (BitVec.ofNat 64 (blockBytes 6)) :=
        word_set (by decide) _
      exact ⟨s24,run24,step24.2,m24,w24_13,w24_11,w24_10,w24_12,w24_14,w24_15⟩
    exact ⟨s24,steps_append run4 (steps_append run8 (steps_append run12 (steps_append run16 (steps_append run20 (run24))))),pc24,m24,w24_13,w24_11,w24_14,w24_15,w24_10,w24_12⟩

end Quic.HeapAlloc.RISCV64
