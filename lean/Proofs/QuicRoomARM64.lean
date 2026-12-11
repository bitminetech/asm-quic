import Requirements.QuicRoomARM64Equal
import Proofs.QuicRoomContract
import Proofs.QuicRoomReference

namespace Quic.Room.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract Registered

set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

theorem decode_image : words.map decode = instructions.map some := by
  decide +kernel

theorem fetch_instruction {base : BitVec 64} {memory : Memory}
    (loaded : HasImage base memory) (i : Fin words.length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) decode_image
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes]
  rfl

theorem step_instruction {base : BitVec 64} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (i : Fin words.length)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) :
    Step (program base) s
      ((program base).evalInst (instructions[i.val]'(by exact i.isLt)) s) := by
  apply Step.exec running
  rw [pc]
  exact fetch_instruction loaded i

theorem compare_carry (a b : BitVec 64) :
    (AddWithCarry64 a (~~~b) true).2.c = decide (b.toNat ≤ a.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem preserveImage {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ j, j < 40 → pointer ≠ base + BitVec.ofNat 64 j)
    (byte : BitVec 8) : HasImage base (m.write8 pointer byte) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let address := base + BitVec.ofNat 64 (4 * i.val)
  have distinct (j : Nat) (small : j < 4) : address + BitVec.ofNat 64 j ≠ pointer := by
    unfold address
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    symm
    apply apart
    have bound : i.val < 10 := i.isLt
    omega
  have cell (j : Nat) (small : j < 4) :
      (m.write8 pointer byte).cells (address + BitVec.ofNat 64 j) =
        m.cells (address + BitVec.ofNat 64 j) := by
    simp [Memory.write8, distinct j small]
  have p0 : (m.write8 pointer byte).cells address = m.cells address := by simpa using cell 0 (by decide)
  have p1 := cell 1 (by decide)
  have p2 := cell 2 (by decide)
  have p3 := cell 3 (by decide)
  change address.toNat % 4 = 0 ∧ (m.write8 pointer byte).canExec address 4 = true ∧
    (m.write8 pointer byte).read32 address = words[i.val]
  have sameExec : (m.write8 pointer byte).canExec address 4 = m.canExec address 4 := by
    simp only [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc]
    simp only [show 1#64 + 1#64 = 2#64 by decide, show 1#64 + 2#64 = 3#64 by decide]
    rw [p0, p1, p2, p3]
  have sameWord : (m.write8 pointer byte).read32 address = m.read32 address := by
    simp only [Memory.read32, Memory.read8, BitVec.add_zero]
    rw [p0, p1, p2, p3]
  exact ⟨align, sameExec.trans executable, sameWord.trans word⟩

/-- An eight-byte output store preserves every instruction word when the
output is separated from all 40 code bytes. -/
theorem preserveImage64 {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ i, i < 8 → ∀ j, j < 40 → pointer + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (value : BitVec 64) : HasImage base (m.write64 pointer value) := by
  simp only [Memory.write64, BitVec.add_zero]
  refine preserveImage ?_ (by simpa using apart 7 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 6 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 5 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 4 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 3 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 2 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 1 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 0 (by decide)) _
  exact loaded


private theorem subResult (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  ac_rfl

private theorem select_result (a b : BitVec 64) :
    (if (AddWithCarry64 a (~~~b) true).2.c = false then 0 else a - b) = (if a.toNat < b.toNat then 0 else a - b) := by
  rw [compare_carry]
  by_cases h : a.toNat < b.toNat
  · simp [h, Nat.not_le_of_gt h]
  · simp [h, Nat.le_of_not_gt h]

private theorem result (os : OS) (load : Load os.profile) (s : State) (h : Entry os load s) :
    (executePrefix load.actualEntry s 7).readReg64 .x3 =
      word (size s) (count s) (reserve s) := by
  have r0 : s.mem.canRead (s.regs.regs 0#5) 8 = true := h.readSize
  have r1 : s.mem.canRead (s.regs.regs 0#5 + 16#64) 8 = true := h.readCount
  have r2 : s.mem.canRead (s.regs.regs 1#5) 8 = true := h.readReserve
  simp [executePrefix, instructions, Program.evalInst, execInstWithSvc, evalAddSub,
    evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes,
    Memory.readSized, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
    State.advancePC, State.setPState, RegFile.read, RegFile.write, ConditionHolds,
    shiftVal, shift64, r0, r1, r2, subResult]
  have subHeader : (AddWithCarry64 (s.mem.read64 (s.regs.regs 0#5)) 18446744073709551591#64 true).1 =
      s.mem.read64 (s.regs.regs 0#5) - 24#64 := subResult _ 24#64
  rw [subHeader]
  have subtractions := machine_subtractions (size s) (count s) (reserve s) h.header h.packed
  exact (select_result (size s - 24#64 - count s) (reserve s)).trans subtractions

private theorem prefix_next (base : BitVec 64) (s : State) (i : Fin words.length) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt))
      (executePrefix base s i.val) = executePrefix base s (i.val + 1) := by
  have bound : i.val < 10 := i.isLt
  have cases₀ : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
      i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 := by omega
  rcases cases₀ with h | h | h | h | h | h | h | h | h | h <;>
    simp [executePrefix, instructions, h]

set_option maxHeartbeats 3000000 in
private theorem early {os : OS} {load : Load os.profile} {s : State} (e : Entry os load s)
    (n : Nat) (bound : n ≤ 7) :
    let t := executePrefix load.actualEntry s n
    t.mem = s.mem ∧ t.status = .Running ∧ t.pc = s.pc + BitVec.ofNat 64 (4 * n) ∧
      ambient t = ambient s ∧
      ∀ r : BitVec 5, r ≠ 3 → r ≠ 4 → t.regs.read r = s.regs.read r := by
  have r0 : s.mem.canRead (s.regs.regs 0#5) 8 = true := e.readSize
  have r1 : s.mem.canRead (s.regs.regs 0#5 + 16#64) 8 = true := e.readCount
  have r2 : s.mem.canRead (s.regs.regs 1#5) 8 = true := e.readReserve
  have cases₀ : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨
      n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases cases₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [executePrefix, instructions, Program.evalInst, execInstWithSvc, evalAddSub,
    evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes,
    Memory.readSized, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
    State.advancePC, State.setPState, RegFile.read, RegFile.write, ConditionHolds,
    shiftVal, shift64, r0, r1, r2, subResult, ambient, e.running, BitVec.add_assoc]
  all_goals intro r r3 r4
  all_goals first
    | intro eq; exact (r3 eq).elim
    | simp only [if_neg r3, if_neg r4]

private theorem stored {os : OS} {load : Load os.profile} {s : State} (h : Entry os load s) :
    executePrefix load.actualEntry s 8 =
      ((executePrefix load.actualEntry s 7).setMem
        (s.mem.write64 (s.readReg64 .x2) (word (size s) (count s) (reserve s)))).advancePC := by
  let t := executePrefix load.actualEntry s 7
  have frame := early h 7 (by decide)
  have out : t.readReg64 .x2 = s.readReg64 .x2 := frame.2.2.2.2 2 (by decide) (by decide)
  have allowed : t.mem.canWrite (t.regs.read 2#5) 8 = true := by
    change t.mem.canWrite (t.readReg64 .x2) 8 = true
    rw [out]
    exact frame.1 ▸ h.writable
  change (program load.actualEntry).evalInst (.str .X64 .x3 (.Offset .x2 0)) t = _
  have permits : s.mem.canWrite (s.regs.read 2#5) 8 = true := h.writable
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, permits,
    State.readReg64, allowed, show t.mem = s.mem from frame.1,
    show t.regs.read 2#5 = s.regs.read 2#5 from out,
    show t.regs.read 3#5 = word (size s) (count s) (reserve s) from result os load s h, t]

private theorem cleared (base : BitVec 64) (s : State) :
    executePrefix base s 9 = ((executePrefix base s 8).writeReg64 .x0 0).advancePC := by
  have next := prefix_next base s ⟨8, by decide⟩
  change (program base).evalInst (.moveWide .W64 .MOVZ .x0 0 0)
    (executePrefix base s 8) = executePrefix base s 9 at next
  exact next.symm

private theorem finished (base : BitVec 64) (s : State) :
    executePrefix base s 10 =
      (executePrefix base s 9).setPC ((executePrefix base s 9).readReg64 .lr) := by
  have next := prefix_next base s ⟨9, by decide⟩
  change (program base).evalInst (.ret .lr) (executePrefix base s 9) =
    executePrefix base s 10 at next
  exact next.symm

set_option maxHeartbeats 4000000 in
private theorem ready {os : OS} {load : Load os.profile} {s : State} (h : Entry os load s)
    (i : Fin words.length) :
    let t := executePrefix load.actualEntry s i.val
    HasImage load.actualEntry t.mem ∧ t.status = .Running ∧
      t.pc = load.actualEntry + BitVec.ofNat 64 (4 * i.val) := by
  dsimp only
  have placed (v : BitVec 64) :
      HasImage load.actualEntry (s.mem.write64 (s.readReg64 .x2) v) := by
    apply preserveImage64 h.image _ v
    intro j hj k hk
    have bound : k < imageBytes.length := hk
    exact (h.outputCode k j bound hj).symm
  have bound : i.val < 10 := i.isLt
  by_cases earlier : i.val ≤ 7
  · obtain ⟨mem, running, pc, _⟩ := early h i.val earlier
    exact ⟨mem ▸ h.image, running, pc.trans (congrArg (· + _) h.pc)⟩
  · have cases₀ : i.val = 8 ∨ i.val = 9 := by omega
    have frame := early h 7 (by decide)
    rcases cases₀ with eight | nine
    · rw [eight, stored h]
      exact ⟨placed _, frame.2.1, by
        simp [State.advancePC, State.setMem, frame.2.2.1, h.pc, BitVec.add_assoc]⟩
    · rw [nine, cleared, stored h]
      exact ⟨placed _, frame.2.1, by
        simp [State.advancePC, State.setMem, State.writeReg64, frame.2.2.1, h.pc, BitVec.add_assoc]⟩

private theorem replay {os : OS} {load : Load os.profile} {s : State} (h : Entry os load s) :
    CountedSteps (program load.actualEntry) 10 s (executePrefix load.actualEntry s 10) := by
  have one (i : Fin words.length) : Step (program load.actualEntry)
      (executePrefix load.actualEntry s i.val) (executePrefix load.actualEntry s (i.val + 1)) := by
    rw [← prefix_next]
    exact step_instruction (ready h i).1 (ready h i).2.1 i (ready h i).2.2
  refine .next (one ⟨0, by decide⟩) ?_
  refine .next (one ⟨1, by decide⟩) ?_
  refine .next (one ⟨2, by decide⟩) ?_
  refine .next (one ⟨3, by decide⟩) ?_
  refine .next (one ⟨4, by decide⟩) ?_
  refine .next (one ⟨5, by decide⟩) ?_
  refine .next (one ⟨6, by decide⟩) ?_
  refine .next (one ⟨7, by decide⟩) ?_
  refine .next (one ⟨8, by decide⟩) ?_
  refine .next (one ⟨9, by decide⟩) (.zero _)

private theorem step_unique {base : BitVec 64} {s a b : State}
    (first : Step (program base) s a) (second : Step (program base) s b) : a = b := by
  have unhooked : (program base).externAt? s.pc = none := rfl
  cases first <;> cases second <;> simp_all

private theorem counted_unique {base : BitVec 64} {n : Nat} {s a b : State}
    (first : CountedSteps (program base) n s a) (second : CountedSteps (program base) n s b) : a = b := by
  induction first generalizing b with
  | zero => cases second; rfl
  | next one _ ih =>
    cases second with
    | next other rest =>
      cases step_unique one other
      exact ih rest

private theorem write64_byte (m : Memory) (address value : BitVec 64) (i : Nat) (hi : i < 8) :
    (m.write64 address value).read8 (address + BitVec.ofNat 64 i) = (value >>> (8 * i)).setWidth 8 := by
  rw [BitVec.setWidth_ushiftRight_eq_extractLsb]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Memory.read8, Memory.write64, Memory.write8] <;> bv_omega


private theorem finish {os : OS} {load : Load os.profile} {s : State} (h : Entry os load s) :
    let t := executePrefix load.actualEntry s 10
    (registered os).Output s t ∧ (registered os).returned load s t ∧
      (registered os).status t = some 0 := by
  dsimp only
  rw [finished, cleared, stored h]
  have frame := early h 7 (by decide)
  have link : (executePrefix load.actualEntry s 7).regs.read 30 = s.regs.read 30 :=
    frame.2.2.2.2 _ (by decide) (by decide)
  have returned : s.regs.read 30#5 = load.actualCall + 4 := h.link
  let t := executePrefix load.actualEntry s 7
  have link' : t.regs.regs 30#5 = load.actualCall + 4 := link.trans returned
  have env' : ambient t = ambient s := frame.2.2.2.1
  refine ⟨⟨rfl, ?_⟩, ⟨?_, frame.2.1, ?_, ?_⟩, rfl⟩
  · intro i hi
    exact congrArg some (write64_byte _ _ _ i hi)
  · exact link'
  · exact env'
  · intro r r0 r3 r4
    change (if r = 0#5 then 0#64 else t.regs.regs r) = s.regs.regs r
    change r ≠ 0#5 at r0
    rw [if_neg r0]
    exact frame.2.2.2.2 r r3 r4

def fixedTrace (k : Key) : List Registered.TraceEvent :=
  [(k.entry, some (k.actions, 8), none),
   (k.entry + 4, none, none),
   (k.entry + 8, some (k.actions + 16, 8), none),
   (k.entry + 12, none, none),
   (k.entry + 16, some (k.reserve, 8), none),
   (k.entry + 20, none, none),
   (k.entry + 24, none, none),
   (k.entry + 28, none, some (k.output, 8)),
   (k.entry + 32, none, none),
   (k.entry + 36, none, none)]

private theorem trace_fixed {os : OS} {load : Load os.profile} {s : State} (h : Entry os load s) :
    trace load.actualEntry s = fixedTrace ((registered os).publicKey load s) := by
  have ip (n : Nat) (hn : n < 10) := (ready h ⟨n, hn⟩).2.2
  have p2 : (executePrefix load.actualEntry s 2).readReg64 .x0 = s.readReg64 .x0 :=
    (early h 2 (by decide)).2.2.2.2 _ (by decide) (by decide)
  have p4 : (executePrefix load.actualEntry s 4).readReg64 .x1 = s.readReg64 .x1 :=
    (early h 4 (by decide)).2.2.2.2 _ (by decide) (by decide)
  have p7 : (executePrefix load.actualEntry s 7).readReg64 .x2 = s.readReg64 .x2 :=
    (early h 7 (by decide)).2.2.2.2 _ (by decide) (by decide)
  simp [trace, instructions, observe, List.range_succ, fixedTrace, registered,
    ip 0 (by decide), ip 1 (by decide), ip 2 (by decide), ip 3 (by decide),
    ip 4 (by decide), ip 5 (by decide), ip 6 (by decide), ip 7 (by decide),
    ip 8 (by decide), ip 9 (by decide), p2, p4, p7]
  rfl

private theorem access {os : OS} {load : Load os.profile} {s : State} (h : Entry os load s) :
    (registered os).Access load s (trace load.actualEntry s) := by
  rw [trace_fixed h]
  change _ ∧ _ ∧ _
  constructor
  · cases os <;> rfl
  constructor
  · rfl
  · have bound : load.actualEntry.toNat + 40 ≤ 2 ^ 64 := h.codeExtent
    have address (n : Nat) (hn : n < 40) :
        (load.actualEntry + BitVec.ofNat 64 n).toNat = load.actualEntry.toNat + n := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
      exact Nat.mod_eq_of_lt (by omega)
    have fits (n : Nat) (limit : n + 4 ≤ 40) :
        Fits ⟨load.actualEntry, 40⟩ ⟨.fetch, load.actualEntry + BitVec.ofNat 64 n, 4⟩ := by
      simp only [Fits, address n (by omega)]
      omega
    intro event member
    simp only [registered, fixedTrace, List.map_cons, List.map_nil, List.mem_cons,
      List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using fits 0 (by decide)
    · exact fits 4 (by decide)
    · exact fits 8 (by decide)
    · exact fits 12 (by decide)
    · exact fits 16 (by decide)
    · exact fits 20 (by decide)
    · exact fits 24 (by decide)
    · exact fits 28 (by decide)
    · exact fits 32 (by decide)
    · exact fits 36 (by decide)

private theorem target (os : OS) : Equal (registered os).Requirements := by
  apply equal_of_execution
  · constructor
    · intro load s h
      exact ⟨trace load.actualEntry s, executePrefix load.actualEntry s 10, replay h, rfl⟩
    · intro load s events t h fetched
      rw [fetched.2, trace_fixed h]
      change 10 ≤ 12
      decide
  · intro load s events t h fetched
    obtain rfl := counted_unique (replay h) fetched.1
    exact (finish h).2.2
  · intro load s events t h fetched
    obtain rfl := counted_unique (replay h) fetched.1
    exact (finish h).1
  · intro load s events t h fetched
    rw [fetched.2]
    exact access h
  · intro load s events t h fetched
    obtain rfl := counted_unique (replay h) fetched.1
    exact (finish h).2.1
  · intro load s alt es alternate t u h ha run alternateRun key
    have same : es = alternate := by
      rw [run.2, alternateRun.2, trace_fixed h, trace_fixed ha, key]
    exact ⟨same, congrArg ((registered os).fetches load) same⟩

theorem linux_equal : LinuxExpected := target .linux
theorem windows_equal : WindowsExpected := target .windows
theorem macos_equal : MacosExpected := target .macos

end Quic.Room.ARM64
