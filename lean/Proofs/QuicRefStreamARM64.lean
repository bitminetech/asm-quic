import Expected.QuicRefStreamARM64
import Proofs.QuicRefStreamContract
import Proofs.QuicRd8ARM64

namespace Quic.RefStream.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract Registered
open Quic.Rd8.ARM64 (stableCell stableAll)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 7000000
set_option maxRecDepth 4096

private abbrev g := Reg.gpr

private def ins : List Instr :=
  [.ldr .W64 .X64 false (g 1) (.Offset (g 1) 0),
   .addSubShift .W64 .ADD (g 1) (g 0) (g 1) .LSL 0,
   .ldr .W32 .W32 false (g 3) (.Offset (g 1) 4),
   .ldr .W64 .X64 false (g 4) (.Offset (g 0) 936),
   .addSubShift .W64 .SUBS .xzr (g 3) (g 4) .LSL 0,
   .bCond .CS 48,
   .ldr .W64 .X64 false (g 4) (.Offset (g 0) 928),
   .addSubShift .W64 .ADD (g 5) (g 3) (g 3) .LSL 2,
   .addSubShift .W64 .ADD (g 5) (g 3) (g 5) .LSL 1,
   .addSubShift .W64 .ADD (g 4) (g 4) (g 5) .LSL 5,
   .addSubShift .W64 .ADD (g 5) (g 0) (g 4) .LSL 0,
   .ldr .W32 .W32 false (g 6) (.Offset (g 5) 4),
   .cbz .W32 false (g 6) 20,
   .ldr .W32 .H16 false (g 6) (.Offset (g 5) 0),
   .ldr .W32 .H16 false (g 7) (.Offset (g 1) 2),
   .addSubShift .W32 .SUBS .xzr (g 6) (g 7) .LSL 0,
   .bCond .EQ 8,
   .moveWide .W64 .MOVZ (g 4) 0 0,
   .str .X64 (g 4) (.Offset (g 2) 0),
   .moveWide .W64 .MOVZ (g 0) 0 0,
   .ret (g 30)]

theorem image_decodes : words.map decode = ins.map some := by decide +kernel

theorem image_matches (os : OS) :
    (words.flatMap Program.wordToBytesLE).map UInt8.ofBitVec = image os.profile := by
  cases os <;> decide +kernel

private theorem addNoCarry (a b : Address) : (AddWithCarry64 a b false).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65), Nat.add_comm]

private theorem cmpUnsigned (a b : Address) :
    ConditionHolds .CS (AddWithCarry64 a (~~~b) true).2 = decide (b.toNat ≤ a.toNat) := by
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    have maxA := a.isLt
    have maxB := b.isLt
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem cmpEq (a b : BitVec 16) :
    ConditionHolds .EQ (AddWithCarry32 (a.setWidth 32) (~~~(b.setWidth 32)) true).2 =
      decide (a = b) := by
  let sum := 1#33 + ((~~~(b.setWidth 32)).setWidth 33 + (a.setWidth 32).setWidth 33)
  have maxA := a.isLt
  have maxB := b.isLt
  have sumNat : sum.toNat = 2^32 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change (sum.setWidth 32 == 0#32) = _
  have resultNat : (sum.setWidth 32).toNat = (2^32 - b.toNat + a.toNat) % 2^32 := by
    rw [BitVec.toNat_setWidth, sumNat]
  by_cases h : a = b
  · have he : sum.setWidth 32 = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [resultNat]
      change _ = 0
      simp [h]
      omega
    simp [he, h]
  · have natNe : a.toNat ≠ b.toNat := fun eq => h (BitVec.eq_of_toNat_eq eq)
    have he : sum.setWidth 32 ≠ 0#32 := by
      intro hzero
      have zero := congrArg BitVec.toNat hzero
      rw [resultNat] at zero
      change _ = 0 at zero
      omega
    simp [he, h]

private theorem indexWiden (v : BitVec 32) : (v.setWidth 64).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
  have := v.isLt
  omega

private theorem fetchAt {base : Address} {s t u : State} {es : List Registered.TraceEvent}
    (i : Fin words.length) (code : HasImage base s.mem) (run : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4*i.val))
    (step : (program base).evalInst (ins[i.val]'(by exact i.isLt)) s = t)
    (tail : Fetched (program base) t es u) :
    Fetched (program base) s (observe s (ins[i.val]'(by exact i.isLt)) :: es) u := by
  apply Fetched.next run
  · rw [pc]
    obtain ⟨aligned, executable, word⟩ := code i
    have decoded : decode words[i.val] = some (ins[i.val]'(by exact i.isLt)) := by
      have atSite := congrArg (fun l : List (Option Instr) => l[i.val]?) image_decodes
      dsimp only at atSite
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
        List.getElem?_eq_getElem (show i.val < ins.length from i.isLt)] at atSite
      exact Option.some.inj atSite
    simp only [program, Program.fetchMem, aligned, executable, word, decoded, Bool.not_true]
    rfl
  · rw [step]
    exact tail

private theorem glue {prog : Program} {s t u : State} {a b : List Registered.TraceEvent}
    (first : Fetched prog s a t) (next : Fetched prog t b u) :
    Fetched prog s (a ++ b) u := by
  induction first with
  | done => exact next
  | next alive fetch _ ih => exact .next alive fetch (ih next)


private def addr (base : Address) (i : Nat) := base + BitVec.ofNat 64 (4 * i)
private def atPC (base : Address) (i : Nat) (s : State) := s.setPC (addr base i)
private def wr (s : State) (reg : BitVec 5) (v : Address) := s.writeReg64 (g reg) v

private theorem wordLoad (base : Address) (s : State) (d b : BitVec 5) (off : Address)
    (allowed : s.mem.canRead (ptr s b + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (g d) (.Offset (g b) off)) s =
      (wr s d (s.mem.read64 (ptr s b + off))).advancePC := by
  simpa [ptr, wr] using Quic.Rd8.ARM64.wordLoad base s d b off allowed

private theorem load32 (base : Address) (s : State) (d b : BitVec 5) (off : Address)
    (allowed : s.mem.canRead (ptr s b + off) 4 = true) :
    (program base).evalInst (.ldr .W32 .W32 false (g d) (.Offset (g b) off)) s =
      (wr s d ((s.mem.read32 (ptr s b + off)).setWidth 64)).advancePC := by
  unfold ptr at allowed
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, ptr, wr, State.writeReg, allowed]

private theorem load16 (base : Address) (s : State) (d b : BitVec 5) (off : Address)
    (allowed : s.mem.canRead (ptr s b + off) 2 = true) :
    (program base).evalInst (.ldr .W32 .H16 false (g d) (.Offset (g b) off)) s =
      (wr s d ((s.mem.read16 (ptr s b + off)).setWidth 64)).advancePC := by
  unfold ptr at allowed
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, ptr, wr, State.writeReg, allowed]

private theorem addShift (base : Address) (s : State) (d a b : BitVec 5) (shift : Nat)
    (small : shift < 64) :
    (program base).evalInst (.addSubShift .W64 .ADD (g d) (g a) (g b) .LSL shift) s =
      (wr s d (ptr s a + (ptr s b <<< shift))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg, State.writeReg,
    Nat.mod_eq_of_lt small, addNoCarry, ptr, wr]

private theorem cmp64 (base : Address) (s : State) (a b : BitVec 5) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr (g a) (g b) .LSL 0) s =
      (s.setPState (AddWithCarry64 (ptr s a) (~~~(ptr s b)) true).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64, ptr]

private theorem cmp32 (base : Address) (s : State) (a b : BitVec 5) :
    (program base).evalInst (.addSubShift .W32 .SUBS .xzr (g a) (g b) .LSL 0) s =
      (s.setPState (AddWithCarry32 ((ptr s a).setWidth 32) (~~~((ptr s b).setWidth 32)) true).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift32,
    State.readReg, State.readReg32, State.writeReg, State.writeReg64, ptr]

private theorem readHeader (os : OS) (load : Load os.profile) (s : State) (e : Entry os load s) :
    let base := load.actualEntry
    let flags := (AddWithCarry64 ((index s).setWidth 64) (~~~count s) true).2
    let a := wr (wr (wr (wr s 1 (refOffset s)) 1 (refAddr s)) 3 ((index s).setWidth 64)) 4 (count s)
    let b := atPC base (if (index s).toNat < (count s).toNat then 6 else 17) (a.setPState flags)
    Fetched (program base) s
      [(base, some (refWord s, 8), none), (base + 4, none, none),
        (base + 8, some (refAddr s + 4, 4), none), (base + 12, some (state s + 936, 8), none),
        (base + 16, none, none), (base + 20, none, none)] b := by
  let base := load.actualEntry
  let w := (index s).setWidth 64
  let flags := (AddWithCarry64 w (~~~count s) true).2
  let s1 := atPC base 1 (wr s 1 (refOffset s))
  let s2 := atPC base 2 (wr s1 1 (refAddr s))
  let s3 := atPC base 3 (wr s2 3 w)
  let s4 := atPC base 4 (wr s3 4 (count s))
  let s5 := atPC base 5 (s4.setPState flags)
  let b := atPC base (if (index s).toNat < (count s).toNat then 6 else 17) s5
  change Fetched (program base) s _ b
  have h0 : (program base).evalInst ins[0] s = s1 := by
    have h := wordLoad base s 1 1 0 (by simpa [refWord] using e.refReadable)
    simpa [s1, ins, refWord, refOffset, atPC, addr, State.setPC, State.advancePC, wr,
      State.writeReg64, e.pc, base] using h
  have h1 : (program base).evalInst ins[1] s1 = s2 := by
    change (program base).evalInst (.addSubShift .W64 .ADD (g 1) (g 0) (g 1) .LSL 0) s1 = s2
    rw [addShift base s1 1 0 1 0 (by decide)]
    simp [s1, s2, refAddr, state, refOffset, ptr, atPC, addr, State.setPC, State.advancePC,
      wr, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
  have h2 : (program base).evalInst ins[2] s2 = s3 := by
    have addr2 : ptr s2 1 = refAddr s := by
      simp [s1, s2, ptr, atPC, State.setPC, wr, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
    have h := load32 base s2 3 1 4 (by rw [addr2]; exact e.indexReadable)
    simpa [ins, s3, w, index, addr2, s2, s1, ptr, atPC, addr, State.setPC,
      State.advancePC, wr, State.writeReg64, BitVec.add_assoc] using h
  have h3 : (program base).evalInst ins[3] s3 = s4 := by
    have addr3 : ptr s3 0 = state s := by
      simp [s1, s2, s3, state, ptr, atPC, State.setPC, wr, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
    have h := wordLoad base s3 4 0 936 (by rw [addr3]; exact e.countReadable)
    simpa [ins, s4, count, addr3, s3, s2, s1, atPC, addr, State.setPC,
      State.advancePC, wr, State.writeReg64, BitVec.add_assoc] using h
  have h4 : (program base).evalInst ins[4] s4 = s5 := by
    change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (g 3) (g 4) .LSL 0) s4 = s5
    rw [cmp64 base s4 3 4]
    simp [s1, s2, s3, s4, s5, flags, ptr, atPC, addr, State.setPC, State.setPState,
      State.advancePC, wr, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
  have h5 : (program base).evalInst ins[5] s5 = b := by
    change (if ConditionHolds .CS s5.pstate then s5.setPC (s5.pc + 48) else s5.advancePC) = b
    rw [show s5.pstate = flags from rfl, cmpUnsigned, show w.toNat = (index s).toNat from indexWiden _]
    by_cases h : (index s).toNat < (count s).toNat
    · simp [h, show ¬ (count s).toNat ≤ (index s).toNat by omega, b, s5, atPC, addr,
        State.setPC, State.advancePC, BitVec.add_assoc]
    · simp [h, show (count s).toNat ≤ (index s).toNat by omega, b, s5, atPC, addr,
        State.setPC, State.advancePC, BitVec.add_assoc]
  have f5 := fetchAt (s := s5) ⟨5, by decide⟩ e.code e.running rfl h5 (.done b)
  have f4 := fetchAt (s := s4) ⟨4, by decide⟩ e.code e.running rfl h4 f5
  have f3 := fetchAt (s := s3) ⟨3, by decide⟩ e.code e.running rfl h3 f4
  have f2 := fetchAt (s := s2) ⟨2, by decide⟩ e.code e.running rfl h2 f3
  have f1 := fetchAt (s := s1) ⟨1, by decide⟩ e.code e.running rfl h1 f2
  have f0 := fetchAt ⟨0, by decide⟩ e.code e.running (by simpa [base] using e.pc) h0 f1
  simpa [observe, ins, e.pc, base, addr, atPC, ptr, refWord, state, wr, State.setPC,
    State.setPState, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, s1, s2, s3, s4, s5] using f0


private theorem readSlot (base : Address) (origin s : State)
    (code : HasImage base s.mem) (alive : s.status = .Running) (pc : s.pc = addr base 6)
    (mem : s.mem = origin.mem)
    (stateReg : ptr s 0 = state origin) (indexReg : ptr s 3 = (index origin).setWidth 64)
    (tableOk : origin.mem.canRead (state origin + 928) 8 = true)
    (slotOk : origin.mem.canRead (slotAddr origin + 4) 4 = true) :
    let w := (index origin).setWidth 64
    let five := w + (w <<< (2 : Nat))
    let eleven := w + (five <<< (1 : Nat))
    let r := wr (wr (wr (wr (wr (wr s 4 (table origin)) 5 five) 5 eleven)
      4 (selected (table origin) (index origin))) 5 (slotAddr origin))
      6 ((input origin).used.setWidth 64)
    let t := atPC base (if (input origin).used = 0 then 17 else 13) r
    Fetched (program base) s
      [(base + 24, some (state origin + 928, 8), none), (base + 28, none, none),
       (base + 32, none, none), (base + 36, none, none), (base + 40, none, none),
       (base + 44, some (slotAddr origin + 4, 4), none), (base + 48, none, none)] t := by
  have indexReg' : s.regs.regs 3#5 = (index origin).setWidth 64 := indexReg
  have stateReg' : s.regs.regs 0#5 = state origin := stateReg
  let w := (index origin).setWidth 64
  let five := w + (w <<< (2 : Nat))
  let eleven := w + (five <<< (1 : Nat))
  let off := selected (table origin) (index origin)
  let used := (input origin).used
  let a := atPC base 7 (wr s 4 (table origin))
  let b := atPC base 8 (wr a 5 five)
  let c := atPC base 9 (wr b 5 eleven)
  let d := atPC base 10 (wr c 4 off)
  let f := atPC base 11 (wr d 5 (slotAddr origin))
  let j := atPC base 12 (wr f 6 (used.setWidth 64))
  let t := atPC base (if used = 0 then 17 else 13) j
  change Fetched (program base) s _ t
  have h6 : (program base).evalInst ins[6] s = a := by
    have h := wordLoad base s 4 0 928 (by rw [stateReg, mem]; exact tableOk)
    rw [stateReg] at h
    simpa [ins, a, table, mem, atPC, addr, State.setPC, State.advancePC, wr,
      State.writeReg64, pc, BitVec.add_assoc] using h
  have h7 : (program base).evalInst ins[7] a = b := by
    change (program base).evalInst (.addSubShift .W64 .ADD (g 5) (g 3) (g 3) .LSL 2) a = b
    rw [addShift base a 5 3 3 2 (by decide)]
    simp [a, b, w, five, atPC, addr, State.setPC, State.advancePC, ptr, wr, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, indexReg', BitVec.add_assoc]
  have h8 : (program base).evalInst ins[8] b = c := by
    change (program base).evalInst (.addSubShift .W64 .ADD (g 5) (g 3) (g 5) .LSL 1) b = c
    rw [addShift base b 5 3 5 1 (by decide)]
    simp [a, b, c, w, eleven, atPC, addr, State.setPC, State.advancePC, ptr, wr,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write, indexReg', BitVec.add_assoc]
  have h9 : (program base).evalInst ins[9] c = d := by
    change (program base).evalInst (.addSubShift .W64 .ADD (g 4) (g 4) (g 5) .LSL 5) c = d
    rw [addShift base c 4 4 5 5 (by decide)]
    have scaled : table origin + (eleven <<< (5 : Nat)) = off := selected_arm_scaling _ _
    simp [a, b, c, d, scaled, atPC, addr, State.setPC, State.advancePC, ptr, wr,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
  have h10 : (program base).evalInst ins[10] d = f := by
    change (program base).evalInst (.addSubShift .W64 .ADD (g 5) (g 0) (g 4) .LSL 0) d = f
    rw [addShift base d 5 0 4 0 (by decide)]
    simp [a, b, c, d, f, off, slotAddr, atPC, addr, State.setPC, State.advancePC, ptr, wr,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write, stateReg', BitVec.add_assoc]
  have addrF : ptr f 5 = slotAddr origin := by
    simp [f, ptr, atPC, State.setPC, wr, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  have h11 : (program base).evalInst ins[11] f = j := by
    have h := load32 base f 6 5 4 (by rw [addrF]; exact mem ▸ slotOk)
    simpa [ins, j, used, input, addrF, mem, a, b, c, d, f, atPC, addr, State.setPC,
      State.advancePC, wr, State.writeReg64, BitVec.add_assoc] using h
  have h12 : (program base).evalInst ins[12] j = t := by
    have zero : ((used.setWidth 64).setWidth 32).setWidth 64 = used.setWidth 64 := by
      simp
    have cmp : j.readReg .W32 (g 6) = used.setWidth 64 := by
      simpa [j, State.readReg, State.readReg32, State.readReg64, atPC, State.setPC, wr,
        State.writeReg64, RegFile.read, RegFile.write] using zero
    change (if j.readReg .W32 (g 6) == 0 then j.setPC (j.pc + 20) else j.advancePC) = t
    rw [cmp]
    by_cases used0 : used = 0
    · simp [used0, t, j, atPC, addr, State.setPC, State.advancePC, BitVec.add_assoc]
    · have used0' : used ≠ 0#32 := used0
      have nonzero : used.setWidth 64 ≠ 0#64 := by
        intro same
        have eq := congrArg (BitVec.setWidth 32) same
        exact used0 (by simpa using eq)
      simp [used0', nonzero, t, j, atPC, addr, State.setPC, State.advancePC, BitVec.add_assoc]
  have f12 := fetchAt (s := j) ⟨12, by decide⟩ code alive rfl h12 (.done t)
  have f11 := fetchAt (s := f) ⟨11, by decide⟩ code alive rfl h11 f12
  have f10 := fetchAt (s := d) ⟨10, by decide⟩ code alive rfl h10 f11
  have f9 := fetchAt (s := c) ⟨9, by decide⟩ code alive rfl h9 f10
  have f8 := fetchAt (s := b) ⟨8, by decide⟩ code alive rfl h8 f9
  have f7 := fetchAt (s := a) ⟨7, by decide⟩ code alive rfl h7 f8
  have f6 := fetchAt (s := s) ⟨6, by decide⟩ code alive pc h6 f7
  have pc7 : a.pc = base + 28 := rfl
  have pc8 : b.pc = base + 32 := rfl
  have pc9 : c.pc = base + 36 := rfl
  have pc10 : d.pc = base + 40 := rfl
  have pc11 : f.pc = base + 44 := rfl
  have pc12 : j.pc = base + 48 := rfl
  have pc6 : s.pc = base + 24 := pc
  have reg0 : ptr s 0#5 = state origin := stateReg
  simpa [ins, observe, pc6, pc7, pc8, pc9, pc10, pc11, pc12, addrF, reg0] using f6

private theorem readGeneration (base : Address) (origin s : State)
    (code : HasImage base s.mem) (alive : s.status = .Running) (pc : s.pc = addr base 13)
    (mem : s.mem = origin.mem)
    (slotReg : ptr s 5 = slotAddr origin) (refReg : ptr s 1 = refAddr origin)
    (slotOk : origin.mem.canRead (slotAddr origin) 2 = true)
    (refOk : origin.mem.canRead (refAddr origin + 2) 2 = true) :
    let gen := (input origin).generation
    let ref := (input origin).refGeneration
    let flags := (AddWithCarry32 (gen.setWidth 32) (~~~(ref.setWidth 32)) true).2
    let t := atPC base (if gen = ref then 18 else 17)
      ((wr (wr s 6 (gen.setWidth 64)) 7 (ref.setWidth 64)).setPState flags)
    Fetched (program base) s
      [(base + 52, some (slotAddr origin, 2), none), (base + 56, some (refAddr origin + 2, 2), none),
       (base + 60, none, none), (base + 64, none, none)] t := by
  let gen := (input origin).generation
  let ref := (input origin).refGeneration
  let flags := (AddWithCarry32 (gen.setWidth 32) (~~~(ref.setWidth 32)) true).2
  let a := atPC base 14 (wr s 6 (gen.setWidth 64))
  let b := atPC base 15 (wr a 7 (ref.setWidth 64))
  let c := atPC base 16 (b.setPState flags)
  let t := atPC base (if gen = ref then 18 else 17) c
  change Fetched (program base) s _ t
  have h13 : (program base).evalInst ins[13] s = a := by
    have h := load16 base s 6 5 0 (by rw [slotReg, mem]; simpa using slotOk)
    rw [slotReg] at h
    simpa [ins, a, gen, input, mem, atPC, addr, State.setPC, State.advancePC, wr,
      State.writeReg64, pc, BitVec.add_assoc] using h
  have aRef : ptr a 1 = refAddr origin := by
    have eq : s.regs.regs 1#5 = refAddr origin := refReg
    simp [a, atPC, State.setPC, wr, State.writeReg64, ptr, State.readReg64, RegFile.read, RegFile.write, eq]
  have h14 : (program base).evalInst ins[14] a = b := by
    have h := load16 base a 7 1 2 (by rw [aRef]; exact mem ▸ refOk)
    rw [aRef] at h
    simpa [ins, a, b, ref, input, mem, atPC, addr, State.setPC, State.advancePC, wr,
      State.writeReg64, BitVec.add_assoc] using h
  have h15 : (program base).evalInst ins[15] b = c := by
    change (program base).evalInst (.addSubShift .W32 .SUBS .xzr (g 6) (g 7) .LSL 0) b = c
    rw [cmp32]
    simp [a, b, c, flags, ptr, atPC, addr, State.setPC, State.setPState,
      State.advancePC, wr, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
  have h16 : (program base).evalInst ins[16] c = t := by
    change (if ConditionHolds .EQ c.pstate then c.setPC (c.pc + 8) else c.advancePC) = t
    rw [show c.pstate = flags from rfl, cmpEq]
    by_cases h : gen = ref <;> simp [h, t, c, atPC, addr, State.setPC, State.advancePC, BitVec.add_assoc]
  have f16 := fetchAt (s := c) ⟨16, by decide⟩ code alive rfl h16 (.done t)
  have f15 := fetchAt (s := b) ⟨15, by decide⟩ code alive rfl h15 f16
  have f14 := fetchAt (s := a) ⟨14, by decide⟩ code alive rfl h14 f15
  have f13 := fetchAt (s := s) ⟨13, by decide⟩ code alive pc h13 f14
  have pc13 : s.pc = base + 52 := pc
  have pc14 : a.pc = base + 56 := rfl
  have pc15 : b.pc = base + 60 := rfl
  have pc16 : c.pc = base + 64 := rfl
  have slotReg' : ptr s 5#5 = slotAddr origin := slotReg
  have aRef' : ptr a 1#5 = refAddr origin := aRef
  simpa [ins, observe, pc13, pc14, pc15, pc16, slotReg', aRef'] using f13

private theorem stableImage {base p : Address} {m : Memory} (value : Address) (loaded : HasImage base m)
    (apart : ∀ i j, i < 84 → j < 8 → base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    HasImage base (m.write64 p value) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let a := addr base i.val
  have cells (j : Nat) (hj : j < 4) : (m.write64 p value).cells (a + BitVec.ofNat 64 j) =
      m.cells (a + BitVec.ofNat 64 j) := by
    apply stableCell
    intro k hk
    unfold a addr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h : i.val < 21 := i.isLt
    exact apart (4 * i.val + j) k (by omega) hk
  have ⟨perm, _⟩ := stableAll a 4 cells
  change a.toNat % 4 = 0 ∧ (m.write64 p value).canExec a 4 = true ∧ (m.write64 p value).read32 a = _
  refine ⟨align, ?_, ?_⟩
  · simpa only [Memory.canExec, perm] using executable
  · change m.read32 a = _ at word
    rw [← word]
    simp only [Memory.read32, Memory.read8, cells 0 (by decide), cells 1 (by decide),
      cells 2 (by decide), cells 3 (by decide)]

private theorem wordByte (m : Memory) (p w : Address) (i : Nat) (hi : i < 8) :
    (m.write64 p w).read8 (p + BitVec.ofNat 64 i) = (w >>> (8 * i)).setWidth 8 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Memory.write64, Memory.write8, Memory.read8, BitVec.extractLsb'] <;> rfl

private theorem finish (base : Address) (s : State) (miss : Bool)
    (code : HasImage base s.mem) (alive : s.status = .Running)
    (pc : s.pc = addr base (if miss then 17 else 18))
    (writable : s.mem.canWrite (output s) 8 = true)
    (apart : ∀ i j, i < 84 → j < 8 → base + BitVec.ofNat 64 i ≠ output s + BitVec.ofNat 64 j) :
    let value := if miss then 0 else ptr s 4
    let reset := if miss then wr s 4 0 else s
    let t := ((wr (reset.setMem (s.mem.write64 (output s) value)) 0 0).setPC (ptr s 30))
    Fetched (program base) s
      ((if miss then [(base + 68, none, none)] else []) ++
        [(base + 72, none, some (output s, 8)), (base + 76, none, none), (base + 80, none, none)]) t := by
  let value := if miss then 0 else ptr s 4
  let reset := if miss then wr s 4 0 else s
  let a := atPC base 18 reset
  let b := atPC base 19 (a.setMem (s.mem.write64 (output s) value))
  let c := atPC base 20 (wr b 0 0)
  let t := c.setPC (ptr s 30)
  change Fetched (program base) s _ t
  have aMem : a.mem = s.mem := by cases miss <;> rfl
  have aOut : ptr a 2 = output s := by
    cases miss <;> simp [a, reset, wr, atPC, State.setPC, State.writeReg64, ptr, output,
      State.readReg64, RegFile.read, RegFile.write]
  have aValue : ptr a 4 = value := by
    cases miss <;> simp [a, value, reset, wr, atPC, State.setPC, State.writeReg64, ptr,
      State.readReg64, RegFile.read, RegFile.write]
  have h18 : (program base).evalInst ins[18] a = b := by
    have allowed : a.mem.canWrite (ptr a 2 + 0#64) 8 = true := by rw [BitVec.add_zero, aMem, aOut]; exact writable
    have h := Quic.Rd8.ARM64.wordStore base a 4 2 0 allowed
    change (Quic.Rd8.ARM64.program base).evalInst (.str .X64 (g 4) (.Offset (g 2) 0)) a =
      (a.setMem (a.mem.write64 (ptr a 2 + 0) (ptr a 4))).advancePC at h
    rw [aMem, aOut, aValue] at h
    simpa [b, ins, atPC, addr, State.advancePC, State.setPC, State.setMem, a, BitVec.add_assoc] using h
  have h19 : (program base).evalInst ins[19] b = c := by
    simp [ins, Program.evalInst, execInstWithSvc, c, b, wr, atPC, addr, State.setPC, State.setMem,
      State.advancePC, State.writeReg, State.writeReg64, BitVec.add_assoc]
  have h20 : (program base).evalInst ins[20] c = t := by
    change c.setPC (ptr c 30) = c.setPC (ptr s 30)
    cases miss <;> simp [c, b, a, reset, wr, atPC, State.setPC, State.setMem,
      State.writeReg64, ptr, State.readReg64, RegFile.read, RegFile.write]
  have codeOut := stableImage value code apart
  have aliveA : a.status = .Running := by cases miss <;> exact alive
  have f20 := fetchAt (s := c) ⟨20, by decide⟩ codeOut aliveA rfl h20 (.done t)
  have f19 := fetchAt (s := b) ⟨19, by decide⟩ codeOut aliveA rfl h19 f20
  have f18 := fetchAt (s := a) ⟨18, by decide⟩ (aMem.symm ▸ code) aliveA rfl h18 f19
  have aPC : a.pc = base + 72 := rfl
  have bPC : b.pc = base + 76 := rfl
  have cPC : c.pc = base + 80 := rfl
  have aOut' : ptr a 2#5 = output s := aOut
  have tail : Fetched (program base) a
      [(base + 72, none, some (output s,8)), (base + 76, none, none), (base + 80, none, none)] t := by
    simpa [observe, ins, aPC, bPC, cPC, aOut'] using f18
  cases miss
  · have same : a = s := by
      simp only [a, reset, Bool.false_eq_true, ↓reduceIte]
      cases s
      simp_all [atPC, State.setPC]
    simpa [same] using tail
  · have h17 : (program base).evalInst ins[17] s = a := by
      simp [ins, Program.evalInst, execInstWithSvc, a, reset, wr, atPC, addr, State.setPC,
        State.advancePC, State.writeReg, State.writeReg64, pc, BitVec.add_assoc]
    have f17 := fetchAt (s := s) ⟨17, by decide⟩ code alive pc h17 tail
    have pc17 : s.pc = base + 68 := pc
    simpa [observe, ins, pc17] using f17

private theorem wordByPath (s : State) :
    (input s).word = if (input s).path = .live then (input s).slotOffset else 0 := by
  have low : ((input s).generation.setWidth 32).setWidth 16 = (input s).generation := by simp
  simpa [Input.word, Input.slotOffset, Input.path, low] using
    result_of_path (input s).table (input s).count (input s).index (input s).refGeneration
      (fun _ => ((input s).used, (input s).generation.setWidth 32))

private theorem replay (os : OS) (load : Load os.profile) (s : State) (e : Entry os load s) :
    ∃ t, (registered os).fetched load s (trace os.profile ((registered os).publicKey load s)) t ∧
      (registered os).Output s t ∧ (registered os).returned load s t ∧ (registered os).status t = some 0 := by
  let base := load.actualEntry
  let w := (index s).setWidth 64
  let flags := (AddWithCarry64 w (~~~count s) true).2
  let a := (wr (wr (wr (wr s 1 (refOffset s)) 1 (refAddr s)) 3 w) 4 (count s)).setPState flags
  let b := atPC base (if (index s).toNat < (count s).toNat then 6 else 17) a
  let five := w + (w <<< (2 : Nat))
  let eleven := w + (five <<< (1 : Nat))
  let slot := (input s).slotOffset
  let c := wr (wr (wr (wr (wr (wr b 4 (table s)) 5 five) 5 eleven) 4 slot) 5 (slotAddr s))
      6 ((input s).used.setWidth 64)
  let d := atPC base (if (input s).used = 0#32 then 17 else 13) c
  let gen := (input s).generation
  let ref := (input s).refGeneration
  let genFlags := (AddWithCarry32 (gen.setWidth 32) (~~~(ref.setWidth 32)) true).2
  let f := atPC base (if gen = ref then 18 else 17)
      ((wr (wr d 6 (gen.setWidth 64)) 7 (ref.setWidth 64)).setPState genFlags)
  let word := (input s).word
  have headRun := readHeader os load s e
  have slotRun (valid : (index s).toNat < (count s).toNat) :=
    readSlot base s b e.code e.running (by simp [b, valid, atPC, State.setPC]) rfl
      (by simp [b, a, state, ptr, atPC, State.setPC, State.setPState, wr, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write])
      (by simp [b, a, w, ptr, atPC, State.setPC, State.setPState, wr, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write])
      (e.tableReadable valid) (e.usedReadable valid)
  have genRun (valid : (index s).toNat < (count s).toNat) (used : (input s).used ≠ 0#32) :=
    readGeneration base s d e.code e.running (by simp [d, used, atPC, State.setPC]) rfl
      (by simp [d, c, ptr, atPC, State.setPC, wr, State.writeReg64, State.readReg64, RegFile.read, RegFile.write])
      (by simp [d, c, b, a, ptr, atPC, State.setPC, State.setPState, wr,
        State.writeReg64, State.readReg64, RegFile.read, RegFile.write])
      (e.genReadable valid used) (e.refGenReadable valid used)
  let k := (registered os).publicKey load s
  have makeResult (stage : State) (miss : Bool) (events : List Registered.TraceEvent)
      (ran : Fetched (program base) s events stage)
      (pc : stage.pc = addr base (if miss then 17 else 18))
      (memory : stage.mem = s.mem) (alive : stage.status = .Running) (sp : stage.sp = s.sp)
      (outputAddr : output stage = output s) (link : ptr stage 30 = ptr s 30)
      (environment : ambient stage = ambient s)
      (saved : ∀ i : BitVec 5, i ≠ 0 → i ≠ 1 → i ≠ 3 → i ≠ 4 → i ≠ 5 → i ≠ 6 → i ≠ 7 →
        stage.regs.read i = s.regs.read i)
      (value : (if miss then 0 else ptr stage 4) = word)
      (obs : events ++ ((if miss then [(base + 68, none, none)] else []) ++
        [(base + 72, none, some (output s,8)), (base + 76, none, none), (base + 80, none, none)]) =
        trace os.profile k) :
      ∃ t, (registered os).fetched load s (trace os.profile k) t ∧
        (registered os).Output s t ∧ (registered os).returned load s t ∧ (registered os).status t = some 0 := by
    let reset := if miss then wr stage 4 0 else stage
    let t := (wr (reset.setMem (s.mem.write64 (output s) word)) 0 0).setPC (ptr s 30)
    have tail := finish base stage miss (memory.symm ▸ e.code) alive pc
      (by rw [memory, outputAddr]; exact e.outputWritable)
      (by simpa only [outputAddr] using e.outputCode)
    have tail' : Fetched (program base) stage
        ((if miss then [(base + 68, none, none)] else []) ++
          [(base + 72, none, some (output s,8)), (base + 76, none, none), (base + 80, none, none)]) t := by
      simpa only [memory, outputAddr, value, link, t, reset] using tail
    refine ⟨t, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · change (trace os.profile k).length = steps (input s).path
      generalize hk : (input s).path = p
      cases os <;> cases p <;> simp [trace, k, registered, OS.profile, x86, hk, steps]
    · rw [← obs]
      exact glue ran tail'
    · refine ⟨by cases miss <;> rfl, ?_, ?_⟩
      · intro addr apart
        change (s.mem.write64 (output s) word).read8 addr = s.mem.read8 addr
        simp only [Memory.read8, stableCell s.mem (output s) addr word apart]
      · intro i hi
        exact congrArg some (wordByte s.mem (output s) word i hi)
    · refine ⟨e.link, ?_, ?_, ?_, ?_⟩
      · cases miss <;> exact sp
      · cases miss <;> exact alive
      · intro i h0 h1 h3 h4 h5 h6 h7
        have neq0 : i ≠ 0#5 := h0
        have neq4 : i ≠ 4#5 := h4
        have original := saved i h0 h1 h3 h4 h5 h6 h7
        cases miss <;>
          simp [t, reset, wr, State.setPC, State.setMem, State.writeReg64, RegFile.write, RegFile.read,
            neq0, neq4] at original ⊢ <;> exact original
      · cases miss <;> exact environment
    · cases miss <;> rfl
  by_cases valid : (index s).toNat < (count s).toNat
  · by_cases used : (input s).used = 0#32
    · have pathEq : (input s).path = .unused := by
        unfold Input.path path
        change (if (index s).toNat < (count s).toNat then _ else _) = _
        simp [valid, used]
      refine makeResult d true _ (glue headRun (slotRun valid))
        (by simp [d, used, atPC, State.setPC]) rfl e.running rfl rfl rfl rfl ?_ ?_ ?_
      · intro i h0 h1 h3 h4 h5 h6 h7
        simp [d, c, b, a, atPC, wr, State.setPC, State.setPState, State.writeReg64,
          RegFile.read, RegFile.write, show i ≠ 1#5 from h1, show i ≠ 3#5 from h3,
          show i ≠ 4#5 from h4, show i ≠ 5#5 from h5, show i ≠ 6#5 from h6]
      · simp [word, wordByPath, pathEq]
      · cases os <;> simp only [trace, k, registered, OS.profile, pathEq] <;>
          simp [x86, base, Input.slotOffset, input, slotAddr, refAddr]
    · have ran := glue (glue headRun (slotRun valid)) (genRun valid used)
      have saved (i : BitVec 5) (h0 : i ≠ 0) (h1 : i ≠ 1) (h3 : i ≠ 3) (h4 : i ≠ 4)
          (h5 : i ≠ 5) (h6 : i ≠ 6) (h7 : i ≠ 7) : f.regs.read i = s.regs.read i := by
        simp [f, d, c, b, a, atPC, wr, State.setPC, State.setPState, State.writeReg64,
          RegFile.read, RegFile.write, show i ≠ 1#5 from h1, show i ≠ 3#5 from h3,
          show i ≠ 4#5 from h4, show i ≠ 5#5 from h5, show i ≠ 6#5 from h6, show i ≠ 7#5 from h7]
      by_cases generation : gen = ref
      · have pathEq : (input s).path = .live := by
          unfold Input.path path
          change (if (index s).toNat < (count s).toNat then
            if (input s).used = 0#32 then _ else if gen = ref then _ else _ else _) = _
          simp [valid, used, generation]
        refine makeResult f false _ ran (by simp [f, generation, atPC, State.setPC]) rfl e.running rfl rfl rfl rfl saved ?_ ?_
        · simp [word, wordByPath, pathEq, f, d, c, atPC, State.setPC, State.setPState, wr,
            ptr, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, slot]
        · cases os <;> simp only [trace, k, registered, OS.profile, pathEq] <;>
          simp [x86, base, Input.slotOffset, input, slotAddr, refAddr]
      · have pathEq : (input s).path = .stale := by
          unfold Input.path path
          change (if (index s).toNat < (count s).toNat then
            if (input s).used = 0#32 then _ else if gen = ref then _ else _ else _) = _
          simp [valid, used, generation]
        refine makeResult f true _ ran (by simp [f, generation, atPC, State.setPC]) rfl e.running rfl rfl rfl rfl saved ?_ ?_
        · simp [word, wordByPath, pathEq]
        · cases os <;> simp only [trace, k, registered, OS.profile, pathEq] <;>
          simp [x86, base, Input.slotOffset, input, slotAddr, refAddr]
  · have pathEq : (input s).path = .outOfTable := by
      unfold Input.path path
      change (if (index s).toNat < (count s).toNat then _ else _) = _
      simp [valid]
    refine makeResult b true _ headRun (by simp [b, valid, atPC, State.setPC]) rfl e.running rfl rfl rfl rfl ?_ ?_ ?_
    · intro i h0 h1 h3 h4 h5 h6 h7
      simp [b, a, atPC, wr, State.setPC, State.setPState, State.writeReg64, RegFile.read, RegFile.write,
        show i ≠ 1#5 from h1, show i ≠ 3#5 from h3, show i ≠ 4#5 from h4]
    · simp [word, wordByPath, pathEq]
    · cases os <;> simp only [trace, k, registered, OS.profile, pathEq] <;>
        simp [x86, base, refAddr]

private theorem unique {base : Address} {s a b : State} {left right : List Registered.TraceEvent}
    (ha : Fetched (program base) s left a) (hb : Fetched (program base) s right b)
    (len : left.length = right.length) : a = b ∧ left = right := by
  induction ha generalizing right b with
  | done => cases hb <;> simp_all
  | next _ instruction _ ih =>
    cases hb with
    | done => simp at len
    | next _ other remaining =>
      cases Option.some.inj (instruction.symm.trans other)
      obtain ⟨rfl, rfl⟩ := ih remaining (Nat.succ.inj len)
      exact ⟨rfl, rfl⟩

private theorem fetchBounded (os : OS) (entry pc : Address)
    (valid : (Region.mk entry 84).Valid) (event : Event)
    (membership : event ∈ fetchEventsAt os.profile entry pc) :
    Fits ⟨entry, 84⟩ event := by
  have collected : event ∈ ((List.range 21).map (fun i => (4 * i,4)) |>.filter (fun (a, _) => a == (pc - entry).toNat)).map (fun (_, n) => ⟨.fetch, pc, n⟩) := by
    cases os <;> simpa [fetchEventsAt, OS.profile, fetchSites, x86] using membership
  obtain ⟨⟨off, width⟩, atSite, rfl⟩ := List.mem_map.mp collected
  obtain ⟨indexSite, hit⟩ := List.mem_filter.mp atSite
  obtain ⟨i, hi, eq⟩ := List.mem_map.mp indexSite
  cases eq
  have offset : 4 * i = (pc - entry).toNat := by simpa using hit
  have address : pc = entry + BitVec.ofNat 64 (4 * i) := by
    have normalized : BitVec.ofNat 64 (pc - entry).toNat = pc - entry := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (pc - entry).isLt]
    rw [offset, normalized, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [address]
  exact offset_fits entry 84 (4 * i) 4 valid (by have := List.mem_range.mp hi; omega) (by decide)

private theorem dataBounded (os : OS) (k : Registered.Public) (n : Nat) (e : Event)
    (refIndex : Fits ⟨k.state, n⟩ ⟨.read, k.state + k.refOffset + 4, 4⟩)
    (refGen : Fits ⟨k.state, n⟩ ⟨.read, k.state + k.refOffset + 2, 2⟩)
    (ct : Fits ⟨k.state, n⟩ ⟨.read, k.state + 936, 8⟩)
    (tb : Fits ⟨k.state, n⟩ ⟨.read, k.state + 928, 8⟩)
    (used : k.path ≠ .outOfTable → Fits ⟨k.state, n⟩ ⟨.read, k.state + k.slotOffset + 4, 4⟩)
    (gen : k.path ≠ .outOfTable → Fits ⟨k.state, n⟩ ⟨.read, k.state + k.slotOffset, 2⟩)
    (step : Registered.TraceEvent) (seen : step ∈ trace os.profile k)
    (access : e ∈ datums step) :
    match e.kind with
    | .read => Fits ⟨k.refWord, 8⟩ e ∨ Fits ⟨k.state, n⟩ e ∨ Fits ⟨k.stack, os.profile.stack⟩ e
    | .write => Fits ⟨k.output, 8⟩ e
    | .fetch => False := by
  have out : Fits ⟨k.output, 8⟩ ⟨.write, k.output, 8⟩ := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have ref : Fits ⟨k.refWord, 8⟩ ⟨.read, k.refWord, 8⟩ := ⟨Nat.le_refl _, Nat.le_refl _⟩
  cases os <;> cases h : k.path <;>
    simp [trace, x86, OS.profile, h, List.mem_cons] at seen <;>
    simp [h] at used gen <;>
    (iterate 22
      all_goals
        first
        | subst step
        | (rcases seen with rfl | seen)
        | skip) <;>
    simp [datums] at access <;> subst e <;>
    first
    | exact out
    | exact Or.inl ref
    | exact Or.inr (Or.inl refIndex)
    | exact Or.inr (Or.inl refGen)
    | exact Or.inr (Or.inl ct)
    | exact Or.inr (Or.inl tb)
    | exact Or.inr (Or.inl used)
    | exact Or.inr (Or.inl gen)

private theorem bounded (os : OS) (load : Load os.profile) (s : State) (e : Entry os load s) :
    Registered.Footprint os.profile ((registered os).publicKey load s) (stateSize s) := by
  obtain ⟨layout, size⟩ := e.layout
  let k := (registered os).publicKey load s
  have valid : (Region.mk k.state (stateSize s)).Valid := by
    change (state s).toNat + stateSize s ≤ 2 ^ 64
    exact size ▸ layout.stateExtent
  have header : 944 ≤ stateSize s := size ▸ table_header_fits layout
  have refFits (off wid : Nat) (inside : off + wid ≤ 16) (pos : 0 < wid) :
      Fits ⟨k.state, stateSize s⟩ ⟨.read, k.state + k.refOffset + BitVec.ofNat 64 off, wid⟩ := by
    have extent : k.refOffset.toNat + 16 ≤ stateSize s := size ▸ layout.refInState
    rw [BitVec.add_assoc, ← (show BitVec.ofNat 64 k.refOffset.toNat = k.refOffset from BitVec.ofNat_toNat ..), ← BitVec.ofNat_add]
    exact offset_fits k.state (stateSize s) (k.refOffset.toNat + off) wid valid (by omega) pos
  have slotFits (pathValid : k.path ≠ .outOfTable) (off wid : Nat) (inside : off + wid ≤ 352) (pos : 0 < wid) :
      Fits ⟨k.state, stateSize s⟩ ⟨.read, k.state + k.slotOffset + BitVec.ofNat 64 off, wid⟩ := by
    have validIndex : (index s).toNat < (count s).toNat := by
      by_cases present : (index s).toNat < (count s).toNat
      · exact present
      · exfalso
        apply pathValid
        change (input s).path = .outOfTable
        unfold Input.path path
        change (if (index s).toNat < (count s).toNat then _ else _) = _
        simp [present]
    have extent : k.slotOffset.toNat + 352 ≤ stateSize s :=
      size ▸ (selected_fits layout (index s) validIndex).2.1
    rw [BitVec.add_assoc, ← (show BitVec.ofNat 64 k.slotOffset.toNat = k.slotOffset from BitVec.ofNat_toNat ..), ← BitVec.ofNat_add]
    exact offset_fits k.state (stateSize s) (k.slotOffset.toNat + off) wid valid (by omega) pos
  intro step mem
  constructor
  · intro event membership
    have extent : codeExtent os.profile = 84 := by cases os <;> rfl
    rw [extent]
    exact fetchBounded os k.entry step.1 e.codeExtent event membership
  · intro event access
    exact dataBounded os k _ event (refFits 4 4 (by decide) (by decide))
      (refFits 2 2 (by decide) (by decide))
      (offset_fits k.state (stateSize s) 936 8 valid header (by decide))
      (offset_fits k.state (stateSize s) 928 8 valid (by omega) (by decide))
      (fun h => slotFits h 4 4 (by decide) (by decide))
      (fun h => by simpa using slotFits h 0 2 (by decide) (by decide)) step mem access

private theorem baseline (os : OS) : Equal (registered os).Requirements := by
  apply equal_from_fetched (registered os) (replay os)
  · intro load s left right a b h₁ h₂
    exact unique h₁.2 h₂.2 (h₁.1.trans h₂.1.symm)
  · exact bounded os

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.RefStream.ARM64
