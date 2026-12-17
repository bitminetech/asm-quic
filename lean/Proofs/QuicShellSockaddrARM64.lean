import Proofs.QuicShellSockaddrARM64Memory

namespace Quic.ShellSockaddr.ARM64

open Arm64

set_option maxHeartbeats 350000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

private def atSite (base : Address) (i : Nat) := base + BitVec.ofNat 64 (4*i)

private theorem Fetched.append {p : Program} {s t u : State} {a b : List TraceEvent}
    (left : Fetched p s a t) (right : Fetched p t b u) : Fetched p s (a ++ b) u := by
  induction left with
  | done => exact right
  | next run fetch _ ih => exact .next run fetch (ih right)

private theorem frameFetch {os base family s m} (e : Entry os base family s)
    (f : Frame (buffers s) s.mem m) (i : Fin (words os).length) :
    (program os base).fetchMem m (atSite base i) = decode (words os)[i.val] := by
  obtain ⟨aligned, executable, word⟩ := e.image i
  have safe (p : Address) (within : Within (atSite base i) 4 p) :
      ¬ Writable (buffers s) p := by
    obtain ⟨j, hj, eq⟩ := within
    have code : Within base (4 * (words os).length) p := by
      refine ⟨4*i.val+j, by have hi := i.isLt; omega, eq.trans ?_⟩
      rw [atSite, BitVec.ofNat_add, BitVec.add_assoc]
    rintro (out | len)
    · exact e.extents.outputCode p out code
    · exact e.extents.lengthCode p len code
  change (atSite base i).toNat % 4 = 0 at aligned
  change s.mem.canExec (atSite base i) 4 = true at executable
  change s.mem.read32 (atSite base i) = _ at word
  have exec := (f.canExec (atSite base i) 4).trans executable
  have word' : m.read32 (atSite base i) = (words os)[i.val] := by
    have read := f.readSized (atSite base i) .W32 safe
    have eq := congrArg (fun v : BitVec 64 => v.setWidth 32) read
    simp [Memory.readSized, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
      show 32 ≤ 64 by decide] at eq
    exact eq.trans word
  have noHook : (program os base).externAt? (atSite base i) = none := rfl
  simp [Program.fetchMem, noHook, aligned, exec, word']

private theorem retired {os base family s t u i event stepIndex}
    (e : Entry os base family s) (f : Frame (buffers s) s.mem t.mem)
    (run : t.status = .Running) (pc : t.pc = atSite base stepIndex)
    (bound : stepIndex < (words os).length)
    (decoded : decode (words os)[stepIndex] = some i)
    (seen : observe t i = event) (eval : (program os base).evalInst i t = u) :
    Fetched (program os base) t [event] u := by
  have fetch : (program os base).fetchMem t.mem t.pc = some i := by
    rw [pc]
    exact (frameFetch e f ⟨stepIndex, bound⟩).trans decoded
  rw [← seen]
  have tail : Fetched (program os base) ((program os base).evalInst i t) [] u :=
    eval.symm ▸ .done u
  exact .next run fetch tail

private theorem inputSafe {os base family s} (e : Entry os base family s)
    (offset n : Nat) (fit : offset+n ≤ 32) (a : Address)
    (inside : Within ((buffers s).input + BitVec.ofNat 64 offset) n a) :
    ¬ Writable (buffers s) a := by
  obtain ⟨i, hi, rfl⟩ := inside
  have input := withinOffset (buffers s).input hi fit
  rintro (out | len)
  · exact e.extents.outputInput _ out input
  · exact e.extents.lengthInput _ len input

private def put (s : State) (r : BitVec 5) (v pc : Address) : State :=
  (s.writeReg64 (.gpr r) v).setPC pc

private def store (s : State) (m : Memory) (pc : Address) : State :=
  (s.setMem m).setPC pc

private theorem advance (base : Address) (i : Nat) : atSite base i + 4#64 = atSite base (i+1) := by
  unfold atSite
  rw [BitVec.add_assoc, show 4#64 = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]

private theorem evalLoad64 (p : Program) (s : State) (dst src : BitVec 5) (off : Address)
    (allow : s.mem.canRead (s.readReg64 (.gpr src) + off) 8 = true) :
    p.evalInst (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off)) s =
      put s dst (s.mem.read64 (s.readReg64 (.gpr src) + off)) (s.pc+4#64) := by
  change (if !(s.mem.canRead _ 8) then _ else _) = _
  rw [allow]
  rfl

private theorem evalLoad32 (p : Program) (s : State) (dst src : BitVec 5) (off : Address)
    (allow : s.mem.canRead (s.readReg64 (.gpr src) + off) 4 = true) :
    p.evalInst (.ldr .W32 .W32 false (.gpr dst) (.Offset (.gpr src) off)) s =
      put s dst ((s.mem.read32 (s.readReg64 (.gpr src) + off)).zeroExtend 64) (s.pc+4#64) := by
  change (if !(s.mem.canRead _ 4) then _ else _) = _
  rw [allow]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  let v := s.mem.read32 (s.readReg64 (.gpr src) + off)
  have ext : ((v.zeroExtend 64).truncate 32).zeroExtend 64 = v.zeroExtend 64 := by
    simp [BitVec.truncate, BitVec.zeroExtend]
  change put s dst (((v.zeroExtend 64).truncate 32).zeroExtend 64) (s.pc+4#64) = _
  rw [ext]

private theorem evalStore (p : Program) (s : State) (src : Reg) (ptr : BitVec 5)
    (off : Address) (size : MemWidth)
    (allow : s.mem.canWrite (s.readReg64 (.gpr ptr) + off) size.bytes = true) :
    p.evalInst (.str size src (.Offset (.gpr ptr) off)) s =
      store s (s.mem.writeSized size (s.readReg64 (.gpr ptr) + off) (s.readReg64 src)) (s.pc+4#64) := by
  change (if !(s.mem.canWrite _ size.bytes) then _ else _) = _
  rw [allow]
  rfl

private theorem evalClear (p : Program) (s : State) (off : Address)
    (first : s.mem.canWrite (s.readReg64 .x1 + off) 8 = true)
    (second : s.mem.canWrite (s.readReg64 .x1 + off + 8) 8 = true) :
    p.evalInst (.stp .W64 .xzr .xzr (.Offset .x1 off)) s =
      store s ((s.mem.write64 (s.readReg64 .x1 + off) 0).write64
        (s.readReg64 .x1 + off + 8) 0) (s.pc+4#64) := by
  change (if !(s.mem.canWrite _ 8 && s.mem.canWrite _ 8) then _ else _) = _
  have second' : s.mem.canWrite (s.readReg64 .x1 + off + 8#64) 8 = true := second
  simp only [first, List.isEmpty_nil, Bool.true_and]
  rw [second']
  rfl

private def writeEvent (base : Address) (i : Nat) (p : Address) (n : Nat) : TraceEvent :=
  (atSite base i, none, some (p, n))

private theorem clearAt {os base family s t stepIndex off}
    (e : Entry os base family s) (f : Frame (buffers s) s.mem t.mem)
    (run : t.status = .Running) (pc : t.pc = atSite base stepIndex)
    (dst : t.readReg64 .x1 = (buffers s).output) (fit : off+16 ≤ 32)
    (bound : stepIndex < (words os).length)
    (decoded : decode (words os)[stepIndex] =
      some (.stp .W64 .xzr .xzr (.Offset .x1 (BitVec.ofNat 64 off)))) :
    Fetched (program os base) t
      [writeEvent base stepIndex ((buffers s).output + BitVec.ofNat 64 off) 16]
      (store t ((t.mem.write64 ((buffers s).output+BitVec.ofNat 64 off) 0).write64
        ((buffers s).output+BitVec.ofNat 64 (off+8)) 0) (atSite base (stepIndex+1))) := by
  have addr : (buffers s).output + BitVec.ofNat 64 off + 8 =
      (buffers s).output + BitVec.ofNat 64 (off+8) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have perm1 : t.mem.canWrite (t.readReg64 .x1 + BitVec.ofNat 64 off) 8 = true := by
    rw [dst, f.canWrite]
    exact e.writeOutput off 8 (by omega)
  have perm2 : t.mem.canWrite (t.readReg64 .x1 + BitVec.ofNat 64 off + 8) 8 = true := by
    rw [dst, addr, f.canWrite]
    exact e.writeOutput (off+8) 8 (by omega)
  apply retired e f run pc bound decoded
  · simp [observe, writeEvent, pc, dst]
  · rw [evalClear _ _ _ perm1 perm2, dst, addr, pc, advance]

private def readEvent (base : Address) (i : Nat) (p : Address) (n : Nat) : TraceEvent :=
  (atSite base i, some (p, n), none)

private def pureEvent (base : Address) (i : Nat) : TraceEvent :=
  (atSite base i, none, none)

private theorem load64At {os base family s t site off dst}
    (e : Entry os base family s) (f : Frame (buffers s) s.mem t.mem)
    (run : t.status = .Running) (pc : t.pc = atSite base site)
    (src : t.readReg64 .x0 = (buffers s).input) (fit : off+8 ≤ 32)
    (bound : site < (words os).length)
    (decoded : decode (words os)[site] =
      some (.ldr .W64 .X64 false (.gpr dst) (.Offset .x0 (BitVec.ofNat 64 off)))) :
    Fetched (program os base) t
      [readEvent base site ((buffers s).input + BitVec.ofNat 64 off) 8]
      (put t dst (s.mem.read64 ((buffers s).input+BitVec.ofNat 64 off)) (atSite base (site+1))) := by
  let p := (buffers s).input + BitVec.ofNat 64 off
  have allowed : t.mem.canRead (t.readReg64 .x0 + BitVec.ofNat 64 off) 8 = true := by
    rw [src, f.canRead p 8 (inputSafe e off 8 fit)]
    exact e.readInput off 8 fit
  have same : t.mem.read64 p = s.mem.read64 p :=
    f.readSized p .X64 (inputSafe e off 8 fit)
  apply retired e f run pc bound decoded
  · simp [observe, readEvent, pc, src]
  · have ev := evalLoad64 (program os base) t dst 0 (BitVec.ofNat 64 off) allowed
    change (program os base).evalInst
      (.ldr .W64 .X64 false (.gpr dst) (.Offset .x0 (BitVec.ofNat 64 off))) t =
      put t dst (t.mem.read64 (t.readReg64 .x0 + BitVec.ofNat 64 off)) (t.pc+4#64) at ev
    rw [ev, pc, advance, src, same]

private theorem load32At {os base family s t site off dst}
    (e : Entry os base family s) (f : Frame (buffers s) s.mem t.mem)
    (run : t.status = .Running) (pc : t.pc = atSite base site)
    (src : t.readReg64 .x0 = (buffers s).input) (fit : off+4 ≤ 32)
    (bound : site < (words os).length)
    (decoded : decode (words os)[site] =
      some (.ldr .W32 .W32 false (.gpr dst) (.Offset .x0 (BitVec.ofNat 64 off)))) :
    Fetched (program os base) t
      [readEvent base site ((buffers s).input + BitVec.ofNat 64 off) 4]
      (put t dst ((s.mem.read32 ((buffers s).input+BitVec.ofNat 64 off)).zeroExtend 64) (atSite base (site+1))) := by
  let p := (buffers s).input + BitVec.ofNat 64 off
  have allowed : t.mem.canRead (t.readReg64 .x0 + BitVec.ofNat 64 off) 4 = true := by
    rw [src, f.canRead p 4 (inputSafe e off 4 fit)]
    exact e.readInput off 4 fit
  have same : (t.mem.read32 p).zeroExtend 64 = (s.mem.read32 p).zeroExtend 64 :=
    f.readSized p .W32 (inputSafe e off 4 fit)
  apply retired e f run pc bound decoded
  · simp [observe, readEvent, pc, src]
  · have ev := evalLoad32 (program os base) t dst 0 (BitVec.ofNat 64 off) allowed
    change (program os base).evalInst
      (.ldr .W32 .W32 false (.gpr dst) (.Offset .x0 (BitVec.ofNat 64 off))) t =
      put t dst ((t.mem.read32 (t.readReg64 .x0 + BitVec.ofNat 64 off)).zeroExtend 64) (t.pc+4#64) at ev
    rw [ev, pc, advance, src, same]

private theorem storeAt {os base family s t site off} {src : Reg} {ptr : BitVec 5} {size : MemWidth} {dest : Address}
    (e : Entry os base family s) (f : Frame (buffers s) s.mem t.mem)
    (run : t.status = .Running) (pc : t.pc = atSite base site)
    (ptrEq : t.readReg64 (.gpr ptr) = dest)
    (write : s.mem.canWrite (dest + BitVec.ofNat 64 off) size.bytes = true)
    (bound : site < (words os).length)
    (decoded : decode (words os)[site] =
      some (.str size src (.Offset (.gpr ptr) (BitVec.ofNat 64 off)))) :
    Fetched (program os base) t
      [writeEvent base site (dest + BitVec.ofNat 64 off) size.bytes]
      (store t (t.mem.writeSized size (dest+BitVec.ofNat 64 off) (t.readReg64 src))
        (atSite base (site+1))) := by
  have allowed : t.mem.canWrite (t.readReg64 (.gpr ptr) + BitVec.ofNat 64 off) size.bytes = true := by
    rw [ptrEq, f.canWrite]
    exact write
  apply retired e f run pc bound decoded
  · simp [observe, writeEvent, pc, ptrEq]
  · rw [evalStore _ _ _ _ _ _ allowed, ptrEq, pc, advance]

private theorem moveAt {os base family s t site} {width : RegWidth} {imm : BitVec 16}
    (e : Entry os base family s) (f : Frame (buffers s) s.mem t.mem)
    (run : t.status = .Running) (pc : t.pc = atSite base site)
    (bound : site < (words os).length)
    (decoded : decode (words os)[site] = some (.moveWide width .MOVZ (.gpr 4) imm 0)) :
    Fetched (program os base) t [pureEvent base site]
      (put t 4 (imm.zeroExtend 64) (atSite base (site+1))) := by
  apply retired e f run pc bound decoded
  · exact congrArg (fun p => (p, none, none)) pc
  · have eq : (program os base).evalInst (.moveWide width .MOVZ (.gpr 4) imm 0) t =
        put t 4 (imm.zeroExtend 64) (t.pc+4#64) := by
      change (t.writeReg width (.gpr 4) ((imm.zeroExtend 64) <<< (0 : Nat))).advancePC = _
      rw [BitVec.shiftLeft_zero]
      cases width
      · have ext : ((imm.zeroExtend 64).truncate 32).zeroExtend 64 = imm.zeroExtend 64 := by
          simp [BitVec.truncate, BitVec.zeroExtend]
        change put t 4 (((imm.zeroExtend 64).truncate 32).zeroExtend 64) (t.pc+4#64) = _
        rw [ext]
      · rfl
    rw [eq, pc, advance]

private def afterFirstClear (base : Address) (s : State) : State :=
  let p := (buffers s).output
  store s ((s.mem.write64 p 0).write64 (p+8) 0) (atSite base 1)

private def afterClear (base : Address) (s : State) : State :=
  let t := afterFirstClear base s
  let p := (buffers s).output
  store t ((t.mem.write64 (p+16) 0).write64 (p+24) 0) (atSite base 2)

private theorem frameClear (base : Address) (s : State) :
    Frame (buffers s) s.mem (afterClear base s).mem := by
  have f0 := Frame.refl (buffers s) s.mem
  have f1 : Frame (buffers s) s.mem (afterFirstClear base s).mem := by
    simpa [afterFirstClear, store, State.setPC, State.setMem] using
      ((f0.output 0 .X64 0 (by decide)).output 8 .X64 0 (by decide))
  have f2 := (f1.output 16 .X64 0 (by decide)).output 24 .X64 0 (by decide)
  change Frame (buffers s) s.mem (((afterFirstClear base s).mem.write64
    ((buffers s).output + BitVec.ofNat 64 16) 0).write64 ((buffers s).output + BitVec.ofNat 64 24) 0)
  exact f2

/-- Fetches both native pair stores and clears the 32-byte output before reading the input. -/
theorem fetched_clear {os base family s} (e : Entry os base family s) :
    Fetched (program os base) s
      [writeEvent base 0 (buffers s).output 16, writeEvent base 1 ((buffers s).output+16) 16]
      (afterClear base s) := by
  let t := afterFirstClear base s
  have f0 := Frame.refl (buffers s) s.mem
  have f1 : Frame (buffers s) s.mem t.mem := by
    simpa [t, afterFirstClear, store, State.setPC, State.setMem] using
      ((f0.output 0 .X64 0 (by decide)).output 8 .X64 0 (by decide))
  have start : s.pc = atSite base 0 := e.pc.trans (BitVec.add_zero _).symm
  have first : Fetched (program os base) s [writeEvent base 0 (buffers s).output 16] t := by
    simpa [afterFirstClear, t] using clearAt e f0 e.running start rfl (off := 0)
      (by decide) (by cases os <;> decide) (by cases os <;> apply (show decode 0xa9007c3f#32 = _ by decide +kernel))
  have second : Fetched (program os base) t [writeEvent base 1 ((buffers s).output+16) 16] (afterClear base s) :=
    clearAt e f1 e.running rfl rfl (off := 16)
      (by decide) (by cases os <;> decide) (by cases os <;> apply (show decode 0xa9017c3f#32 = _ by decide +kernel))
  exact first.append second

private def armRev (v : Address) : Address :=
  let input := (v.truncate 32).zeroExtend 64
  let value := ((rev16_64 input).truncate 32).zeroExtend 64
  (value.truncate 32).zeroExtend 64

private def armPort (s : State) : Address :=
  armRev ((portAt s.mem.read8 (buffers s).input).zeroExtend 64)

private def afterPortLoad (base : Address) (s : State) : State :=
  put (afterClear base s) 6 (s.mem.read64 ((buffers s).input+8)) (atSite base 3)

private def afterPortRev (base : Address) (s : State) : State :=
  put (afterPortLoad base s) 6 (armPort s) (atSite base 4)

private def afterPortStore (base : Address) (s : State) : State :=
  let t := afterPortRev base s
  store t (t.mem.writeSized .H16 ((buffers s).output+2) (armPort s)) (atSite base 5)

private def afterFamilyLoad (base : Address) (family : Family) (s : State) : State :=
  put (afterPortStore base s) 3 (BitVec.ofNat 64 family.portableCode) (atSite base 6)

private theorem evalRev16 (p : Program) (s : State) (port : BitVec 16)
    (input : s.readReg64 (.gpr 6) = port.zeroExtend 64) :
    p.evalInst (.dataProc1 .W32 .REV16 (.gpr 6) (.gpr 6)) s =
      put s 6 (armRev (port.zeroExtend 64)) (s.pc + 4#64) := by
  have mid : p.evalInst (.dataProc1 .W32 .REV16 (.gpr 6) (.gpr 6)) s =
      put s 6 (armRev (s.readReg64 (.gpr 6))) (s.pc + 4#64) := rfl
  rw [mid, input]

private theorem framePort (base : Address) (s : State) :
    Frame (buffers s) s.mem (afterPortStore base s).mem := by
  change Frame (buffers s) s.mem ((afterClear base s).mem.writeSized .H16
    ((buffers s).output+BitVec.ofNat 64 2) (armPort s))
  exact (frameClear base s).output 2 .H16 (armPort s) (by decide)

private theorem fetchedPort {os base family s} (e : Entry os base family s) :
    Fetched (program os base) (afterClear base s)
      [readEvent base 2 ((buffers s).input+8) 8, pureEvent base 3,
       writeEvent base 4 ((buffers s).output+2) 2, readEvent base 5 (buffers s).input 8]
      (afterFamilyLoad base family s) := by
  have ff := frameClear base s
  have ld : Fetched (program os base) (afterClear base s)
      [readEvent base 2 ((buffers s).input+8) 8] (afterPortLoad base s) :=
    load64At e ff e.running rfl rfl (by decide : 8+8 ≤ 32)
      (by cases os <;> decide) (by cases os <;> apply (show decode 0xf9400406#32 = _ by decide +kernel))
  have rev : Fetched (program os base) (afterPortLoad base s)
      [pureEvent base 3] (afterPortRev base s) := by
    apply retired (t := afterPortLoad base s) e ff e.running (show (afterPortLoad base s).pc = atSite base 3 from rfl)
      (by cases os <;> decide)
      (i := .dataProc1 .W32 .REV16 (.gpr 6) (.gpr 6))
      (by cases os <;> apply (show decode 0x5ac004c6#32 = _ by decide +kernel))
    · rfl
    · have input : (afterPortLoad base s).readReg64 (.gpr 6) =
        (portAt s.mem.read8 (buffers s).input).zeroExtend 64 := by
        change s.mem.read64 ((buffers s).input+8) = _
        exact e.port
      rw [evalRev16 _ _ _ input]
      change put (afterPortLoad base s) 6 (armPort s) (atSite base 3 + 4#64) = _
      rw [advance]
      rfl
  have st : Fetched (program os base) (afterPortRev base s)
      [writeEvent base 4 ((buffers s).output+2) 2] (afterPortStore base s) := by
    exact storeAt (t := afterPortRev base s) (site := 4) (off := 2) (size := .H16) (dest := (buffers s).output) e ff e.running rfl (ptr := 1) (src := .gpr 6) rfl
      (e.writeOutput 2 2 (by decide)) (by cases os <;> decide)
      (by cases os <;> apply (show decode 0x79000426#32 = _ by decide +kernel))
  have familyLoad := load64At e (framePort base s) e.running
    (show (afterPortStore base s).pc = atSite base 5 from rfl)
    (show (afterPortStore base s).readReg64 .x0 = (buffers s).input from rfl)
    (by decide : 0+8 ≤ 32) (by cases os <;> decide)
    (dst := 3) (by cases os <;> apply (show decode 0xf9400003#32 = _ by decide +kernel))
  have eq : (buffers s).input + BitVec.ofNat 64 0 = (buffers s).input := BitVec.add_zero _
  rw [eq, e.family] at familyLoad
  exact ld.append (rev.append (st.append familyLoad))

private def branchDelta : OS → Address
  | .macos => 44
  | _ => 36

private def branchSite : OS → Family → Nat
  | _, .ipv4 => 8
  | .macos, .ipv6 => 18
  | _, .ipv6 => 16

private def afterCompare (base : Address) (family : Family) (s : State) : State :=
  let t := afterFamilyLoad base family s
  (t.setPState (AddWithCarry64 (BitVec.ofNat 64 family.portableCode) (~~~(6#64)) true).2).setPC
    (atSite base 7)

private def afterBranch (os : OS) (base : Address) (family : Family) (s : State) : State :=
  (afterCompare base family s).setPC (atSite base (branchSite os family))

private theorem fetchedBranch {os base family s} (e : Entry os base family s) :
    Fetched (program os base) (afterFamilyLoad base family s)
      [pureEvent base 6, pureEvent base 7] (afterBranch os base family s) := by
  have ff := framePort base s
  have compare : Fetched (program os base) (afterFamilyLoad base family s)
      [pureEvent base 6] (afterCompare base family s) := by
    apply retired (t := afterFamilyLoad base family s) e ff e.running (stepIndex := 6) rfl
      (by cases os <;> decide)
      (i := .addSubImm .W64 .SUBS .xzr (.gpr 3) 6 false)
      (by cases os <;> apply (show decode 0xf100187f#32 = _ by decide +kernel))
    · rfl
    · change ((afterFamilyLoad base family s).setPState
          (AddWithCarry64 (BitVec.ofNat 64 family.portableCode) (~~~(6#64)) true).2).setPC
          (atSite base 6 + 4#64) = _
      rw [advance]
      rfl
  have branch : Fetched (program os base) (afterCompare base family s)
      [pureEvent base 7] (afterBranch os base family s) := by
    apply retired (t := afterCompare base family s) e ff e.running (stepIndex := 7) rfl
      (by cases os <;> decide) (i := .bCond .EQ (branchDelta os))
    · cases os
      · apply (show decode 0x54000120#32 = _ by decide +kernel)
      · apply (show decode 0x54000160#32 = _ by decide +kernel)
      · apply (show decode 0x54000120#32 = _ by decide +kernel)
    · rfl
    · cases family
      · change (afterCompare base .ipv4 s).setPC (atSite base 7 + 4#64) = _
        rw [advance]
        rfl
      · change (afterCompare base .ipv6 s).setPC (atSite base 7 + branchDelta os) = _
        have target : atSite base 7 + branchDelta os = atSite base (branchSite os .ipv6) := by
          unfold atSite
          rw [BitVec.add_assoc]
          congr 1
          cases os <;> decide
        rw [target]
        rfl
  exact compare.append branch

/-- Fetches the clear, port conversion, family load, and native-family branch. -/
theorem fetched_prefix {os base family s} (e : Entry os base family s) :
    Fetched (program os base) s
      [writeEvent base 0 (buffers s).output 16, writeEvent base 1 ((buffers s).output+16) 16,
       readEvent base 2 ((buffers s).input+8) 8, pureEvent base 3,
       writeEvent base 4 ((buffers s).output+2) 2, readEvent base 5 (buffers s).input 8,
       pureEvent base 6, pureEvent base 7] (afterBranch os base family s) :=
  (fetched_clear e).append ((fetchedPort e).append (fetchedBranch e))

private def headerEvent (base : Address) (site : Nat) (p : Address) (sz : MemWidth) : List TraceEvent :=
  [pureEvent base site, writeEvent base (site+1) p sz.bytes]

private def immediateStore (base : Address) (site : Nat) (t : State)
    (imm : BitVec 16) (p : Address) (sz : MemWidth) : State :=
  let u := put t 4 (imm.zeroExtend 64) (atSite base (site+1))
  store u (u.mem.writeSized sz p (imm.zeroExtend 64)) (atSite base (site+2))

private theorem immediateAt {os base family s t site}
    {width : RegWidth} {imm : BitVec 16} {ptr : BitVec 5} {dest : Address}
    {off : Nat} {sz : MemWidth}
    (e : Entry os base family s) (f : Frame (buffers s) s.mem t.mem)
    (run : t.status = .Running) (pc : t.pc = atSite base site)
    (addr : t.readReg64 (.gpr ptr) = dest) (notScratch : ptr ≠ 4)
    (allow : s.mem.canWrite (dest + BitVec.ofNat 64 off) sz.bytes = true)
    (bound1 : site < (words os).length) (bound2 : site+1 < (words os).length)
    (dec1 : decode (words os)[site] = some (.moveWide width .MOVZ (.gpr 4) imm 0))
    (dec2 : decode (words os)[site+1] =
      some (.str sz (.gpr 4) (.Offset (.gpr ptr) (BitVec.ofNat 64 off)))) :
    Fetched (program os base) t (headerEvent base site (dest + BitVec.ofNat 64 off) sz)
      (immediateStore base site t imm (dest + BitVec.ofNat 64 off) sz) := by
  let mid := put t 4 (imm.zeroExtend 64) (atSite base (site+1))
  have src : mid.readReg64 (.gpr ptr) = dest := by
    change (t.writeReg64 (.gpr 4) (imm.zeroExtend 64)).readReg64 (.gpr ptr) = _
    unfold State.readReg64 State.writeReg64 at *
    have different : ptr ≠ 4#5 := notScratch
    simp [RegFile.read, RegFile.write, different] at *
    exact addr
  have value : mid.readReg64 (.gpr 4) = imm.zeroExtend 64 := rfl
  have mv := moveAt e f run pc bound1 dec1
  have st := storeAt (t := mid) e f run (show mid.pc = atSite base (site+1) from rfl)
    src allow bound2 dec2
  rw [value] at st
  exact mv.append st

private def headerEnd (os : OS) (family : Family) : Nat :=
  branchSite os family + (if os = .macos then 4 else 2)

private def headerAddress (os : OS) (base : Address) (family : Family) (s : State) : State :=
  let t := afterBranch os base family s
  let site := branchSite os family
  let out := (buffers s).output
  if os = .macos then
    let u := immediateStore base site t (BitVec.ofNat 16 (nativeLength family)) out .B8
    immediateStore base (site+2) u (BitVec.ofNat 16 (nativeFamily os family)) (out+1) .B8
  else immediateStore base site t (BitVec.ofNat 16 (nativeFamily os family)) out .H16

private def traceHeader (os : OS) (base : Address) (family : Family) (s : State) : List TraceEvent :=
  let out := (buffers s).output
  let site := branchSite os family
  if os = .macos then
    headerEvent base site out .B8 ++ headerEvent base (site+2) (out+1) .B8
  else headerEvent base site out .H16

private theorem fetchedHeader {os base family s} (e : Entry os base family s) :
    Fetched (program os base) (afterBranch os base family s)
      (traceHeader os base family s) (headerAddress os base family s) := by
  let t := afterBranch os base family s
  let out := (buffers s).output
  let site := branchSite os family
  have ff : Frame (buffers s) s.mem t.mem := framePort base s
  by_cases mac : os = .macos
  · subst os
    let u := immediateStore base site t (BitVec.ofNat 16 (nativeLength family)) out .B8
    have step1 : Fetched (program .macos base) t (headerEvent base site out .B8) u := by
      simpa only [u, out, BitVec.add_zero] using
        immediateAt (t := t) (site := site) (width := .W32) (off := 0) (ptr := 1)
          (dest := out) (sz := .B8) (imm := BitVec.ofNat 16 (nativeLength family))
          e ff e.running rfl rfl (by decide) (e.writeOutput 0 1 (by decide))
          (by cases family <;> decide) (by cases family <;> decide)
          (by cases family
              · apply (show decode 0x52800204#32 = _ by decide +kernel)
              · apply (show decode 0x52800384#32 = _ by decide +kernel))
          (by cases family <;> apply (show decode 0x39000024#32 = _ by decide +kernel))
    have fr1 : Frame (buffers s) s.mem u.mem := by
      simpa only [BitVec.add_zero] using ff.output 0 .B8 ((BitVec.ofNat 16 (nativeLength family)).zeroExtend 64) (by decide)
    have step2 := immediateAt (t := u) (site := site+2) (width := .W32) (off := 1) (ptr := 1)
          (dest := out) (sz := .B8) (imm := BitVec.ofNat 16 (nativeFamily .macos family))
          e fr1 e.running rfl rfl (by decide) (e.writeOutput 1 1 (by decide))
          (by cases family <;> decide) (by cases family <;> decide)
          (by cases family
              · apply (show decode 0x52800044#32 = _ by decide +kernel)
              · apply (show decode 0x528003c4#32 = _ by decide +kernel))
          (by cases family <;> apply (show decode 0x39000424#32 = _ by decide +kernel))
    exact step1.append step2
  · have step1 : Fetched (program os base) t (headerEvent base site out .H16)
        (immediateStore base site t (BitVec.ofNat 16 (nativeFamily os family)) out .H16) := by
      simpa only [out, BitVec.add_zero] using
        immediateAt (t := t) (site := site) (width := .W32) (off := 0) (ptr := 1)
          (dest := out) (sz := .H16) (imm := BitVec.ofNat 16 (nativeFamily os family))
          e ff e.running rfl rfl (by decide) (e.writeOutput 0 2 (by decide))
          (by cases os <;> cases family <;> decide) (by cases os <;> cases family <;> decide)
          (by cases os
              · cases family
                · apply (show decode 0x52800044#32 = _ by decide +kernel)
                · apply (show decode 0x52800144#32 = _ by decide +kernel)
              · exact False.elim (mac rfl)
              · cases family
                · apply (show decode 0x52800044#32 = _ by decide +kernel)
                · apply (show decode 0x528002e4#32 = _ by decide +kernel))
          (by cases os
              · cases family <;> apply (show decode 0x79000024#32 = _ by decide +kernel)
              · exact False.elim (mac rfl)
              · cases family <;> apply (show decode 0x79000024#32 = _ by decide +kernel))
    simpa only [traceHeader, headerAddress, if_neg mac, t, out, site] using step1


private theorem frameHeader (os : OS) (base : Address) (family : Family) (s : State) :
    Frame (buffers s) s.mem (headerAddress os base family s).mem := by
  let t := afterBranch os base family s
  have fr : Frame (buffers s) s.mem t.mem := framePort base s
  by_cases mac : os = .macos
  · have r := (fr.output 0 .B8 ((BitVec.ofNat 16 (nativeLength family)).zeroExtend 64)
      (by decide)).output 1 .B8 ((BitVec.ofNat 16 (nativeFamily os family)).zeroExtend 64) (by decide)
    simpa only [headerAddress, if_pos mac, BitVec.add_zero] using r
  · have r := fr.output 0 .H16 ((BitVec.ofNat 16 (nativeFamily os family)).zeroExtend 64) (by decide)
    simpa only [headerAddress, if_neg mac, BitVec.add_zero] using r

private def tracePayload (os : OS) (base : Address) (family : Family) (s : State) : List TraceEvent :=
  let start := headerEnd os family
  let b := buffers s
  match family with
  | .ipv4 => [readEvent base start (b.input+16) 4, writeEvent base (start+1) (b.output+4) 4]
  | .ipv6 =>
    [readEvent base start (b.input+16) 8, readEvent base (start+1) (b.input+24) 8,
     writeEvent base (start+2) (b.output+8) 8, writeEvent base (start+3) (b.output+16) 8]

private def payloadEnd (os : OS) (family : Family) : Nat :=
  headerEnd os family + match family with | .ipv4 => 2 | .ipv6 => 4

private def payloadAddress (os : OS) (base : Address) (family : Family) (s : State) : State :=
  let t := headerAddress os base family s
  let start := headerEnd os family
  let b := buffers s
  match family with
  | .ipv4 =>
    let value := (s.mem.read32 (b.input+16)).zeroExtend 64
    let load := put t 4 value (atSite base (start+1))
    store load (load.mem.writeSized .W32 (b.output+4) value) (atSite base (start+2))
  | .ipv6 =>
    let low := s.mem.read64 (b.input+16)
    let high := s.mem.read64 (b.input+24)
    let loadLow := put t 4 low (atSite base (start+1))
    let loadHigh := put loadLow 5 high (atSite base (start+2))
    let storeLow := store loadHigh (loadHigh.mem.write64 (b.output+8) low) (atSite base (start+3))
    store storeLow (storeLow.mem.write64 (b.output+16) high) (atSite base (start+4))

private theorem fetchedPayload4 {os base s} (e : Entry os base .ipv4 s) :
    Fetched (program os base) (headerAddress os base .ipv4 s)
      (tracePayload os base .ipv4 s) (payloadAddress os base .ipv4 s) := by
  let t := headerAddress os base .ipv4 s
  let site := headerEnd os .ipv4
  let b := buffers s
  let value := (s.mem.read32 (b.input+16)).zeroExtend 64
  let u := put t 4 value (atSite base (site+1))
  have fr : Frame b s.mem t.mem := frameHeader os base .ipv4 s
  have run : t.status = .Running := by cases os <;> exact e.running
  have pc : t.pc = atSite base site := by cases os <;> rfl
  have i : t.readReg64 .x0 = b.input := by cases os <;> rfl
  have o : u.readReg64 (.gpr 1) = b.output := by cases os <;> rfl
  have v : u.readReg64 (.gpr 4) = value := rfl
  have ld : Fetched (program os base) t [readEvent base site (b.input+16) 4] u :=
    load32At e fr run pc i (by decide : 16+4 ≤ 32) (by cases os <;> decide)
      (by cases os <;> apply (show decode 0xb9401004#32 = _ by decide +kernel))
  have st := storeAt (t := u) (site := site+1) (size := .W32) (src := .gpr 4)
    e fr run rfl o (e.writeOutput 4 4 (by decide)) (by cases os <;> decide)
    (by cases os <;> apply (show decode 0xb9000424#32 = _ by decide +kernel))
  rw [v] at st
  exact ld.append st

private theorem fetchedPayload6 {os base s} (e : Entry os base .ipv6 s) :
    Fetched (program os base) (headerAddress os base .ipv6 s)
      (tracePayload os base .ipv6 s) (payloadAddress os base .ipv6 s) := by
  let t := headerAddress os base .ipv6 s
  let site := headerEnd os .ipv6
  let b := buffers s
  let low := s.mem.read64 (b.input+16)
  let high := s.mem.read64 (b.input+24)
  let u := put t 4 low (atSite base (site+1))
  let v := put u 5 high (atSite base (site+2))
  let w := store v (v.mem.write64 (b.output+8) low) (atSite base (site+3))
  have fr : Frame b s.mem t.mem := frameHeader os base .ipv6 s
  have run : t.status = .Running := by cases os <;> exact e.running
  have pc : t.pc = atSite base site := by cases os <;> rfl
  have i1 : t.readReg64 .x0 = b.input := by cases os <;> rfl
  have i2 : u.readReg64 .x0 = b.input := by cases os <;> rfl
  have o1 : v.readReg64 (.gpr 1) = b.output := by cases os <;> rfl
  have o2 : w.readReg64 (.gpr 1) = b.output := by cases os <;> rfl
  have val1 : v.readReg64 (.gpr 4) = low := rfl
  have val2 : w.readReg64 (.gpr 5) = high := rfl
  have ld1 : Fetched (program os base) t [readEvent base site (b.input+16) 8] u :=
    load64At e fr run pc i1 (by decide : 16+8 ≤ 32) (by cases os <;> decide)
      (by cases os <;> apply (show decode 0xf9400804#32 = _ by decide +kernel))
  have ld2 : Fetched (program os base) u [readEvent base (site+1) (b.input+24) 8] v :=
    load64At (t := u) e fr run rfl i2 (by decide : 24+8 ≤ 32) (by cases os <;> decide)
      (by cases os <;> apply (show decode 0xf9400c05#32 = _ by decide +kernel))
  have raw := storeAt (t := v) (site := site+2) (size := .X64) (src := .gpr 4)
    e fr run rfl o1 (e.writeOutput 8 8 (by decide)) (by cases os <;> decide)
    (by cases os <;> apply (show decode 0xf9000424#32 = _ by decide +kernel))
  rw [val1] at raw
  have st1 : Fetched (program os base) v [writeEvent base (site+2) (b.output+8) 8] w := raw
  have fr1 : Frame b s.mem w.mem := fr.output 8 .X64 low (by decide)
  have st2 := storeAt (t := w) (site := site+3) (size := .X64) (src := .gpr 5)
    e fr1 run rfl o2 (e.writeOutput 16 8 (by decide)) (by cases os <;> decide)
    (by cases os <;> apply (show decode 0xf9000825#32 = _ by decide +kernel))
  rw [val2] at st2
  exact ld1.append (ld2.append (st1.append st2))

private theorem framePayload (os : OS) (base : Address) (family : Family) (s : State) :
    Frame (buffers s) s.mem (payloadAddress os base family s).mem := by
  let t := headerAddress os base family s
  let b := buffers s
  have fr : Frame b s.mem t.mem := frameHeader os base family s
  cases family
  · exact fr.output 4 .W32 ((s.mem.read32 (b.input+16)).zeroExtend 64) (by decide)
  · exact (fr.output 8 .X64 (s.mem.read64 (b.input+16)) (by decide)).output 16 .X64
      (s.mem.read64 (b.input+24)) (by decide)

private def traceFinish (os : OS) (base : Address) (family : Family) (s : State) : List TraceEvent :=
  let site := payloadEnd os family
  headerEvent base site (buffers s).length .X64 ++ [pureEvent base (site+2), pureEvent base (site+3)]

private def storedLength (os : OS) (base : Address) (family : Family) (s : State) : State :=
  immediateStore base (payloadEnd os family) (payloadAddress os base family s)
    (BitVec.ofNat 16 (nativeLength family)) (buffers s).length .X64

private def returned (os : OS) (base : Address) (family : Family) (s : State) : State :=
  put (storedLength os base family s) 0 0 (s.readReg64 .lr)

private theorem finish {os base family s} (e : Entry os base family s) :
    Fetched (program os base) (payloadAddress os base family s)
      (traceFinish os base family s) (returned os base family s) := by
  let t := payloadAddress os base family s
  let site := payloadEnd os family
  let b := buffers s
  let u := storedLength os base family s
  let v := put u 0 0 (atSite base (site+3))
  have fr : Frame b s.mem t.mem := framePayload os base family s
  have run : t.status = .Running := by cases os <;> cases family <;> exact e.running
  have pc : t.pc = atSite base site := by cases os <;> cases family <;> rfl
  have dst : t.readReg64 (.gpr 2) = b.length := by cases os <;> cases family <;> rfl
  have wr : Fetched (program os base) t (headerEvent base site b.length .X64) u := by
    have allowed : s.mem.canWrite (b.length + BitVec.ofNat 64 0) 8 = true := by
      rw [BitVec.add_zero]
      exact e.writeLength
    have write := immediateAt (t := t) (site := site) (width := .W64) (off := 0) (ptr := 2)
      (dest := b.length) (sz := .X64) (imm := BitVec.ofNat 16 (nativeLength family))
      e fr run pc dst (by decide) allowed
      (by cases os <;> cases family <;> decide) (by cases os <;> cases family <;> decide)
      (by cases os <;> cases family
          all_goals first
            | apply (show decode 0xd2800204#32 = _ by decide +kernel)
            | apply (show decode 0xd2800384#32 = _ by decide +kernel))
      (by cases os <;> cases family <;> apply (show decode 0xf9000044#32 = _ by decide +kernel))
    simpa only [u, storedLength, t, site, b, BitVec.add_zero] using write
  have ff : Frame b s.mem u.mem := fr.length ((BitVec.ofNat 16 (nativeLength family)).zeroExtend 64)
  have zero : Fetched (program os base) u [pureEvent base (site+2)] v := by
    apply retired (t := u) e ff run (stepIndex := site+2) rfl
      (by cases os <;> cases family <;> decide)
      (i := .logicalShift .W64 .ORR (.gpr 0) .xzr .xzr .LSL 0)
      (by cases os <;> cases family <;> apply (show decode 0xaa1f03e0#32 = _ by decide +kernel))
    · rfl
    · have cleared : (program os base).evalInst
          (.logicalShift .W64 .ORR (.gpr 0) .xzr .xzr .LSL 0) u =
          put u 0 0 (u.pc+4#64) := by
        simp [Program.evalInst, execInstWithSvc, execLogicalShift, shiftVal, shift64, evalLogical,
          State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setPC, put]
      rw [cleared]
      change put u 0 0 (atSite base (site+2)+4#64) = v
      rw [advance]
  have stop : Fetched (program os base) v [pureEvent base (site+3)] (returned os base family s) := by
    apply retired (t := v) e ff run (stepIndex := site+3) rfl
      (by cases os <;> cases family <;> decide) (i := .ret .lr)
      (by cases os <;> cases family <;> apply (show decode 0xd65f03c0#32 = _ by decide +kernel))
    · rfl
    · have lr : v.readReg64 .lr = s.readReg64 .lr := by cases os <;> cases family <;> rfl
      change v.setPC (v.readReg64 .lr) = _
      rw [lr]
      rfl
  exact wr.append (zero.append stop)

private theorem normal {os base family s} (e : Entry os base family s) :
    NormalReturn s (returned os base family s) := by
  constructor
  · rfl
  constructor
  · cases os <;> cases family <;> rfl
  constructor
  · cases os <;> cases family <;> exact e.running
  constructor
  · rfl
  constructor
  · intro r a b c d f
    have a' : r ≠ 0#5 := a
    have b' : r ≠ 3#5 := b
    have c' : r ≠ 4#5 := c
    have d' : r ≠ 5#5 := d
    have f' : r ≠ 6#5 := f
    cases os <;> cases family <;>
      simp [returned, storedLength, immediateStore, payloadAddress, headerAddress,
        afterBranch, afterCompare, afterFamilyLoad, afterPortStore, afterPortRev,
        afterPortLoad, afterClear, afterFirstClear, store, put, State.setPState, State.setPC,
        State.setMem, State.writeReg64, RegFile.write, RegFile.read, a', b', c', d', f']
  · cases os <;> cases family <;> rfl

private theorem fetchedReturn {os base family s} (e : Entry os base family s) :
    Fetched (program os base) s (expectedTrace os base family (buffers s))
      (returned os base family s) := by
  have dataPath : Fetched (program os base) (headerAddress os base family s)
      (tracePayload os base family s) (payloadAddress os base family s) := by
    cases family
    · exact fetchedPayload4 e
    · exact fetchedPayload6 e
  have path := (fetched_prefix e).append ((fetchedHeader e).append (dataPath.append (finish e)))
  cases os <;> cases family <;> exact path

private def clearBytes (m : Memory) (p : Address) : Memory :=
  (((m.write64 p 0).write64 (p+8#64) 0).write64 (p+16#64) 0).write64 (p+24#64) 0

private def addressMemory (os : OS) (family : Family) (s : State) : Memory :=
  let b := buffers s
  let clear := clearBytes s.mem b.output
  let port := clear.write16 (b.output+2#64) ((armPort s).truncate 16)
  let header :=
    if os = .macos then
      (port.write8 b.output (BitVec.ofNat 8 (nativeLength family))).write8
        (b.output+1#64) (BitVec.ofNat 8 (nativeFamily os family))
    else port.write16 b.output (BitVec.ofNat 16 (nativeFamily os family))
  match family with
  | .ipv4 => header.write32 (b.output+4#64) (s.mem.read32 (b.input+16#64))
  | .ipv6 => (header.write64 (b.output+8#64) (s.mem.read64 (b.input+16#64))).write64
      (b.output+16#64) (s.mem.read64 (b.input+24#64))

private theorem memoryEq (os : OS) (base : Address) (family : Family) (s : State) :
    (returned os base family s).mem =
      (addressMemory os family s).write64 (buffers s).length (BitVec.ofNat 64 (nativeLength family)) := by
  have ext (v : BitVec 32) : (v.zeroExtend 64).truncate 32 = v := by
    simp [BitVec.truncate, BitVec.zeroExtend]
  cases os <;> cases family <;>
    simp only [returned, storedLength, immediateStore, payloadAddress, headerAddress, afterBranch,
      afterCompare, afterFamilyLoad, afterPortStore, afterPortRev, afterPortLoad, afterClear,
      afterFirstClear, store, put, State.setPC, State.setMem, State.writeReg64, State.setPState,
      addressMemory, clearBytes, Memory.writeSized, nativeLength, nativeFamily, ext,
      if_pos rfl, if_true, if_neg (by decide : OS.linux ≠ .macos), if_neg (by decide : OS.windows ≠ .macos)] <;>
    rfl

private theorem read8_write8 (m : Memory) (a b : Address) (v : BitVec 8) :
    (m.write8 a v).read8 b = if b = a then v else m.read8 b := by
  unfold Memory.read8 Memory.write8
  by_cases h : b = a <;> simp [h]

private theorem offset_eq (base offset other : Address) :
    (base + offset = base + other) ↔ offset = other :=
  BitVec.add_right_inj base

private theorem offset_base (base off : Address) : (base + off = base) ↔ off = 0#64 := by
  have same := offset_eq base off (0#64)
  rwa [BitVec.add_zero] at same

private theorem portSwap (high low : BitVec 8) :
    (armRev ((high ++ low).zeroExtend 64)).truncate 16 = low ++ high := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  have h64 : i < 64 := by omega
  have h32 : i < 32 := by omega
  simp only [armRev, rev16_64, BitVec.getLsbD_append, BitVec.truncate, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', h, h32, h64, decide_true,
    Bool.true_and, Nat.reduceAdd]
  repeat rw [← BitVec.getLsbD_eq_getElem]
  repeat rw [BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
      h8, h64, h32, h, show 8+i < 16 by omega, show 8+i < 32 by omega,
      show 8+i < 64 by omega, show ¬ 8+i < 8 by omega]
    rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append]
    simp [show ¬8+i < 8 by omega, h8, show 8+i < 16 by omega]
  · simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
      h8, h64, h32, h, show i-8 < 64 by omega, show i-8 < 32 by omega,
      show i-8 < 16 by omega, show i-8 < 8 by omega]
    rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append]
    simp [show i-8 < 8 by omega]

private theorem ethPort (high low : BitVec 8) :
    (EthLib.Base.ByteOrder.toBE 2 (high ++ low).toNat).toArray.toList =
      [UInt8.ofBitVec high, UInt8.ofBitVec low] := by
  have pack : (high ++ low).toNat = high.toNat * 256 + low.toNat := by
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low.isLt]
    simp [Nat.shiftLeft_eq]
  have hi := high.isLt
  have lo := low.isLt
  simp [EthLib.Base.ByteOrder.toBE, EthLib.Base.ByteOrder.toBE.go]
  constructor <;> apply UInt8.toNat_inj.mp <;> simp [pack] <;> omega

private theorem headerList (os : OS) (family : Family) :
    nativeHeader os family =
      (if os = .macos then [UInt8.ofNat (nativeLength family), UInt8.ofNat (nativeFamily os family)]
      else [UInt8.ofNat (nativeFamily os family), 0]) := by
  cases os <;> cases family <;> rfl

private theorem ipList (s : State) :
    (ipAt s.mem.read8 (buffers s).input).toArray.toList =
      let byte (i : Nat) := UInt8.ofBitVec (s.mem.read8 ((buffers s).input + 16 + BitVec.ofNat 64 i))
      [byte 0, byte 1, byte 2, byte 3, byte 4, byte 5, byte 6, byte 7,
       byte 8, byte 9, byte 10, byte 11, byte 12, byte 13, byte 14, byte 15] := by rfl


private theorem write64Away (m : Memory) (base p value : Address) (outside : ¬Within base 8 p) :
    (m.write64 base value).read8 p = m.read8 p := by
  have diff (i : Nat) (bound : i < 8) : p ≠ base + BitVec.ofNat 64 i :=
    fun same => outside ⟨i, bound, same⟩
  have baseDiff : p ≠ base := by simpa using diff 0 (by decide)
  simp only [Memory.write64, read8_write8, BitVec.add_zero, baseDiff, diff 1 (by decide), diff 2 (by decide),
    diff 3 (by decide), diff 4 (by decide), diff 5 (by decide), diff 6 (by decide), diff 7 (by decide),
    if_false]

set_option maxHeartbeats 8000000 in
private theorem addressByte {os base family s} (e : Entry os base family s) (i : Fin 32) :
    (returned os base family s).mem.read8 ((buffers s).output + BitVec.ofNat 64 i.val) =
      ((expectedBytes os family (buffers s) s.mem.read8)[i.val]?.getD 0).toBitVec := by
  rw [memoryEq]
  rw [write64Away _ _ _ _ (e.extents.outputLength _ ⟨i.val, i.isLt, rfl⟩)]
  cases i with
  | mk byte hi =>
    change _ = ((expectedBytes os family (buffers s) s.mem.read8)[byte]?.getD 0).toBitVec
    have range : byte = 0 ∨ byte = 1 ∨ byte = 2 ∨ byte = 3 ∨ byte = 4 ∨ byte = 5 ∨
        byte = 6 ∨ byte = 7 ∨ byte = 8 ∨ byte = 9 ∨ byte = 10 ∨ byte = 11 ∨
        byte = 12 ∨ byte = 13 ∨ byte = 14 ∨ byte = 15 ∨ byte = 16 ∨ byte = 17 ∨
        byte = 18 ∨ byte = 19 ∨ byte = 20 ∨ byte = 21 ∨ byte = 22 ∨ byte = 23 ∨
        byte = 24 ∨ byte = 25 ∨ byte = 26 ∨ byte = 27 ∨ byte = 28 ∨ byte = 29 ∨
        byte = 30 ∨ byte = 31 := by omega
    cases os <;> cases family <;>
      rcases range with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp (disch := decide) only [addressMemory, clearBytes, expectedBytes, nativeAddress,
        headerList, ipList, armPort, portAt, portSwap, ethPort, nativeLength, nativeFamily,
        List.cons_append, List.nil_append, List.take, List.replicate, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, UInt8.toBitVec_ofBitVec,
        Memory.write64, Memory.write32, Memory.write16, read8_write8, BitVec.add_assoc, offset_eq, offset_base,
        if_pos, if_neg]
    all_goals
      try simp (disch := decide) only [Memory.read32, Memory.read64,
        BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left,
        BitVec.extractLsb'_append_eq_of_le, Nat.reduceSub, BitVec.add_assoc, BitVec.add_zero]
    all_goals
      first
      | decide +kernel
      | apply congrArg s.mem.read8
        apply congrArg (fun p => (buffers s).input + p)
        decide

private theorem lengthByte (os : OS) (base : Address) (family : Family) (s : State) (i : Fin 8) :
    (returned os base family s).mem.read8 ((buffers s).length + BitVec.ofNat 64 i.val) =
      (lengthOutput family)[i].toBitVec := by
  rw [memoryEq]
  cases i with
  | mk byte hi =>
    have range : byte = 0 ∨ byte = 1 ∨ byte = 2 ∨ byte = 3 ∨ byte = 4 ∨ byte = 5 ∨
        byte = 6 ∨ byte = 7 := by omega
    cases family <;> rcases range with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [Memory.write64, read8_write8, offset_eq, if_pos, if_neg, nativeLength] <;>
      rfl

private theorem byteResult {os base family s} (e : Entry os base family s) :
    ByteResult os family (buffers s) s.mem.read8 (returned os base family s).mem.read8 := by
  refine ⟨addressByte e, lengthByte os base family s, ?_⟩
  intro p nonOutput nonLength
  have fr : Frame (buffers s) s.mem (returned os base family s).mem :=
    (framePayload os base family s).length ((BitVec.ofNat 16 (nativeLength family)).zeroExtend 64)
  unfold Memory.read8
  rw [fr.outside p (fun writes => writes.elim nonOutput nonLength)]

theorem verifiedWithFrame {os base family s} (entry : Entry os base family s) :
    ∃ t, Fetched (program os base) s (expectedTrace os base family (buffers s)) t ∧
      NormalReturn s t ∧ Frame (buffers s) s.mem t.mem :=
  ⟨returned os base family s, fetchedReturn entry, normal entry,
    (framePayload os base family s).length ((BitVec.ofNat 16 (nativeLength family)).zeroExtend 64)⟩

/-- Kernel-checked fetched execution and the platform-native output contract. -/
theorem verified : Expected := by
  intro os base family s entry
  exact ⟨returned os base family s, fetchedReturn entry, byteResult entry, normal entry⟩

end Quic.ShellSockaddr.ARM64

#print axioms Quic.ShellSockaddr.ARM64.verified
