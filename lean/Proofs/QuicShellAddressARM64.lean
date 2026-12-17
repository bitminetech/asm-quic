import Proofs.QuicHeapAllocARM64Memory
import Proofs.QuicShellAddressPort
import Proofs.QuicShellAddressARM64Memory

namespace Quic.ShellAddress.ARM64

open Arm64 hiding TraceEvent
open Quic.ShellSockaddr hiding Buffers EntryBuffers ByteResult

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
    exact fun out => e.extents.outputCode p out code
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
    (offset n : Nat) (fit : offset+n ≤ nativeLength family) (a : Address)
    (inside : Within ((buffers s).input + BitVec.ofNat 64 offset) n a) :
    ¬ Writable (buffers s) a := by
  obtain ⟨i, hi, rfl⟩ := inside
  have input := withinOffset (buffers s).input hi fit
  exact fun out => e.extents.outputInput _ out input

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
    (src : t.readReg64 .x0 = (buffers s).input) (fit : off+8 ≤ nativeLength family)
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
    (src : t.readReg64 .x0 = (buffers s).input) (fit : off+4 ≤ nativeLength family)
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
    (decoded : decode (words os)[site] = some (.moveWide width .MOVZ (.gpr 3) imm 0)) :
    Fetched (program os base) t [pureEvent base site]
      (put t 3 (imm.zeroExtend 64) (atSite base (site+1))) := by
  apply retired e f run pc bound decoded
  · exact congrArg (fun p => (p, none, none)) pc
  · have eq : (program os base).evalInst (.moveWide width .MOVZ (.gpr 3) imm 0) t =
        put t 3 (imm.zeroExtend 64) (t.pc+4#64) := by
      change (t.writeReg width (.gpr 3) ((imm.zeroExtend 64) <<< (0 : Nat))).advancePC = _
      rw [BitVec.shiftLeft_zero]
      cases width
      · have ext : ((imm.zeroExtend 64).truncate 32).zeroExtend 64 = imm.zeroExtend 64 := by
          simp [BitVec.truncate, BitVec.zeroExtend]
        change put t 3 (((imm.zeroExtend 64).truncate 32).zeroExtend 64) (t.pc+4#64) = _
        rw [ext]
      · rfl
    rw [eq, pc, advance]


private def armRev (v : Address) : Address :=
  let input := (v.truncate 32).zeroExtend 64
  let value := ((rev16_64 input).truncate 32).zeroExtend 64
  (value.truncate 32).zeroExtend 64


private def afterClear (base : Address) (s : State) : State :=
  store s ((s.mem.write64 ((buffers s).output+16) 0).write64
    ((buffers s).output+24) 0) (atSite base 1)

private theorem frameClear (base : Address) (s : State) :
    Frame (buffers s) s.mem (afterClear base s).mem :=
  ((Frame.refl _ _).output 16 .X64 0 (by decide)).output 24 .X64 0 (by decide)

private def armPort (s : State) : Address :=
  armRev ((s.mem.read16 ((buffers s).input+2)).zeroExtend 64)

private def afterPortLoad (base : Address) (s : State) : State :=
  put (afterClear base s) 2 ((s.mem.read16 ((buffers s).input+2)).zeroExtend 64) (atSite base 2)

private def afterPortRev (base : Address) (s : State) : State :=
  put (afterPortLoad base s) 2 (armPort s) (atSite base 3)

private def afterPortStore (base : Address) (s : State) : State :=
  let t := afterPortRev base s
  store t (t.mem.write64 ((buffers s).output+8) (armPort s)) (atSite base 4)

private def afterFamilyLoad (os : OS) (base : Address) (family : Family) (s : State) : State :=
  put (afterPortStore base s) 3 (BitVec.ofNat 64 (nativeFamily os family)) (atSite base 5)

private def afterCompare (os : OS) (base : Address) (family : Family) (s : State) : State :=
  let t := afterFamilyLoad os base family s
  let v := BitVec.ofNat 32 (nativeFamily os family)
  let ipv6 := BitVec.ofNat 32 (nativeFamily os .ipv6)
  (t.setPState (AddWithCarry32 v (~~~ipv6) true).2).setPC (atSite base 6)

private def branchSite : Family → Nat
  | .ipv4 => 7
  | .ipv6 => 13

private def afterBranch (os : OS) (base : Address) (family : Family) (s : State) : State :=
  (afterCompare os base family s).setPC (atSite base (branchSite family))

private theorem framePort (base : Address) (s : State) :
    Frame (buffers s) s.mem (afterPortStore base s).mem :=
  (frameClear base s).output 8 .X64 (armPort s) (by decide)

private theorem smallLoad {os base family s t site off dst} {sz : MemWidth}
    (e : Entry os base family s) (f : Frame (buffers s) s.mem t.mem)
    (run : t.status = .Running) (pc : t.pc = atSite base site)
    (src : t.readReg64 .x0 = (buffers s).input) (fit : off+sz.bytes ≤ nativeLength family)
    (small : sz = .H16 ∨ sz = .B8)
    (bound : site < (words os).length)
    (decoded : decode (words os)[site] =
      some (.ldr .W32 sz false (.gpr dst) (.Offset .x0 (BitVec.ofNat 64 off)))) :
    Fetched (program os base) t
      [readEvent base site ((buffers s).input + BitVec.ofNat 64 off) sz.bytes]
      (put t dst (s.mem.readSized sz false ((buffers s).input+BitVec.ofNat 64 off))
        (atSite base (site+1))) := by
  let p := (buffers s).input + BitVec.ofNat 64 off
  have allowed : t.mem.canRead (t.readReg64 .x0 + BitVec.ofNat 64 off) sz.bytes = true := by
    rw [src, f.canRead p sz.bytes (inputSafe e off sz.bytes fit)]
    exact e.readInput off sz.bytes fit
  have same := f.readSized p sz (inputSafe e off sz.bytes fit)
  apply retired e f run pc bound decoded
  · simp [observe, readEvent, pc, src]
  · change (if !(t.mem.canRead _ sz.bytes) then _ else _) = _
    rw [allowed]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    let value := t.mem.readSized sz false (t.readReg64 .x0 + BitVec.ofNat 64 off)
    have ext : (value.truncate 32).zeroExtend 64 = value := by
      rcases small with rfl | rfl <;> simp [value, Memory.readSized, BitVec.truncate,
        BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]
    change put t dst ((value.truncate 32).zeroExtend 64) (t.pc+4#64) = _
    rw [ext,pc,advance]
    unfold value
    rw [src,same]

private def prefixTrace (os : OS) (base : Address) (b : Buffers) : List TraceEvent :=
  [writeEvent base 0 (b.output+16) 16, readEvent base 1 (b.input+2) 2, pureEvent base 2,
   writeEvent base 3 (b.output+8) 8, readEvent base 4 (b.input+BitVec.ofNat 64 (familyOffset os))
    (familyWidth os), pureEvent base 5, pureEvent base 6]

private theorem fetchedPrefix {os base family s} (e : Entry os base family s) :
    Fetched (program os base) s (prefixTrace os base (buffers s)) (afterBranch os base family s) := by
  have clear : Fetched (program os base) s [writeEvent base 0 ((buffers s).output+16) 16]
      (afterClear base s) := clearAt e (Frame.refl _ _) e.running (stepIndex := 0)
    (e.pc.trans (BitVec.add_zero _).symm) rfl (off := 16)
    (by decide) (by cases os <;> decide) (by cases os <;> first | apply (show decode 0xa9017c3f#32 = _ by decide +kernel))
  have f := frameClear base s
  have ld : Fetched (program os base) (afterClear base s)
      [readEvent base 1 ((buffers s).input+2) 2] (afterPortLoad base s) :=
    smallLoad (t := afterClear base s) (off := 2) (dst := 2) (sz := .H16) (site := 1)
      e f e.running rfl rfl (by cases family <;> decide) (Or.inl rfl)
      (by cases os <;> decide) (by cases os <;> first | apply (show decode 0x79400402#32 = _ by decide +kernel))
  have rev : Fetched (program os base) (afterPortLoad base s) [pureEvent base 2]
      (afterPortRev base s) := by
    apply retired (t := afterPortLoad base s) (stepIndex := 2) e f e.running rfl
      (by cases os <;> decide) (i := .dataProc1 .W32 .REV16 (.gpr 2) (.gpr 2))
      (by cases os <;> first | apply (show decode 0x5ac00442#32 = _ by decide +kernel))
    · rfl
    · change put (afterPortLoad base s) 2 (armPort s) (atSite base 2 + 4#64) = _
      rw [advance]
      rfl
  have st : Fetched (program os base) (afterPortRev base s)
      [writeEvent base 3 ((buffers s).output+8) 8] (afterPortStore base s) :=
    storeAt (t := afterPortRev base s) (site := 3) (off := 8) (size := .X64)
      (dest := (buffers s).output) e f e.running rfl (ptr := 1) (src := .gpr 2) rfl
      (e.writeOutput 8 8 (by decide)) (by cases os <;> decide) (by cases os <;> first | apply (show decode 0xf9000422#32 = _ by decide +kernel))
  have ff := framePort base s
  let size : MemWidth := if os = .macos then .B8 else .H16
  have field := smallLoad (t := afterPortStore base s) (off := familyOffset os) (dst := 3)
    (sz := size) (site := 4) e ff e.running rfl rfl
    (by cases os <;> cases family <;> decide) (by cases os <;> decide)
    (by cases os <;> decide) (by cases os <;> first | apply (show decode 0x79400003#32 = _ by decide +kernel) | apply (show decode 0x39400403#32 = _ by decide +kernel))
  rw [show size.bytes = familyWidth os by cases os <;> rfl, show s.mem.readSized size false
    ((buffers s).input + BitVec.ofNat 64 (familyOffset os)) = _ from e.familyBytes] at field
  have cmp : Fetched (program os base) (afterFamilyLoad os base family s)
      [pureEvent base 5] (afterCompare os base family s) := by
    apply retired (t := afterFamilyLoad os base family s) e ff e.running (stepIndex := 5) rfl
      (by cases os <;> decide) (i := .addSubImm .W32 .SUBS .xzr (.gpr 3)
        (BitVec.ofNat 12 (nativeFamily os .ipv6)) false) (by cases os <;> first | apply (show decode 0x7100287f#32 = _ by decide +kernel) | apply (show decode 0x7100787f#32 = _ by decide +kernel) | apply (show decode 0x71005c7f#32 = _ by decide +kernel))
    · rfl
    · unfold afterCompare
      rw [← advance base 5]
      cases os <;> cases family <;> rfl
  have branch : Fetched (program os base) (afterCompare os base family s)
      [pureEvent base 6] (afterBranch os base family s) := by
    apply retired (t := afterCompare os base family s) e ff e.running (stepIndex := 6) rfl
      (by cases os <;> decide) (i := .bCond .EQ 28) (by cases os <;> first | apply (show decode 0x540000e0#32 = _ by decide +kernel))
    · rfl
    · have skip : atSite base 6 + 28 = atSite base 13 := by
        unfold atSite
        rw [BitVec.add_assoc]
        rfl
      cases family
      · unfold afterBranch
        rw [show branchSite .ipv4 = 6+1 from rfl, ← advance]
        cases os <;> rfl
      · unfold afterBranch
        rw [show branchSite .ipv6 = 13 from rfl, ← skip]
        cases os <;> rfl
  exact clear.append (ld.append (rev.append (st.append (field.append (cmp.append branch)))))
private def headerEvent (base : Address) (site : Nat) (p : Address) (sz : MemWidth) : List TraceEvent :=
  [pureEvent base site, writeEvent base (site+1) p sz.bytes]

private def immediateStore (base : Address) (site : Nat) (t : State)
    (imm : BitVec 16) (p : Address) (sz : MemWidth) : State :=
  let u := put t 3 (imm.zeroExtend 64) (atSite base (site+1))
  store u (u.mem.writeSized sz p (imm.zeroExtend 64)) (atSite base (site+2))

private theorem immediateAt {os base family s t site}
    {width : RegWidth} {imm : BitVec 16} {ptr : BitVec 5} {dest : Address}
    {off : Nat} {sz : MemWidth}
    (e : Entry os base family s) (f : Frame (buffers s) s.mem t.mem)
    (run : t.status = .Running) (pc : t.pc = atSite base site)
    (addr : t.readReg64 (.gpr ptr) = dest) (notScratch : ptr ≠ 3)
    (allow : s.mem.canWrite (dest + BitVec.ofNat 64 off) sz.bytes = true)
    (bound1 : site < (words os).length) (bound2 : site+1 < (words os).length)
    (dec1 : decode (words os)[site] = some (.moveWide width .MOVZ (.gpr 3) imm 0))
    (dec2 : decode (words os)[site+1] =
      some (.str sz (.gpr 3) (.Offset (.gpr ptr) (BitVec.ofNat 64 off)))) :
    Fetched (program os base) t (headerEvent base site (dest + BitVec.ofNat 64 off) sz)
      (immediateStore base site t imm (dest + BitVec.ofNat 64 off) sz) := by
  let mid := put t 3 (imm.zeroExtend 64) (atSite base (site+1))
  have src : mid.readReg64 (.gpr ptr) = dest := by
    change (t.writeReg64 (.gpr 3) (imm.zeroExtend 64)).readReg64 (.gpr ptr) = _
    unfold State.readReg64 State.writeReg64 at *
    have different : ptr ≠ 3#5 := notScratch
    simp [RegFile.read, RegFile.write, different] at *
    exact addr
  have value : mid.readReg64 (.gpr 3) = imm.zeroExtend 64 := rfl
  have mv := moveAt e f run pc bound1 dec1
  have st := storeAt (t := mid) e f run (show mid.pc = atSite base (site+1) from rfl)
    src allow bound2 dec2
  rw [value] at st
  exact mv.append st


private def headerEnd (_os : OS) (family : Family) := branchSite family + 2

private def headerAddress (os : OS) (base : Address) (family : Family) (s : State) :=
  immediateStore base (branchSite family) (afterBranch os base family s)
    (BitVec.ofNat 16 family.portableCode) (buffers s).output .X64

private theorem fetchedHeader {os base family s} (e : Entry os base family s) :
    Fetched (program os base) (afterBranch os base family s)
      (headerEvent base (branchSite family) (buffers s).output .X64)
      (headerAddress os base family s) := by
  have h := immediateAt (t := afterBranch os base family s) (site := branchSite family)
    (width := .W64) (off := 0) (ptr := 1) (dest := (buffers s).output) (sz := .X64)
    (imm := BitVec.ofNat 16 family.portableCode) e (framePort base s) e.running rfl rfl
    (by decide) (e.writeOutput 0 8 (by decide)) (by cases os <;> cases family <;> decide)
    (by cases os <;> cases family <;> decide)
    (by cases os <;> cases family
        all_goals first
          | apply (show decode 0xd2800083#32 = _ by decide +kernel)
          | apply (show decode 0xd28000c3#32 = _ by decide +kernel))
    (by cases os <;> cases family <;> apply (show decode 0xf9000023#32 = _ by decide +kernel))
  rw [show (buffers s).output + BitVec.ofNat 64 0 = (buffers s).output from BitVec.add_zero _] at h
  exact h

private theorem frameHeader (os : OS) (base : Address) (family : Family) (s : State) :
    Frame (buffers s) s.mem (headerAddress os base family s).mem := by
  have f := (framePort base s).output 0 .X64
    ((BitVec.ofNat 16 family.portableCode).zeroExtend 64) (by decide)
  rw [show (buffers s).output + BitVec.ofNat 64 0 = (buffers s).output from BitVec.add_zero _] at f
  exact f

private def tracePayload (os : OS) (base : Address) (family : Family) (s : State) : List TraceEvent :=
  let b := buffers s
  let site := headerEnd os family
  match family with
  | .ipv4 => [readEvent base site (b.input+4) 4, writeEvent base (site+1) (b.output+16) 4]
  | .ipv6 => [readEvent base site (b.input+8) 8, readEvent base (site+1) (b.input+16) 8,
      writeEvent base (site+2) (b.output+16) 16]

private def payloadEnd : Family → Nat
  | .ipv4 => 11
  | .ipv6 => 18

private def payloadAddress (os : OS) (base : Address) (family : Family) (s : State) : State :=
  let t := headerAddress os base family s
  let b := buffers s
  let site := headerEnd os family
  match family with
  | .ipv4 =>
    let value := (s.mem.read32 (b.input+4)).zeroExtend 64
    let u := put t 4 value (atSite base (site+1))
    store u (u.mem.writeSized .W32 (b.output+16) value) (atSite base (site+2))
  | .ipv6 =>
    let low := s.mem.read64 (b.input+8)
    let high := s.mem.read64 (b.input+16)
    let u := put t 4 low (atSite base (site+1))
    let v := put u 5 high (atSite base (site+2))
    store v ((v.mem.write64 (b.output+16) low).write64 (b.output+24) high) (atSite base (site+3))

private theorem fetchedPayload4 {os base s} (e : Entry os base .ipv4 s) :
    Fetched (program os base) (headerAddress os base .ipv4 s)
      (tracePayload os base .ipv4 s) (payloadAddress os base .ipv4 s) := by
  let t := headerAddress os base .ipv4 s
  let site := headerEnd os .ipv4
  let b := buffers s
  let value := (s.mem.read32 (b.input+4)).zeroExtend 64
  let u := put t 4 value (atSite base (site+1))
  have fr : Frame b s.mem t.mem := frameHeader os base .ipv4 s
  have run : t.status = .Running := by cases os <;> exact e.running
  have pc : t.pc = atSite base site := by cases os <;> rfl
  have i : t.readReg64 .x0 = b.input := by cases os <;> rfl
  have o : u.readReg64 (.gpr 1) = b.output := by cases os <;> rfl
  have v : u.readReg64 (.gpr 4) = value := rfl
  have ld : Fetched (program os base) t [readEvent base site (b.input+4) 4] u :=
    load32At e fr run pc i (by decide : 4+4 ≤ nativeLength .ipv4) (by cases os <;> decide)
      (by cases os <;> apply (show decode 0xb9400404#32 = _ by decide +kernel))
  have st := storeAt (t := u) (site := site+1) (size := .W32) (src := .gpr 4)
    e fr run rfl o (e.writeOutput 16 4 (by decide)) (by cases os <;> decide)
    (by cases os <;> apply (show decode 0xb9001024#32 = _ by decide +kernel))
  rw [v] at st
  exact ld.append st

private theorem fetchedPayload6 {os base s} (e : Entry os base .ipv6 s) :
    Fetched (program os base) (headerAddress os base .ipv6 s)
      (tracePayload os base .ipv6 s) (payloadAddress os base .ipv6 s) := by
  let t := headerAddress os base .ipv6 s
  let site := headerEnd os .ipv6
  let b := buffers s
  let low := s.mem.read64 (b.input+8)
  let high := s.mem.read64 (b.input+16)
  let u := put t 4 low (atSite base (site+1))
  let v := put u 5 high (atSite base (site+2))
  have fr : Frame b s.mem t.mem := frameHeader os base .ipv6 s
  have run : t.status = .Running := by cases os <;> exact e.running
  have pc : t.pc = atSite base site := by cases os <;> rfl
  have i1 : t.readReg64 .x0 = b.input := by cases os <;> rfl
  have i2 : u.readReg64 .x0 = b.input := by cases os <;> rfl
  have o1 : v.readReg64 (.gpr 1) = b.output := by cases os <;> rfl

  have ld1 : Fetched (program os base) t [readEvent base site (b.input+8) 8] u :=
    load64At e fr run pc i1 (by decide : 8+8 ≤ nativeLength .ipv6) (by cases os <;> decide)
      (by cases os <;> apply (show decode 0xf9400404#32 = _ by decide +kernel))
  have ld2 : Fetched (program os base) u [readEvent base (site+1) (b.input+16) 8] v :=
    load64At e fr run rfl i2 (by decide : 16+8 ≤ nativeLength .ipv6) (by cases os <;> decide)
      (by cases os <;> apply (show decode 0xf9400805#32 = _ by decide +kernel))
  have st : Fetched (program os base) v [writeEvent base (site+2) (b.output+16) 16]
      (payloadAddress os base .ipv6 s) := by
    apply retired (t := v) (stepIndex := site+2) e fr run rfl
      (by cases os <;> decide)
      (i := .stp .W64 (.gpr 4) (.gpr 5) (.Offset .x1 16))
      (by cases os <;> apply (show decode 0xa9011424#32 = _ by decide +kernel))
    · rfl
    · have first : v.mem.canWrite (v.readReg64 .x1 + 16#64) 8 = true :=
        (fr.canWrite _ _).trans (e.writeOutput 16 8 (by decide))
      have addr : v.readReg64 .x1 + 16#64 + 8#64 = b.output + 24 := by
        rw [BitVec.add_assoc]
        rfl
      have second : v.mem.canWrite (v.readReg64 .x1 + 16#64 + 8#64) 8 = true := by
        rw [addr]
        exact (fr.canWrite _ _).trans (e.writeOutput 24 8 (by decide))
      change (if !(v.mem.canWrite (v.readReg64 .x1 + 16#64) 8 &&
        v.mem.canWrite (v.readReg64 .x1 + 16#64 + 8#64) 8) then _ else _) = _
      rw [first,second]
      change store v ((v.mem.write64 (b.output+16) low).write64
        (v.readReg64 .x1 + 16#64 + 8#64) high) (atSite base (site+2)+4#64) = _
      rw [addr, advance]
      rfl
  exact ld1.append (ld2.append st)

private theorem framePayload (os : OS) (base : Address) (family : Family) (s : State) :
    Frame (buffers s) s.mem (payloadAddress os base family s).mem := by
  let b := buffers s
  have fr := frameHeader os base family s
  cases family
  · exact fr.output 16 .W32 ((s.mem.read32 (b.input+4)).zeroExtend 64) (by decide)
  · exact (fr.output 16 .X64 (s.mem.read64 (b.input+8)) (by decide)).output 24 .X64
      (s.mem.read64 (b.input+16)) (by decide)

private def returned (os : OS) (base : Address) (family : Family) (s : State) :=
  (put (payloadAddress os base family s) 0 0 (atSite base (payloadEnd family + 1))).setPC (s.readReg64 .lr)

private theorem finish {os base family s} (e : Entry os base family s) :
    Fetched (program os base) (payloadAddress os base family s)
      [pureEvent base (payloadEnd family), pureEvent base (payloadEnd family+1)]
      (returned os base family s) := by
  let u := payloadAddress os base family s
  let site := payloadEnd family
  let v := put u 0 0 (atSite base (site+1))
  have ff : Frame (buffers s) s.mem u.mem := framePayload os base family s
  have run : u.status = .Running := by cases family <;> exact e.running
  have pc : u.pc = atSite base site := by cases family <;> rfl
  have zero : Fetched (program os base) u [pureEvent base (site)] v := by
    apply retired (t := u) e ff run (stepIndex := site) pc
      (by cases os <;> cases family <;> decide)
      (i := .logicalShift .W64 .ORR (.gpr 0) .xzr .xzr .LSL 0)
      (by cases os <;> cases family <;> apply (show decode 0xaa1f03e0#32 = _ by decide +kernel))
    · exact congrArg (fun a => (a, none, none)) pc
    · have cleared : (program os base).evalInst
          (.logicalShift .W64 .ORR (.gpr 0) .xzr .xzr .LSL 0) u =
          put u 0 0 (u.pc+4#64) := by
        simp [Program.evalInst, execInstWithSvc, execLogicalShift, shiftVal, shift64, evalLogical,
          State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setPC, put]
      rw [cleared,pc]
      change put u 0 0 (atSite base (site)+4#64) = v
      rw [advance]
  have stop : Fetched (program os base) v [pureEvent base (site+1)] (returned os base family s) := by
    apply retired (t := v) e ff run (stepIndex := site+1) rfl
      (by cases os <;> cases family <;> decide) (i := .ret .lr)
      (by cases os <;> cases family <;> apply (show decode 0xd65f03c0#32 = _ by decide +kernel))
    · rfl
    · have lr : v.readReg64 .lr = s.readReg64 .lr := by cases os <;> cases family <;> rfl
      change v.setPC (v.readReg64 .lr) = _
      rw [lr]
      rfl
  exact zero.append stop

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
    have f' : r ≠ 2#5 := f
    cases os <;> cases family <;>
      simp [returned, immediateStore, payloadAddress, headerAddress,
        afterBranch, afterCompare, afterFamilyLoad, afterPortStore, afterPortRev,
        afterPortLoad, afterClear, store, put, State.setPState, State.setPC,
        State.setMem, State.writeReg64, RegFile.write, RegFile.read, a', b', c', d', f']
  · cases os <;> cases family <;> rfl


private theorem fetchedReturn {os base family s} (e : Entry os base family s) :
    Fetched (program os base) s (expectedTrace os base family (buffers s)) (returned os base family s) := by
  have beginRun := (fetchedPrefix e).append (fetchedHeader e)
  cases family
  · exact (beginRun.append (fetchedPayload4 e)).append (finish e)
  · exact (beginRun.append (fetchedPayload6 e)).append (finish e)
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


private theorem nativePort (high low : BitVec 8) :
    armRev ((low ++ high).zeroExtend 64) = (high ++ low).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have range : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases range with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [armRev, rev16_64, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  all_goals iterate 10 (try (rw [BitVec.getElem_append]; simp))

private def resultMemory (family : Family) (s : State) : Memory :=
  let b := buffers s
  let m := (s.mem.write64 (b.output+16) 0).write64 (b.output+24) 0
  let m := m.write64 (b.output+8) (armPort s)
  let m := m.write64 b.output (BitVec.ofNat 64 family.portableCode)
  match family with
  | .ipv4 => m.write32 (b.output+16) (s.mem.read32 (b.input+4))
  | .ipv6 => (m.write64 (b.output+16) (s.mem.read64 (b.input+8))).write64
      (b.output+24) (s.mem.read64 (b.input+16))

private theorem memoryEq (os : OS) (base : Address) (family : Family) (s : State) :
    (returned os base family s).mem = resultMemory family s := by
  have ext (v : BitVec 32) : (v.zeroExtend 64).truncate 32 = v := by
    simp [BitVec.truncate,BitVec.zeroExtend]
  cases family <;> simp only [returned, immediateStore, payloadAddress, headerAddress, afterBranch,
    afterCompare, afterFamilyLoad, afterPortStore, afterPortRev, afterPortLoad, afterClear,
    store, put, State.setPC, State.setMem, State.writeReg64, State.setPState, resultMemory,
    Memory.writeSized, Family.portableCode, ext] <;> rfl

private theorem addressByte (os : OS) (base : Address) (family : Family) (s : State) (i : Fin 32) :
    (returned os base family s).mem.read8 ((buffers s).output + BitVec.ofNat 64 i.val) =
      expectedByte family (buffers s) s.mem.read8 i.val := by
  rw [memoryEq]
  cases i with
  | mk byte hi =>
    change _ = expectedByte family (buffers s) s.mem.read8 byte
    have range : byte = 0 ∨ byte = 1 ∨ byte = 2 ∨ byte = 3 ∨ byte = 4 ∨ byte = 5 ∨
        byte = 6 ∨ byte = 7 ∨ byte = 8 ∨ byte = 9 ∨ byte = 10 ∨ byte = 11 ∨
        byte = 12 ∨ byte = 13 ∨ byte = 14 ∨ byte = 15 ∨ byte = 16 ∨ byte = 17 ∨
        byte = 18 ∨ byte = 19 ∨ byte = 20 ∨ byte = 21 ∨ byte = 22 ∨ byte = 23 ∨
        byte = 24 ∨ byte = 25 ∨ byte = 26 ∨ byte = 27 ∨ byte = 28 ∨ byte = 29 ∨
        byte = 30 ∨ byte = 31 := by omega
    cases family <;>
      rcases range with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

    all_goals
      simp (disch := decide) only [resultMemory, expectedByte, ipSize, ipOffset, Nat.reduceAdd,
        Nat.reduceMul, Nat.reduceSub, portWord, armPort, Memory.read16, nativePort,
        Memory.write64, Memory.write32, Memory.write16, read8_write8, BitVec.add_assoc, offset_eq, offset_base,
        if_pos, if_neg]
    all_goals
      try simp (disch := decide) only [Memory.read32, Memory.read64,
        BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left,
        BitVec.extractLsb'_append_eq_of_le, Nat.reduceSub, BitVec.add_assoc, BitVec.add_zero]
    all_goals first | rfl | decide +kernel

theorem verified : Expected := by
  intro os base family s e
  refine ⟨returned os base family s, fetchedReturn e, ⟨addressByte os base family s, ?_⟩, normal e⟩
  intro p outside
  have f := (framePayload os base family s).outside p outside
  change (payloadAddress os base family s).mem.read8 p = _
  unfold Memory.read8
  rw [f]

theorem verifiedWithFrame {os base family s} (e : Entry os base family s) :
    ∃ t, Fetched (program os base) s (expectedTrace os base family (buffers s)) t ∧
      NormalReturn s t ∧ Frame (buffers s) s.mem t.mem ∧
      ∀ a n, s.mem.canRead a n = true → t.mem.canRead a n = true := by
  refine ⟨returned os base family s,fetchedReturn e,normal e,framePayload os base family s,?_⟩
  intro a n ok
  rw [memoryEq]
  cases family <;> simp only [resultMemory]
  all_goals
    repeat first | apply Quic.HeapAlloc.ARM64.readable_write64 | apply Quic.HeapAlloc.ARM64.readable_write32
    exact ok

#print axioms verified
end Quic.ShellAddress.ARM64
