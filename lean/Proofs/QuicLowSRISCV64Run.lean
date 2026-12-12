import Proofs.QuicLowSRISCV64Steps
import Proofs.QuicLowSRISCV64Arithmetic

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false

noncomputable section
namespace Quic.LowS.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private theorem wordGrant {l s} (h : Loaded l s) {t : RAMMachine}
    (f : ProtectedFrame (fun p => s.footprint p ∨
      ∃ i < 32, p = (s.physicalAt (address s.buffer i)).toNat) s.machine t)
    (i : Nat) (hi : i < 4) :
    ReadGrant s.mapping t (address s.buffer (8 * i)) 8 :=
  grantFromFrame h.stableWord f ⟨⟨i, hi, rfl⟩, rfl, rfl⟩ (h.wordRead i hi)

private theorem wordAccess {l s} (h : Loaded l s) {t : RAMMachine}
    (f : ProtectedFrame (fun p => s.footprint p ∨
      ∃ i < 32, p = (s.physicalAt (address s.buffer i)).toNat) s.machine t)
    (i : Nat) (hi : i < 4) (imm : BitVec 12)
    (off : sign_extend (m := 64) imm = BitVec.ofNat 64 (8 * i))
    (ptr : t.regs.get? .x10 = some s.buffer) :
    (vmem_read (r 10) (sign_extend (m := 64) imm) 8 (.Load .Data) false false false).run t =
      .ok (.Ok (mappedBytes s.mapping (s.buffer + sign_extend (m := 64) imm) 8)) t := by
  obtain ⟨⟨m, hm, mp⟩, user, mode, hmode⟩ := stagesRead h
    ⟨f.1, fun p hp => f.2 p (.inl hp)⟩
  have grant := wordGrant h f i hi
  have a : (s.buffer + sign_extend (m := 64) imm).toNat % 8 = 0 := by
    have aligned : s.buffer.toNat % 8 = 0 := h.geometry.stateAligned
    rw [off]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [off]
  apply registerWordRead (r 10) (UsedReg.x10.read _ _ ptr) grant.unmasked m mode hm mp user
    hmode grant.granted
  simpa only [off] using a

theorem regAdvanceSame (s : RAMMachine) {r : Register}
    (v : RegisterType r) (pc : Address)
    (otherPC : r ≠ .PC) :
    (advance s r v pc).regs.get? r = some v :=
  (read_put_other _ _ _ _ otherPC).trans (read_put _ _ _)

theorem regAdvanceOther (s : RAMMachine) {r q : Register}
    (v : RegisterType r) (pc : Address) (otherNext : q ≠ .nextPC)
    (otherPC : q ≠ .PC) (otherReg : q ≠ r) :
    (advance s r v pc).regs.get? q = s.regs.get? q :=
  (read_put_other _ _ _ _ otherPC).trans
    ((read_put_other _ _ _ _ otherReg).trans (read_put_other _ _ _ _ otherNext))

theorem regSetPCs (s : RAMMachine) (pc : Address) (q : Register)
    (otherNext : q ≠ .nextPC) (otherPC : q ≠ .PC) :
    (setPCs s pc).regs.get? q = s.regs.get? q :=
  (read_put_other _ _ _ _ otherPC).trans (read_put_other _ _ _ _ otherNext)

theorem readZero (t : RAMMachine) : (rX_bits (r 0)).run t = .ok 0 t := rfl

def fullInput (s : Guest) (p : Nat) : Prop :=
  s.footprint p ∨ ∃ i < 32, p = (s.physicalAt (address s.buffer i)).toNat

private theorem stepPrefixWord {l s} (h : Loaded l s) {t : RAMMachine}
    (f : ProtectedFrame (fullInput s) s.machine t)
    (atBuffer : t.regs.get? .x10 = some s.buffer)
    (j : Nat) (hj : j < 4) {dst : BitVec 5} {reg : Register} (d : UsedReg dst reg)
    (pc : t.regs.get? .PC = some (address l.actualEntry (4 * j)))
    (member : 4 * j ∈ sites)
    (imm : BitVec 12)
    (enc : expandedAt (4 * j) = some (4, .LOAD (imm, r 10, r dst, false, 8)))
    (off : sign_extend (m := 64) imm = BitVec.ofNat 64 (8 * j)) :
    Executes [⟨address l.actualEntry (4 * j), some (address s.buffer (8 * j), 8), none⟩] t
      (advance t reg (d.width.symm ▸ mappedBytes s.mapping (address s.buffer (8 * j)) 8)
        (address l.actualEntry (4 * j + 4))) := by
  have staged := frame_trans f (frame_put (fullInput s) t .nextPC
    (address l.actualEntry (4 * j + 4)) (by simp [ScratchRegister]))
  have read := wordAccess h staged j hj imm off (inStage _ _ _ _ (by decide) atBuffer)
  have run := stepWordLoad h d ⟨f.1, fun p hp => f.2 p (.inl hp)⟩ member pc enc
    s.buffer (UsedReg.x10.read _ _ atBuffer) read
  rw [off] at run
  exact run

theorem stepTableByte {l s} (h : Loaded l s) {t : RAMMachine}
    (f : ProtectedFrame s.footprint s.machine t) (i : Nat) (hi : i < 64)
    {j : Nat} {src dst : BitVec 5} {rs rd : Register}
    (reader : UsedReg src rs) (writer : UsedReg dst rd)
    (atSrc : t.regs.get? rs = some (reader.width.symm ▸ address l.actualEntry (halfOffset + i)))
    (pc : t.regs.get? .PC = some (address l.actualEntry j))
    (member : j ∈ sites)
    (enc : expandedAt j = some (4, .LOAD (0, r src, r dst, true, 1))) :
    Executes [⟨address l.actualEntry j, some (address l.actualEntry (halfOffset + i), 1), none⟩] t
      (advance t rd (writer.width.symm ▸ ((halfBytes ++ orderBytes)[i]!).zeroExtend 64)
        (address l.actualEntry (j + 4))) := by
  let a := address l.actualEntry (halfOffset + i)
  have fr := frame_trans f (frame_put s.footprint t .nextPC (address l.actualEntry (j + 4))
    (by simp [ScratchRegister]))
  have grant := grantFromFrame h.stable fr (a := a)
    (Or.inr ⟨rfl, rfl, i, hi, rfl⟩) (h.tableRead i hi)
  have jmp := stepByteLoad h writer f member pc enc a (reader.read _ _ atSrc)
    (reader.read _ _ (inStage _ _ _ _ reader.notNext atSrc)) grant
  rw [h.tableBytes i hi] at jmp
  exact jmp

theorem stepInputByte {l s} (h : Loaded l s) {t : RAMMachine}
    (f : ProtectedFrame s.footprint s.machine t) (i : Nat) (hi : i < 32)
    (unchanged : s.machine.mem[(s.physicalAt (address s.buffer i)).toNat]? =
      t.mem[(s.physicalAt (address s.buffer i)).toNat]?)
    {j : Nat} {src dst : BitVec 5} {rs rd : Register}
    (reader : UsedReg src rs) (writer : UsedReg dst rd)
    (atSrc : t.regs.get? rs = some (reader.width.symm ▸ address s.buffer i))
    (pc : t.regs.get? .PC = some (address l.actualEntry j))
    (member : j ∈ sites)
    (enc : expandedAt j = some (4, .LOAD (0, r src, r dst, true, 1))) :
    Executes [⟨address l.actualEntry j, some (address s.buffer i, 1), none⟩] t
      (advance t rd (writer.width.symm ▸ (before s (address s.buffer i)).zeroExtend 64)
        (address l.actualEntry (j + 4))) := by
  let a := address s.buffer i
  have full : ProtectedFrame (fun p => s.footprint p ∨ p = (s.physicalAt a).toNat) s.machine t :=
    ⟨f.1, by intro p hp; rcases hp with hp | rfl; exact f.2 p hp; exact unchanged⟩
  have fr := frame_trans full (frame_put _ t .nextPC (address l.actualEntry (j + 4))
    (by simp [ScratchRegister]))
  have grant := grantFromFrame (h.stableByte i hi) fr (a := a)
    ⟨rfl, rfl, rfl⟩ (h.byteRead i hi)
  have jmp := stepByteLoad h writer f member pc enc a (reader.read _ _ atSrc)
    (reader.read _ _ (inStage _ _ _ _ reader.notNext atSrc)) grant
  rw [h.inputBytes i hi] at jmp
  exact jmp

/-- Register reads used by a fetched scalar operation come from its staged machine. -/
theorem stagedReg {n g} (r : UsedReg n g) {t : RAMMachine} {v : Address}
    (pc : Address) (know : t.regs.get? g = some (r.width.symm ▸ v)) :
    (rX_bits (RISCV64.r n)).run (put t .nextPC pc) = .ok v (put t .nextPC pc) :=
  r.read _ v (inStage _ _ g _ r.notNext know)

theorem writeFrame {footprint start t n reg} (f : ProtectedFrame footprint start t)
    (r : UsedReg n reg) (v : Address) (pc : Address) :
    ProtectedFrame footprint start (advance t reg (r.width.symm ▸ v) pc) :=
  frame_trans f (frameAdvance _ _ _ _ _ r.scratch)

def prefixEvents (p : Public) : List Access :=
  ((List.range 4).map fun i => ⟨address p.entry (4 * i), some (address p.buffer (8 * i), 8), none⟩) ++
    [event p.entry 16, event p.entry 20, event p.entry 24]

def inputOr (m : LinuxMapping) (buffer : Address) : Address :=
  mappedBytes m (address buffer 0) 8 ||| mappedBytes m (address buffer 8) 8 |||
    mappedBytes m (address buffer 16) 8 ||| mappedBytes m (address buffer 24) 8

private theorem stepOrAt {l s} (h : Loaded l s) {t : RAMMachine}
    {i : Nat} {src : BitVec 5} {reg : Register}
    (d : UsedReg src reg) (f : ProtectedFrame (fullInput s) s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (site : i ∈ sites)
    (enc : expandedAt i = some (4, .RTYPE (r src, r 11, r 11, .OR)))
    (x y : Address) (rx : t.regs.get? .x11 = some x)
    (ry : t.regs.get? reg = some (d.width.symm ▸ y)) :
    Executes [event l.actualEntry i] t (advance t .x11 (x ||| y) (address l.actualEntry (i + 4))) :=
  stepRegister h UsedReg.x11 ⟨f.1, fun p hp => f.2 p (.inl hp)⟩ site pc enc x y (x ||| y)
    (stagedReg .x11 _ rx) (stagedReg d _ ry) rfl (.inr (.inr (.inl rfl)))

theorem prefixRun {l s} (h : Loaded l s) :
    ∃ t, Executes (prefixEvents (key l s)) s.machine t ∧
      ProtectedFrame (fullInput s) s.machine t ∧
      t.regs.get? .PC = some (address l.actualEntry 28) ∧
      t.regs.get? .x11 = some (inputOr s.mapping s.buffer) ∧
      t.regs.get? .x10 = some s.buffer := by
  have atEntry : s.machine.regs.get? .PC = some (address l.actualEntry 0) := by
    simpa [address] using h.atPC
  have root := frame_refl (fullInput s) s.machine

  let w0 := mappedBytes s.mapping (address s.buffer 0) 8
  let t0 := advance s.machine .x11 w0 (address l.actualEntry 4)
  have run0 : Executes [⟨address l.actualEntry 0, some (address s.buffer 0, 8), none⟩]
      s.machine t0 :=
    stepPrefixWord h root h.atBuffer 0 (by decide) UsedReg.x11 atEntry
      (by decide) 0 rfl (by decide)
  have f0 : ProtectedFrame (fullInput s) s.machine t0 := writeFrame root UsedReg.x11 w0 _
  have b0 : t0.regs.get? .x10 = some s.buffer :=
    (regAdvanceOther (r := .x11) (q := .x10) s.machine w0 (address l.actualEntry 4) (by decide) (by decide) (by decide)).trans h.atBuffer
  let w1 := mappedBytes s.mapping (address s.buffer 8) 8
  let t1 := advance t0 .x12 w1 (address l.actualEntry 8)
  have run1 : Executes [⟨address l.actualEntry 4, some (address s.buffer 8, 8), none⟩]
      t0 t1 :=
    stepPrefixWord h f0 b0 1 (by decide) UsedReg.x12 (atAdvance _ _ _ _)
      (by decide) 8 rfl (by decide)
  have f1 : ProtectedFrame (fullInput s) s.machine t1 := writeFrame f0 UsedReg.x12 w1 _
  have b1 : t1.regs.get? .x10 = some s.buffer :=
    (regAdvanceOther (r := .x12) (q := .x10) t0 w1 (address l.actualEntry 8) (by decide) (by decide) (by decide)).trans b0
  let w2 := mappedBytes s.mapping (address s.buffer 16) 8
  let t2 := advance t1 .x13 w2 (address l.actualEntry 12)
  have run2 : Executes [⟨address l.actualEntry 8, some (address s.buffer 16, 8), none⟩]
      t1 t2 :=
    stepPrefixWord h f1 b1 2 (by decide) UsedReg.x13 (atAdvance _ _ _ _)
      (by decide) 16 rfl (by decide)
  have f2 : ProtectedFrame (fullInput s) s.machine t2 := writeFrame f1 UsedReg.x13 w2 _
  have b2 : t2.regs.get? .x10 = some s.buffer :=
    (regAdvanceOther (r := .x13) (q := .x10) t1 w2 (address l.actualEntry 12) (by decide) (by decide) (by decide)).trans b1
  let w3 := mappedBytes s.mapping (address s.buffer 24) 8
  let t3 := advance t2 .x14 w3 (address l.actualEntry 16)
  have run3 : Executes [⟨address l.actualEntry 12, some (address s.buffer 24, 8), none⟩]
      t2 t3 :=
    stepPrefixWord h f2 b2 3 (by decide) UsedReg.x14 (atAdvance _ _ _ _)
      (by decide) 24 rfl (by decide)
  have f3 : ProtectedFrame (fullInput s) s.machine t3 := writeFrame f2 UsedReg.x14 w3 _
  have b3 : t3.regs.get? .x10 = some s.buffer :=
    (regAdvanceOther (r := .x14) (q := .x10) t2 w3 (address l.actualEntry 16) (by decide) (by decide) (by decide)).trans b2
  have x4 : t3.regs.get? .x11 = some w0 := (regAdvanceOther (r := .x14) (q := .x11) t2 w3 (address l.actualEntry 16) (by decide) (by decide) (by decide)) |>.trans (regAdvanceOther (r := .x13) (q := .x11) t1 w2 (address l.actualEntry 12) (by decide) (by decide) (by decide)) |>.trans (regAdvanceOther (r := .x12) (q := .x11) t0 w1 (address l.actualEntry 8) (by decide) (by decide) (by decide)) |>.trans (regAdvanceSame (r := .x11) s.machine w0 (address l.actualEntry 4) (by decide))
  have y4 : t3.regs.get? .x12 = some w1 := (regAdvanceOther (r := .x14) (q := .x12) t2 w3 (address l.actualEntry 16) (by decide) (by decide) (by decide)) |>.trans (regAdvanceOther (r := .x13) (q := .x12) t1 w2 (address l.actualEntry 12) (by decide) (by decide) (by decide)) |>.trans (regAdvanceSame (r := .x12) t0 w1 (address l.actualEntry 8) (by decide))
  let v4 := w0 ||| w1
  let t4 := advance t3 .x11 v4 (address l.actualEntry 20)
  have run4 : Executes [event l.actualEntry 16] t3 t4 :=
    stepOrAt h UsedReg.x12 f3 (atAdvance _ _ _ _) (by decide) rfl w0 w1 x4 y4
  have f4 : ProtectedFrame (fullInput s) s.machine t4 := writeFrame f3 UsedReg.x11 v4 _
  have b4 : t4.regs.get? .x10 = some s.buffer :=
    (regAdvanceOther (r := .x11) (q := .x10) t3 v4 (address l.actualEntry 20) (by decide) (by decide) (by decide)).trans b3
  have x5 : t4.regs.get? .x11 = some v4 := (regAdvanceSame (r := .x11) t3 v4 (address l.actualEntry 20) (by decide))
  have y5 : t4.regs.get? .x13 = some w2 := (regAdvanceOther (r := .x11) (q := .x13) t3 v4 (address l.actualEntry 20) (by decide) (by decide) (by decide)) |>.trans (regAdvanceOther (r := .x14) (q := .x13) t2 w3 (address l.actualEntry 16) (by decide) (by decide) (by decide)) |>.trans (regAdvanceSame (r := .x13) t1 w2 (address l.actualEntry 12) (by decide))
  let v5 := v4 ||| w2
  let t5 := advance t4 .x11 v5 (address l.actualEntry 24)
  have run5 : Executes [event l.actualEntry 20] t4 t5 :=
    stepOrAt h UsedReg.x13 f4 (atAdvance _ _ _ _) (by decide) rfl v4 w2 x5 y5
  have f5 : ProtectedFrame (fullInput s) s.machine t5 := writeFrame f4 UsedReg.x11 v5 _
  have b5 : t5.regs.get? .x10 = some s.buffer :=
    (regAdvanceOther (r := .x11) (q := .x10) t4 v5 (address l.actualEntry 24) (by decide) (by decide) (by decide)).trans b4
  have x6 : t5.regs.get? .x11 = some v5 := (regAdvanceSame (r := .x11) t4 v5 (address l.actualEntry 24) (by decide))
  have y6 : t5.regs.get? .x14 = some w3 := (regAdvanceOther (r := .x11) (q := .x14) t4 v5 (address l.actualEntry 24) (by decide) (by decide) (by decide)) |>.trans (regAdvanceOther (r := .x11) (q := .x14) t3 v4 (address l.actualEntry 20) (by decide) (by decide) (by decide)) |>.trans (regAdvanceSame (r := .x14) t2 w3 (address l.actualEntry 16) (by decide))
  let v6 := v5 ||| w3
  let t6 := advance t5 .x11 v6 (address l.actualEntry 28)
  have run6 : Executes [event l.actualEntry 24] t5 t6 :=
    stepOrAt h UsedReg.x14 f5 (atAdvance _ _ _ _) (by decide) rfl v5 w3 x6 y6
  have f6 : ProtectedFrame (fullInput s) s.machine t6 := writeFrame f5 UsedReg.x11 v6 _
  have b6 : t6.regs.get? .x10 = some s.buffer :=
    (regAdvanceOther (r := .x11) (q := .x10) t5 v6 (address l.actualEntry 28) (by decide) (by decide) (by decide)).trans b5
  refine ⟨t6, ?_, f6, atAdvance _ _ _ _, regAdvanceSame (r := .x11) t5 v6 (address l.actualEntry 28) (by decide), b6⟩
  simpa [prefixEvents, key, List.range_succ, List.map_append] using
    run0.append (run1.append (run2.append (run3.append (run4.append (run5.append run6)))))


/-- The two comparison loops differ in their table and branch destinations. -/
inductive Comparison where
  | half
  | order

def Comparison.head : Comparison → Nat
  | .half => 48
  | .order => 96

def Comparison.strength : Comparison → Nat
  | .half => 0
  | .order => 32

def Comparison.less : Comparison → Nat
  | .half => 180
  | .order => 132

def Comparison.greater : Comparison → Nat
  | .half => 84
  | .order => 188

def Comparison.equal : Comparison → Nat
  | .half => 180
  | .order => 188

def Comparison.table (c : Comparison) (i : Nat) : BitVec 8 :=
  (halfBytes ++ orderBytes)[c.strength + i]!

def Comparison.endpoint (c : Comparison) : Ordering → Nat
  | .lt => c.less
  | .gt => c.greater
  | .eq => c.equal

def cmpEvents (p : Public) (c : Comparison) (i : Nat) : List Access :=
  [event p.entry c.head, event p.entry (c.head + 4),
    ⟨address p.entry (c.head + 8), some (address p.buffer i, 1), none⟩,
    event p.entry (c.head + 12),
    ⟨address p.entry (c.head + 16),
      some (address p.entry (halfOffset + c.strength + i), 1), none⟩,
    event p.entry (c.head + 20)]

def cmpMore (p : Public) (c : Comparison) : List Access :=
  [event p.entry (c.head + 24), event p.entry (c.head + 28), event p.entry (c.head + 32)] ++
    match c with | .half => [event p.entry 44] | .order => []

def compareTrace (p : Public) (c : Comparison) (i : Nat) : Nat → List Access
  | 0 => [event p.entry c.head]
  | remaining + 1 =>
    let b := p.bytes.toList[i]!.toBitVec
    let d := c.table i
    if d.ult b then cmpEvents p c i else
    if b.ult d then cmpEvents p c i ++ [event p.entry (c.head + 24)] else
    cmpEvents p c i ++ cmpMore p c ++ compareTrace p c (i + 1) remaining

def compareResult (p : Public) (c : Comparison) (i : Nat) : Nat → Ordering
  | 0 => .eq
  | remaining + 1 =>
    let b := p.bytes.toList[i]!.toBitVec
    let d := c.table i
    if d.ult b then .gt else if b.ult d then .lt else compareResult p c (i + 1) remaining

structure AtCompare (l : Quic.Put24.Contract.Load .linuxRV) (s : Guest) (t : RAMMachine)
    (c : Comparison) (i : Nat) : Prop where
  atPC : t.regs.get? .PC = some (address l.actualEntry c.head)
  buf : t.regs.get? .x10 = some s.buffer
  table : t.regs.get? .x11 = some (address l.actualEntry (halfOffset + c.strength))
  idx : t.regs.get? .x12 = some (BitVec.ofNat 64 i)
  size : t.regs.get? .x5 = some 32
  frame : ProtectedFrame (fullInput s) s.machine t

private theorem regStepAdd {l s} (h : Loaded l s) {t : RAMMachine} {i : Nat}
    {a b d : BitVec 5} {ra rb rd : Register}
    (dest : UsedReg d rd) (src1 : UsedReg a ra) (src2 : UsedReg b rb)
    (f : ProtectedFrame (fullInput s) s.machine t)
    (site : i ∈ sites) (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (enc : expandedAt i = some (4, .RTYPE (r b, r a, r d, .ADD)))
    (x y : Address) (rx : t.regs.get? ra = some (src1.width.symm ▸ x))
    (ry : t.regs.get? rb = some (src2.width.symm ▸ y)) :
    Executes [event l.actualEntry i] t
      (advance t rd (dest.width.symm ▸ (x + y)) (address l.actualEntry (i + 4))) :=
  stepRegister h dest ⟨f.1, fun p hp => f.2 p (.inl hp)⟩ site pc enc x y (x + y)
    (stagedReg src1 _ rx) (stagedReg src2 _ ry) rfl (.inl rfl)

theorem inputAtKey {l s} (i : Nat) (hi : i < 32) :
    (key l s).bytes.toList[i]!.toBitVec = before s (address s.buffer i) := by
  simp [key, snapshot, getElem!_pos, hi]

private theorem comparisonIndex (c : Comparison) (i : Nat) (hi : i < 32) :
    c.strength + i < 64 := by cases c <;> simp [Comparison.strength] <;> omega

theorem compareBoundsBranch {l s t c i} (h : Loaded l s)
    (current : AtCompare l s t c i) (hi : i ≤ 32) :
    Executes [event l.actualEntry c.head] t
      (setPCs t (address l.actualEntry (if i = 32 then c.equal else c.head + 4))) := by
  have cond : condition .BGEU (BitVec.ofNat 64 i) 32 = decide (i = 32) := by
    simp only [condition, zopz0zKzJ_u, Sail.BitVec.toNatInt]
    change decide (32 ≤ ((BitVec.ofNat 64 i).toNat : Int)) = decide (i = 32)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega)]
    have he : (32 ≤ (i : Int)) ↔ i = 32 := by omega
    simp only [he]
  have member : c.head ∈ sites := by cases c <;> decide
  have dest : c.equal ∈ sites := by cases c <;> decide
  have eq : ∃ d : BitVec 13, expandedAt c.head = some (4, .BTYPE (d, r 5, r 12, .BGEU)) ∧
      address l.actualEntry c.head + sign_extend (m := 64) d = address l.actualEntry c.equal := by
    cases c with
    | half => exact ⟨132, rfl, nextAddress _ 48 132⟩
    | order => exact ⟨92, rfl, nextAddress _ 96 92⟩
  obtain ⟨delta, encoding, target⟩ := eq
  have run := stepBranch h ⟨current.frame.1, fun p hp => current.frame.2 p (.inl hp)⟩ member current.atPC
    encoding dest target 32 (BitVec.ofNat 64 i) (stagedReg .x5 _ current.size)
    (stagedReg .x12 _ current.idx) (decide (i = 32)) cond
  simpa only [decide_eq_true_eq, apply_ite (address l.actualEntry)] using run


private theorem compareAccesses {l s} (h : Loaded l s) {t : RAMMachine} {c : Comparison}
    {i : Nat} (hi : i < 32) (start : AtCompare l s t c i) :
    ∃ u, Executes ((cmpEvents (key l s) c i).take 5) t u ∧
      u.regs.get? .PC = some (address l.actualEntry (c.head + 20)) ∧
      u.regs.get? .x10 = some s.buffer ∧
      u.regs.get? .x11 = some (address l.actualEntry (halfOffset + c.strength)) ∧
      u.regs.get? .x12 = some (BitVec.ofNat 64 i) ∧
      u.regs.get? .x5 = some 32 ∧
      u.regs.get? .x13 = some ((before s (address s.buffer i)).zeroExtend 64) ∧
      u.regs.get? .x14 = some ((c.table i).zeroExtend 64) ∧
      ProtectedFrame (fullInput s) s.machine u := by
  let base := l.actualEntry
  let p0 := address base (c.head + 4)
  let p1 := address base (c.head + 8)
  let p2 := address base (c.head + 12)
  let p3 := address base (c.head + 16)
  let p4 := address base (c.head + 20)
  let a := address s.buffer i
  let b := (before s a).zeroExtend 64
  let table := address base (halfOffset + c.strength)
  let d := address base (halfOffset + c.strength + i)
  let e := (c.table i).zeroExtend 64
  let j := BitVec.ofNat 64 i
  let t0 := setPCs t p0
  let t1 := advance t0 .x16 a p1
  let t2 := advance t1 .x13 b p2
  let t3 := advance t2 .x16 d p3
  let t4 := advance t3 .x14 e p4
  have noEnd : i ≠ 32 := by omega
  have r0 : Executes [event base c.head] t t0 := by
    simpa only [noEnd, if_false] using compareBoundsBranch h start (by omega)
  have f0 : ProtectedFrame (fullInput s) s.machine t0 :=
    frame_trans start.frame (frameSetPCs _ _ _)
  have f1 : ProtectedFrame (fullInput s) s.machine t1 :=
    writeFrame f0 UsedReg.x16 a p1
  have f2 : ProtectedFrame (fullInput s) s.machine t2 :=
    writeFrame f1 UsedReg.x13 b p2
  have f3 : ProtectedFrame (fullInput s) s.machine t3 :=
    writeFrame f2 UsedReg.x16 d p3
  have f4 : ProtectedFrame (fullInput s) s.machine t4 :=
    writeFrame f3 UsedReg.x14 e p4
  have r1 : Executes [event base (c.head + 4)] t0 t1 :=
    regStepAdd h .x16 .x10 .x12 f0 (by cases c <;> decide) (atSetPCs _ _)
      (by cases c <;> rfl) s.buffer j
      ((regSetPCs t p0 .x10 (by decide) (by decide)).trans start.buf)
      ((regSetPCs t p0 .x12 (by decide) (by decide)).trans start.idx)
  have r2 : Executes [⟨address base (c.head + 8), some (a, 1), none⟩] t1 t2 :=
    stepInputByte h ⟨f1.1, fun p hp => f1.2 p (.inl hp)⟩ i hi
      (f1.2 _ (.inr ⟨i, hi, rfl⟩)) .x16 .x13
      (regAdvanceSame (r := .x16) t0 a p1 (by decide)) (atAdvance _ _ _ _)
      (by cases c <;> decide) (by cases c <;> rfl)
  have preserved {q : Register} {v : RegisterType q}
      (n : q ≠ .nextPC) (p : q ≠ .PC) (a16 : q ≠ .x16) (a13 : q ≠ .x13)
      (hread : t.regs.get? q = some v) : t2.regs.get? q = some v :=
    (regAdvanceOther (r := .x13) t1 b p2 n p a13).trans
      ((regAdvanceOther (r := .x16) t0 a p1 n p a16).trans
        ((regSetPCs t p0 q n p).trans hread))
  have r3 : Executes [event base (c.head + 12)] t2 t3 := by
    have step := regStepAdd h UsedReg.x16 UsedReg.x11 UsedReg.x12 f2
      (i := c.head + 12) (by cases c <;> decide) (atAdvance _ _ _ _)
      (by cases c <;> rfl) table j
      (preserved (by decide) (by decide) (by decide) (by decide) start.table)
      (preserved (by decide) (by decide) (by decide) (by decide) start.idx)
    rw [show table + j = d from nextAddress _ _ _] at step
    simpa [t3, p3, Nat.add_assoc] using step
  have r4 : Executes [⟨address base (c.head + 16), some (d, 1), none⟩] t3 t4 := by
    have run := stepTableByte h ⟨f3.1, fun p hp => f3.2 p (.inl hp)⟩
      (c.strength + i) (comparisonIndex c i hi) (j := c.head + 16) UsedReg.x16 UsedReg.x14
      (by simpa only [t3, d, Nat.add_assoc] using regAdvanceSame (r := .x16) t2 d p3 (by decide))
      (atAdvance _ _ _ _) (by cases c <;> decide) (by cases c <;> rfl)
    simpa only [d, t4, e, Comparison.table, p4, Nat.add_assoc] using run
  have still {q : Register} {v : RegisterType q}
      (n : q ≠ .nextPC) (p : q ≠ .PC) (a16 : q ≠ .x16) (a14 : q ≠ .x14)
      (hread : t2.regs.get? q = some v) : t4.regs.get? q = some v :=
    (regAdvanceOther (r := .x14) t3 e p4 n p a14).trans
      ((regAdvanceOther (r := .x16) t2 d p3 n p a16).trans hread)
  have carry {q : Register} {v : RegisterType q}
      (n : q ≠ .nextPC) (p : q ≠ .PC) (a16 : q ≠ .x16) (a13 : q ≠ .x13) (a14 : q ≠ .x14)
      (hread : t.regs.get? q = some v) : t4.regs.get? q = some v :=
    still n p a16 a14 (preserved n p a16 a13 hread)
  refine ⟨t4, ?_, atAdvance _ _ _ _, ?_, ?_, ?_, ?_, ?_, regAdvanceSame (r := .x14) t3 e p4 (by decide), f4⟩
  · exact r0.append (r1.append (r2.append (r3.append r4)))
  · exact carry (by decide) (by decide) (by decide) (by decide) (by decide) start.buf
  · exact carry (by decide) (by decide) (by decide) (by decide) (by decide) start.table
  · exact carry (by decide) (by decide) (by decide) (by decide) (by decide) start.idx
  · exact carry (by decide) (by decide) (by decide) (by decide) (by decide) start.size
  · exact still (by decide) (by decide) (by decide) (by decide)
      (regAdvanceSame (r := .x13) t1 b p2 (by decide))


private theorem unsignedCondition (x y : BitVec 8) :
    condition .BLTU (x.zeroExtend 64) (y.zeroExtend 64) = x.ult y := by
  have nx := x.isLt
  have ny := y.isLt
  simp [condition, zopz0zI_u, Sail.BitVec.toNatInt, BitVec.ult]
  omega

theorem compareLoopRound {l s t c i} (h : Loaded l s) (hi : i < 32)
    (start : AtCompare l s t c i) :
    let p := key l s
    let b := p.bytes.toList[i]!.toBitVec
    let d := c.table i
    ∃ u, ProtectedFrame (fullInput s) s.machine u ∧
      u.regs.get? .x10 = some s.buffer ∧
      u.regs.get? .x11 = some (address l.actualEntry (halfOffset + c.strength)) ∧
      u.regs.get? .x5 = some 32 ∧
      (if d.ult b then
        Executes (cmpEvents p c i) t u ∧
          u.regs.get? .PC = some (address l.actualEntry c.greater)
       else if b.ult d then
        Executes (cmpEvents p c i ++ [event p.entry (c.head + 24)]) t u ∧
          u.regs.get? .PC = some (address l.actualEntry c.less)
       else
        Executes (cmpEvents p c i ++ cmpMore p c) t u ∧ AtCompare l s u c (i + 1)) := by
  obtain ⟨u, body, pc, buf, tab, idx, size, input, constant, fr⟩ := compareAccesses h hi start
  let base := l.actualEntry
  let b := (key l s).bytes.toList[i]!.toBitVec
  let d := c.table i
  have bEq : b = before s (address s.buffer i) := inputAtKey i hi
  have rb : u.regs.get? .x13 = some (b.zeroExtend 64) := by simpa only [bEq] using input
  have destGt : ∃ off : BitVec 13,
      expandedAt (c.head + 20) = some (4, .BTYPE (off, r 13, r 14, .BLTU)) ∧
      address base (c.head + 20) + sign_extend (m := 64) off = address base c.greater := by
    cases c with
    | half => exact ⟨16, rfl, nextAddress _ 68 16⟩
    | order => exact ⟨72, rfl, nextAddress _ 116 72⟩
  obtain ⟨offGt, insGt, targetGt⟩ := destGt
  have gt := stepBranch h ⟨fr.1, fun p hp => fr.2 p (.inl hp)⟩
    (by cases c <;> decide) pc insGt (by cases c <;> decide) targetGt
    (b.zeroExtend 64) (d.zeroExtend 64) (stagedReg .x13 _ rb) (stagedReg .x14 _ constant)
    (d.ult b) (unsignedCondition d b)
  dsimp only
  change ∃ v, _ ∧ _ ∧ _ ∧ _ ∧ (if d.ult b then _ else _)
  cases hg : d.ult b with
  | true =>
    rw [hg] at gt
    refine ⟨setPCs u (address base c.greater), frame_trans fr (frameSetPCs _ _ _),
      (regSetPCs u _ .x10 (by decide) (by decide)).trans buf,
      (regSetPCs u _ .x11 (by decide) (by decide)).trans tab,
      (regSetPCs u _ .x5 (by decide) (by decide)).trans size, ?_⟩
    simp only [if_true]
    exact ⟨by simpa [cmpEvents] using body.append gt, atSetPCs _ _⟩
  | false =>
    rw [hg] at gt
    simp only [Bool.false_eq_true, if_false]
    let p5 := address base (c.head + 24)
    let u5 := setPCs u p5
    have f5 : ProtectedFrame (fullInput s) s.machine u5 := frame_trans fr (frameSetPCs _ _ _)
    have keep5 {q : Register} {x : RegisterType q}
        (hn : q ≠ .nextPC) (hp : q ≠ .PC) (read : u.regs.get? q = some x) :
        u5.regs.get? q = some x :=
      (regSetPCs u p5 q hn hp).trans read
    have destLt : ∃ off : BitVec 13,
        expandedAt (c.head + 24) = some (4, .BTYPE (off, r 14, r 13, .BLTU)) ∧
        address base (c.head + 24) + sign_extend (m := 64) off = address base c.less := by
      cases c with
      | half => exact ⟨108, rfl, nextAddress _ 72 108⟩
      | order => exact ⟨12, rfl, nextAddress _ 120 12⟩
    obtain ⟨offLt, insLt, targetLt⟩ := destLt
    have lt := stepBranch h ⟨f5.1, fun p hp => f5.2 p (.inl hp)⟩
      (by cases c <;> decide) (atSetPCs u p5) insLt (by cases c <;> decide) targetLt
      (d.zeroExtend 64) (b.zeroExtend 64)
      (stagedReg .x14 _ (keep5 (by decide) (by decide) constant))
      (stagedReg .x13 _ (keep5 (by decide) (by decide) rb))
      (b.ult d) (unsignedCondition b d)
    have accesses : Executes (cmpEvents (key l s) c i) t u5 := by
      simpa [cmpEvents] using body.append gt
    cases hl : b.ult d with
    | true =>
      rw [hl] at lt
      refine ⟨setPCs u5 (address base c.less), frame_trans f5 (frameSetPCs _ _ _),
        (regSetPCs u5 _ .x10 (by decide) (by decide)).trans (keep5 (by decide) (by decide) buf),
        (regSetPCs u5 _ .x11 (by decide) (by decide)).trans (keep5 (by decide) (by decide) tab),
        (regSetPCs u5 _ .x5 (by decide) (by decide)).trans (keep5 (by decide) (by decide) size), ?_⟩
      simp only [if_true]
      exact ⟨accesses.append lt, atSetPCs _ _⟩
    | false =>
      rw [hl] at lt
      simp only [Bool.false_eq_true, if_false]
      let p6 := address base (c.head + 28)
      let p7 := address base (c.head + 32)
      let u6 := setPCs u5 p6
      let u7 := advance u6 .x12 (BitVec.ofNat 64 (i + 1)) p7
      have f6 : ProtectedFrame (fullInput s) s.machine u6 := frame_trans f5 (frameSetPCs _ _ _)
      have f7 : ProtectedFrame (fullInput s) s.machine u7 := writeFrame f6 UsedReg.x12 _ _
      have next : Executes [event base (c.head + 28)] u6 u7 := by
        have v := stepAdd h UsedReg.x12 ⟨f6.1, fun p hp => f6.2 p (.inl hp)⟩
          (i := c.head + 28) (by cases c <;> decide) (atSetPCs u5 p6)
          (imm := 1) (src := 12) (by cases c <;> rfl) (BitVec.ofNat 64 i)
          (stagedReg .x12 _ ((regSetPCs u5 p6 .x12 (by decide) (by decide)).trans
            (keep5 (by decide) (by decide) idx)))
        simpa only [u7, p7, Nat.add_assoc, BitVec.ofNat_add] using v
      have keep7 {q : Register} {x : RegisterType q} (hn : q ≠ .nextPC)
          (hp : q ≠ .PC) (hx : q ≠ .x12) (read : u.regs.get? q = some x) :
          u7.regs.get? q = some x :=
        (regAdvanceOther (r := .x12) u6 (BitVec.ofNat 64 (i + 1)) p7 hn hp hx).trans
          ((regSetPCs u5 p6 q hn hp).trans (keep5 hn hp read))
      have idx7 : u7.regs.get? .x12 = some (BitVec.ofNat 64 (i + 1)) :=
        regAdvanceSame (r := .x12) u6 (BitVec.ofNat 64 (i + 1)) p7 (by decide)
      have common := accesses.append (lt.append next)
      cases c with
      | half =>
        let u8 := setPCs u7 (address base 44)
        let u9 := advance u8 .x5 32 (address base 48)
        have f8 : ProtectedFrame (fullInput s) s.machine u8 := frame_trans f7 (frameSetPCs _ _ _)
        have f9 : ProtectedFrame (fullInput s) s.machine u9 := writeFrame f8 UsedReg.x5 32 _
        have target : address base 80 + sign_extend (m := 64) (-36#21) = address base 44 := by
          change (base + 80#64) + (-36#64) = base + 44#64
          simp only [BitVec.add_assoc]
          rw [show 80#64 + (-36#64) = 44#64 by decide]
        have loop : Executes [event base 80] u7 u8 :=
          stepJump h ⟨f7.1, fun p hp => f7.2 p (.inl hp)⟩
            (by decide) (by decide) rfl (atAdvance _ _ _ _) target
        have reset : Executes [event base 44] u8 u9 :=
          stepAdd h UsedReg.x5 ⟨f8.1, fun p hp => f8.2 p (.inl hp)⟩
            (by decide) (atSetPCs _ _) rfl 0 (readZero _)
        have keep {q : Register} {x : RegisterType q} (hn : q ≠ .nextPC)
            (hp : q ≠ .PC) (hx : q ≠ .x5) (read : u7.regs.get? q = some x) :
            u9.regs.get? q = some x :=
          (regAdvanceOther (r := .x5) u8 32 (address base 48) hn hp hx).trans
            ((regSetPCs u7 (address base 44) q hn hp).trans read)
        have b9 := keep (by decide) (by decide) (by decide)
          (keep7 (by decide) (by decide) (by decide) buf)
        have t9 := keep (by decide) (by decide) (by decide)
          (keep7 (by decide) (by decide) (by decide) tab)
        have i9 := keep (by decide) (by decide) (by decide) idx7
        have s9 := regAdvanceSame (r := .x5) u8 32 (address base 48) (by decide)
        refine ⟨u9, f9, b9, t9, s9, ?_, ⟨atAdvance _ _ _ _, b9, t9, i9, s9, f9⟩⟩
        simpa [cmpMore, Comparison.head, List.append_assoc] using common.append (loop.append reset)
      | order =>
        let u8 := setPCs u7 (address base 96)
        have f8 : ProtectedFrame (fullInput s) s.machine u8 := frame_trans f7 (frameSetPCs _ _ _)
        have target : address base 128 + sign_extend (m := 64) (-32#21) = address base 96 := by
          change (base + 128#64) + (-32#64) = base + 96#64
          simp only [BitVec.add_assoc]
          rw [show 128#64 + (-32#64) = 96#64 by decide]
        have loop : Executes [event base 128] u7 u8 :=
          stepJump h ⟨f7.1, fun p hp => f7.2 p (.inl hp)⟩
            (by decide) (by decide) rfl (atAdvance _ _ _ _) target
        have keep {q : Register} {x : RegisterType q} (hn : q ≠ .nextPC)
            (hp : q ≠ .PC) (read : u7.regs.get? q = some x) :
            u8.regs.get? q = some x :=
          (regSetPCs u7 (address base 96) q hn hp).trans read
        have b8 := keep (by decide) (by decide) (keep7 (by decide) (by decide) (by decide) buf)
        have t8 := keep (by decide) (by decide) (keep7 (by decide) (by decide) (by decide) tab)
        have i8 := keep (by decide) (by decide) idx7
        have s8 := keep (by decide) (by decide) (keep7 (by decide) (by decide) (by decide) size)
        refine ⟨u8, f8, b8, t8, s8, ?_, ⟨atSetPCs _ _, b8, t8, i8, s8, f8⟩⟩
        simpa [cmpMore, Comparison.head, List.append_assoc] using common.append loop


end Quic.LowS.RISCV64
