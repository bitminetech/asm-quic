import Proofs.QuicAlpnLibp2pARM64Steps
import Proofs.QuicAlpnLibp2pReference
import Std.Tactic.BVDecide

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option pp.maxSteps 140

namespace Quic.AlpnLibp2p.ARM64

open Arm64
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load)

@[simp] private theorem compareCC (a b : BitVec 64) :
    ConditionHolds .CC (compare a b) = decide (a.toNat < b.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change (!sum.msb) = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

@[simp] private theorem compareEQ (a b : BitVec 64) :
    ConditionHolds .EQ (compare a b) = decide (a.toNat = b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [ConditionHolds, compare, AddWithCarry64, ← BitVec.toNat_inj]
  have aMax := a.isLt
  have bMax := b.isLt
  omega

@[simp] private theorem compareNE (a b : BitVec 64) :
    ConditionHolds .NE (compare a b) = decide (a.toNat ≠ b.toNat) := by
  change (!ConditionHolds .EQ (compare a b)) = _
  rw [compareEQ]
  by_cases h : a.toNat = b.toNat <;> simp [h]

@[simp] private theorem compareHI (a b : BitVec 64) :
    ConditionHolds .HI (compare a b) = decide (b.toNat < a.toNat) := by
  have hflags : ConditionHolds .HI (compare a b) =
      ((!ConditionHolds .CC (compare a b)) && ConditionHolds .NE (compare a b)) := by
    simp [ConditionHolds]
  rw [hflags]
  simp only [compareCC, compareNE]
  by_cases h : a.toNat < b.toNat
  · have hn : ¬ b.toNat < a.toNat := by omega
    simp [h, hn]
  · by_cases he : a.toNat = b.toNat
    · simp [he]
    · have hg : b.toNat < a.toNat := by omega
      simp [h, he, hg]

@[simp] private theorem byteNat (a : BitVec 8) : (a.setWidth 64).toNat = a.toNat := by
  have h := a.isLt
  simp [BitVec.toNat_setWidth]
  omega

@[simp] private theorem packed (a b : BitVec 8) :
    ((a.setWidth 64 <<< 8) ||| b.setWidth 64).toNat = uint16 (UInt8.ofBitVec a) (UInt8.ofBitVec b) := by
  have ha := a.isLt
  have hb := b.isLt
  have hshift : a.toNat <<< 8 < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    omega
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, byteNat, byteNat, Nat.mod_eq_of_lt hshift,
    ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]
  rfl

@[simp] theorem sliceLength (r : Address → BitVec 8) (p : Address) (n : Nat) :
    (slice r p n).length = n := by
  induction n generalizing p <;> simp [slice, *]

theorem sliceFirst (r : Address → BitVec 8) (p : Address) (n : Nat) :
    slice r p (n+2) =
      UInt8.ofBitVec (r p) :: UInt8.ofBitVec (r (p+1)) :: slice r (p+2) n := by
  simp only [slice]
  have hbyte (i : BitVec 8) : UInt8.ofNat i.toNat = UInt8.ofBitVec i := by
    apply UInt8.toBitVec_inj.mp
    change BitVec.ofNat 8 i.toNat = i
    exact BitVec.ofNat_toNat 8 i
  simp only [hbyte, BitVec.add_assoc]
  rfl

theorem address_add (p : Address) (i j : Nat) :
    address (address p i) j = address p (i+j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

abbrev Row := Nat × Access

def plan (base : Address) : List Row → State → State → Prop
  | [], s, t => s = t
  | (i, event) :: tail, s, t =>
    s.pc = site base i ∧ allowed s i ∧
      ((instructions[i]?).map (fun instr => observe instr s)) = some event ∧
      plan base tail (scalar base s i) t

def along (base : Address) (s : State) (rows : List Row) : State :=
  rows.foldl (fun s row => scalar base s row.1) s

theorem appendPlan {base s t u head tail} (a : plan base head s t)
    (b : plan base tail t u) : plan base (head ++ tail) s u := by
  induction head generalizing s with
  | nil => subst t; exact b
  | cons row rest ih =>
    rcases row with ⟨i, ev⟩
    exact ⟨a.1, a.2.1, a.2.2.1, ih a.2.2.2⟩

def bare (p : Public) (i : Nat) : Row := (i, event p i)
def counted (p : Public) : Row := (0, event p 0 (some (p.countPointer, 8)))
def readRow (p : Public) (i off : Nat) : Row := (i, readAt p i off)
def outputRow (p : Public) : Row := (47, event p 47 none (some (p.output, 8)))
def storeRows (p : Public) : List Row := [outputRow p, bare p 48, bare p 49]

theorem finish (p : Public) (s : State) (hp : s.pc = site p.entry 47)
    (ho : s.readReg64 .x2 = p.output) (hw : s.mem.canWrite p.output 8 = true)
    (hr : s.readReg64 .lr = p.returnPC) :
    let t := along p.entry s (storeRows p)
    plan p.entry (storeRows p) s t ∧ t.pc = p.returnPC ∧ span t = 0 ∧
    t.mem = s.mem.write64 p.output (s.readReg64 r7) := by
  have o : s.regs.regs 2#5 = p.output := ho
  have r : s.regs.regs 30#5 = p.returnPC := hr
  simp [along, plan, bare, outputRow, storeRows, scalar, span, r64, use, observe, event,
    hp, o, r, hw, allowed, address, State.setPC, State.setMem, State.writeReg64,
    State.readReg64, RegFile.read, RegFile.write, instructions, evalAddrMode]


theorem planAlong {base rows s t} (h : plan base rows s t) : along base s rows = t := by
  induction rows generalizing s with
  | nil => exact h
  | cons row rest ih =>
    rcases row with ⟨i, e⟩
    exact ih h.2.2.2

private theorem eqByte (a : BitVec 8) (n : UInt8) :
    (UInt8.ofBitVec a == n) = decide (a.toNat = n.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, ← UInt8.toNat_inj]
  rfl

def Indices (rows : List Row) : Prop := ∀ row ∈ rows, row.1 < words.length

theorem Indices.append {a b : List Row} (ha : Indices a) (hb : Indices b) :
    Indices (a ++ b) := by
  intro row h
  rcases List.mem_append.mp h with h | h
  · exact ha row h
  · exact hb row h

def guards (p : Public) : Bool :=
  decide (4 ≤ p.extent ∧ p.extent ≤ 65535)

def entryRows (p : Public) : List Row :=
  counted p :: [bare p 1, bare p 2, bare p 3] ++
    if p.extent < 4 then []
    else [bare p 4, bare p 5, bare p 6]

private theorem entryIndices (p : Public) : Indices (entryRows p) := by
  by_cases hs : p.extent < 4 <;> by_cases hl : 65535 < p.extent <;>
    simp [Indices, entryRows, hs, hl, counted, bare, words]

theorem checkEntry (os : OS) (l : Load os.profile) (s : State) (entry : Loaded os l s) :
    let p := key (os := os) l s
    let t := along p.entry s (entryRows p)
    plan p.entry (entryRows p) s t ∧ t.mem = s.mem ∧
      t.regs.regs 0#5 = p.span ∧ t.regs.regs 2#5 = p.output ∧
      t.regs.regs 3#5 = s.mem.read64 (count s) ∧
      t.regs.regs 7#5 = 0 ∧ t.regs.regs 30#5 = p.returnPC ∧
      t.pc = site p.entry (if guards p then 7 else 46) := by
  let p := key (os := os) l s
  let n := s.mem.read64 (count s)
  let t := along p.entry s (entryRows p)
  change plan p.entry (entryRows p) s t ∧ t.mem = s.mem ∧
    t.regs.regs 0#5 = p.span ∧ t.regs.regs 2#5 = p.output ∧
    t.regs.regs 3#5 = n ∧ t.regs.regs 7#5 = 0 ∧ t.regs.regs 30#5 = p.returnPC ∧
    t.pc = site p.entry (if guards p then 7 else 46)
  have he : p.extent = n.toNat := rfl
  have hcount : s.mem.read64 (s.regs.regs 1#5) = n := rfl
  have rd : s.mem.canRead (s.regs.regs 1#5) 8 = true := entry.countReadable
  have pc : s.pc = site p.entry 0 := by simpa [p, key, site, address] using entry.pc
  have hp : s.regs.regs 1#5 = p.countPointer := rfl
  rw [hp] at hcount rd
  have hout : s.regs.regs 2#5 = p.output := rfl
  have hspan : s.regs.regs 0#5 = p.span := rfl
  have hr : s.regs.regs 30#5 = p.returnPC := entry.link
  by_cases hs : n.toNat < 4 <;> by_cases hl : 65535 < n.toNat
  all_goals
    have s' : 4 ≤ n.toNat ↔ ¬ n.toNat < 4 := by omega
    have l' : n.toNat ≤ 65535 ↔ ¬ 65535 < n.toNat := by omega
    simp [t, entryRows, along, plan, guards, counted, bare, event, scalar, allowed, observe, instructions,
      evalAddrMode, r7, r64, use, State.setPC, State.writeReg64, State.setPState, State.readReg64,
      RegFile.read, RegFile.write, rd, pc, hcount, hp, hout, hspan, hr, he, hs, hl,
      s', l', address]

def validationRows (p : Public) : List Row :=
  [readRow p 7 0, readRow p 8 1, bare p 9, bare p 10, bare p 11, bare p 12, bare p 13]

private theorem validationIndices (p : Public) : Indices (validationRows p) := by
  simp [Indices, validationRows, readRow, bare, words]

theorem checkValidation (p : Public) (s : State)
    (pc : s.pc = site p.entry 7) (input : s.regs.regs 0#5 = p.span)
    (out : s.regs.regs 2#5 = p.output) (ret : s.regs.regs 30#5 = p.returnPC)
    (zero : s.regs.regs 7#5 = 0) (extentEq : (s.regs.regs 3#5).toNat = p.extent)
    (small : 4 ≤ p.extent) (rd0 : s.mem.canRead (address p.span 0) 1 = true)
    (rd1 : s.mem.canRead (address p.span 1) 1 = true) :
    let hi := UInt8.ofBitVec (s.mem.read8 (address p.span 0))
    let lo := UInt8.ofBitVec (s.mem.read8 (address p.span 1))
    let t := along p.entry s (validationRows p)
    plan p.entry (validationRows p) s t ∧ t.mem = s.mem ∧ t.regs.regs 2#5 = p.output ∧
      t.regs.regs 7#5 = 0 ∧ t.regs.regs 30#5 = p.returnPC ∧
      t.regs.regs 0#5 = p.span ∧ t.regs.regs 3#5 = BitVec.ofNat 64 (p.extent-2) ∧
      t.pc = site p.entry (if uint16 hi lo = p.extent - 2 then 14 else 46) := by
  let w := s.regs.regs 3#5
  have hsub : w - 2 = BitVec.ofNat 64 (p.extent-2) := by
    have h' : w = BitVec.ofNat 64 ((p.extent - 2) + 2) := by
      rw [show p.extent - 2 + 2 = p.extent by omega, ← extentEq]
      exact (BitVec.ofNat_toNat 64 w).symm
    rw [h', BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ (2#64)
  have hLen : p.extent - 2 < 2^64 := by have h := w.isLt; omega
  have hsubNat : (w - 2).toNat = p.extent - 2 := by
    rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLen]
  have he : p.span + 1#64 = address p.span 1 := rfl
  have h0 : address p.span 0 = p.span := by simp [address]
  change (s.regs.regs 3#5 - 2).toNat = p.extent - 2 at hsubNat
  rw [h0] at rd0
  have addrZero (q : Address) : address q 0 = q := by simp [address]
  by_cases matched : uint16 (UInt8.ofBitVec (s.mem.read8 (address p.span 0)))
      (UInt8.ofBitVec (s.mem.read8 (address p.span 1))) = p.extent - 2
  all_goals
    rw [h0] at matched
    have hm : p.extent - 2 = uint16 (UInt8.ofBitVec (s.mem.read8 p.span))
      (UInt8.ofBitVec (s.mem.read8 (address p.span 1))) ↔
        uint16 (UInt8.ofBitVec (s.mem.read8 p.span))
          (UInt8.ofBitVec (s.mem.read8 (address p.span 1))) = p.extent - 2 := eq_comm
    simp [plan, along, validationRows, readRow, readAt, bare, event, scalar, allowed, observe,
      instructions, evalAddrMode, r7, r64, use, State.setPC, State.writeReg64, State.setPState,
      State.readReg64, RegFile.read, RegFile.write, pc, input, out, ret, zero, extentEq, rd0, rd1,
      hsubNat, packed, he, addrZero, hm, matched, -BitVec.toNat_setWidth, -BitVec.toNat_sub,
      -BitVec.toNat_or, -BitVec.toNat_shiftLeft]
  all_goals
    try simp [show (s.regs.regs 3#5 - 2#64).toNat = p.extent - 2 from hsubNat,
      matched, hm, out, zero, ret, -BitVec.toNat_sub]
  all_goals exact ⟨input, hsub⟩

def flag (matched : Bool) : BitVec 64 := if matched then 1 else 0

structure Cursor (p : Public) (s : State) (off n : Nat) (matched : Bool) : Prop where
  input : s.regs.regs 0#5 = address p.span off
  remaining : s.regs.regs 3#5 = BitVec.ofNat 64 n
  output : s.regs.regs 2#5 = p.output
  link : s.regs.regs 30#5 = p.returnPC
  acc : s.regs.regs 7#5 = flag matched

theorem rejectRun (p : Public) (s : State) (pc : s.pc = site p.entry 46)
    (out : s.regs.regs 2#5 = p.output) (link : s.regs.regs 30#5 = p.returnPC)
    (wr : s.mem.canWrite p.output 8 = true) :
    ∃ rows t, plan p.entry rows s t ∧ Indices rows ∧ rows.map Prod.snd = reject p ∧
      t.pc = p.returnPC ∧ span t = 0 ∧ t.mem = s.mem.write64 p.output 0 := by
  let u := scalar p.entry s 46
  have head : plan p.entry [bare p 46] s u := by
    simp [plan, bare, observe, instructions, event, pc, allowed, u]
  have good : u.pc = site p.entry 47 := rfl
  have out' : u.regs.regs 2#5 = p.output := out
  have link' : u.regs.regs 30#5 = p.returnPC := link
  have wr' : u.mem.canWrite p.output 8 = true := wr
  obtain ⟨h, pc', status, mem⟩ := finish p u good out' wr' link'
  refine ⟨bare p 46 :: storeRows p, _, appendPlan head h, ?_, rfl, pc', status, mem⟩
  simp [Indices, storeRows, bare, outputRow, words]

private theorem compare32NE (a b : BitVec 32) :
    ConditionHolds .NE (compare32 a b) = decide (a ≠ b) := by
  unfold ConditionHolds compare32 AddWithCarry32
  simp [BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le,
    BitVec.add_comm, BitVec.add_assoc, ← BitVec.neg_eq_not_add, ← BitVec.sub_eq_add_neg]
  have norm : 1#32 + (a + ~~~b) = a - b := by
    rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
    bv_omega
  rw [norm]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

theorem slice_drop (read : Address → BitVec 8) (base : Address) (n k : Nat) :
    (slice read base n).drop k = slice read (address base k) (n-k) := by
  induction k generalizing base n with
  | zero => simp [address]
  | succ k ih =>
    cases n with
    | zero => simp [slice]
    | succ n =>
      simp only [slice, List.drop_succ_cons, Nat.succ_sub_succ_eq_sub]
      rw [ih]
      congr 1
      simp only [address, Nat.succ_eq_add_one, BitVec.ofNat_add]
      bv_omega

theorem slice_take (read : Address → BitVec 8) (base : Address) (n k : Nat) (h : k ≤ n) :
    (slice read base n).take k = slice read base k := by
  induction k generalizing base n with
  | zero => simp [slice]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [slice, List.take_succ_cons]
      rw [ih _ _ (by omega)]

private theorem cursor_iff (p : Public) (s : State) (off n : Nat) (matched : Bool) :
    Cursor p s off n matched ↔
      s.regs.regs 0#5 = address p.span off ∧ s.regs.regs 3#5 = BitVec.ofNat 64 n ∧
      s.regs.regs 2#5 = p.output ∧ s.regs.regs 30#5 = p.returnPC ∧ s.regs.regs 7#5 = flag matched :=
  ⟨fun h => ⟨h.input, h.remaining, h.output, h.link, h.acc⟩,
    fun ⟨i,n,o,l,a⟩ => ⟨i,n,o,l,a⟩⟩

theorem loadCompare (p : Public) (s : State) (off n i : Nat) (acc : Bool)
    (hi : i < 6) (pc : s.pc = site p.entry (23 + 3*i))
    (cur : Cursor p s off n acc) (rd : s.mem.canRead (address p.span (off+i)) 1 = true) :
    let expected := protocol[i]'(by exact hi)
    let byte := UInt8.ofBitVec (s.mem.read8 (address p.span (off+i)))
    let rows := [readRow p (23+3*i) (off+i), bare p (24+3*i), bare p (25+3*i)]
    let t := along p.entry s rows
    plan p.entry rows s t ∧ Indices rows ∧ t.mem = s.mem ∧ Cursor p t off n acc ∧
      t.regs.regs 4#5 = s.regs.regs 4#5 ∧
      t.pc = site p.entry (if byte == expected then 23 + 3*(i+1) else 42) := by
  have ii : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  have ap (j : Nat) : address (address p.span off) j = address p.span (off+j) :=
    address_add p.span off j
  have reg32 (w : BitVec 8) : ((w.zeroExtend 64).setWidth 32) = w.zeroExtend 32 := by
    simp [BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]
  have byteEq (w : BitVec 8) (b : UInt8) : (w.setWidth 32 = b.toBitVec.setWidth 32) ↔
      UInt8.ofBitVec w = b := by
    rw [← UInt8.toBitVec_inj]
    change (w.setWidth 32 = b.toBitVec.setWidth 32) ↔ w = b.toBitVec
    constructor
    · intro h
      have h' := congrArg (BitVec.setWidth 8) h
      simpa using h'
    · exact congrArg (BitVec.setWidth 32)
  have aq (j : Nat) : address p.span off + BitVec.ofNat 64 j = address p.span (off+j) :=
    ap j
  have rd0 (h : i = 0) : s.mem.canRead (address p.span off) 1 = true := by simpa [h] using rd
  have same := byteEq (s.mem.read8 (address p.span (off + i))) (protocol[i]'hi)
  obtain ⟨inp, remaining, out, link, found⟩ := cur
  rcases ii with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [protocol, address, BitVec.ofNat_add, BitVec.add_assoc] at same
    simp [address, BitVec.ofNat_add, BitVec.add_assoc] at rd inp
    simp [along, plan, Indices, readRow, readAt, event, bare, words, scalar, allowed, observe,
      instructions, evalAddrMode, use, r64, r7, State.setPC, State.writeReg64, State.setPState,
      State.readReg64, State.readReg32, RegFile.read, RegFile.write, cursor_iff,
      pc, inp, remaining, out, link, found, rd, rd0, ap, aq, address_add, reg32, compare32NE, protocol,
      ← beq_iff_eq]
    try simp [address, BitVec.ofNat_add, BitVec.add_assoc]
    simp only [same]
    split <;> rename_i h <;> simp [h, rd, inp]
    all_goals
      refine ⟨?_, remaining, out, link, found⟩
      intro a b ha
      rcases ha with h | h | h <;> omega

theorem compareRun (p : Public) (s : State) (off n i : Nat) (acc : Bool)
    (hi : i ≤ 6) (pc : s.pc = site p.entry (23 + 3*i))
    (cur : Cursor p s off n acc)
    (rd : ∀ j, i ≤ j → j < 6 → s.mem.canRead (address p.span (off+j)) 1 = true) :
    let tail := slice s.mem.read8 (address p.span (off+i)) (6-i)
    let name := protocol.drop i
    ∃ rows t, plan p.entry rows s t ∧ Indices rows ∧ rows.map Prod.snd = compareName p off i tail name ∧
      t.mem = s.mem ∧ t.pc = site p.entry 42 ∧ t.regs.regs 4#5 = s.regs.regs 4#5 ∧ Cursor p t off n (acc || (tail == name)) := by
  intro tail name
  by_cases done : i = 6
  · subst i
    let t := scalar p.entry s 41
    have head : plan p.entry [bare p 41] s t := by
      simp [plan, bare, observe, instructions, event, pc, allowed, t]
    have idx : Indices [bare p 41] := by simp [Indices, words, bare]
    refine ⟨_, t, head, idx, rfl, rfl, rfl, rfl, ?_⟩
    refine ⟨cur.input, cur.remaining, cur.output, cur.link, ?_⟩
    change 1 = flag (acc || tail == name)
    simp [tail, name, flag, slice, protocol]
  · have parti : i < 6 := by omega
    let j := i+1
    let byte := UInt8.ofBitVec (s.mem.read8 (address p.span (off+i)))
    let expected := protocol[i]'(by exact parti)
    let rows := [readRow p (23+3*i) (off+i), bare p (24+3*i), bare p (25+3*i)]
    let t := along p.entry s rows
    have h := loadCompare p s off n i acc parti pc cur (rd i (by omega) parti)
    change plan p.entry rows s t ∧ Indices rows ∧ t.mem = s.mem ∧ Cursor p t off n acc ∧
      t.regs.regs 4#5 = s.regs.regs 4#5 ∧
      t.pc = site p.entry (if byte == expected then 23 + 3*j else 42) at h
    obtain ⟨hplan, hidx, hm, hcur, hsize, ht⟩ := h
    have tsplit : tail = byte :: slice s.mem.read8 (address p.span (off+j)) (6-j) := by
      change slice s.mem.read8 (address p.span (off+i)) (6-i) = _
      rw [show 6-i = (6-j)+1 by omega]
      simp only [slice]
      have be : UInt8.ofNat (s.mem.read8 (address p.span (off+i))).toNat = byte := by
        apply UInt8.toBitVec_inj.mp
        exact BitVec.ofNat_toNat _ _
      rw [be]
      congr 2
      simpa [j, address] using address_add p.span (off+i) 1
    have nsplit : name = expected :: protocol.drop j := by
      have hit : i < protocol.length := parti
      exact List.drop_eq_getElem_cons hit
    by_cases equal : (byte == expected) = true
    · obtain ⟨suffix, u, hp, hix, he, hu, uPC, usz, uc⟩ :=
        compareRun p t off n j acc (by omega) (by simpa [equal] using ht) hcur
          (by rw [hm]; intro k hk hk'; exact rd k (by omega) hk')
      refine ⟨rows ++ suffix, u, appendPlan hplan hp, hidx.append hix, ?_, hu.trans hm, uPC, usz.trans hsize, ?_⟩
      · simp [rows, tsplit, nsplit, compareName, equal, he, hm, readRow, bare, sites, j]
      · simpa [tsplit, nsplit, equal, hm] using uc
    · refine ⟨rows, t, hplan, hidx, ?_, hm, by simpa [equal] using ht, hsize, ?_⟩
      · simp [rows, tsplit, nsplit, compareName, equal, readRow, bare, sites]
      · simpa [tsplit, nsplit, equal] using hcur
termination_by 6-i

def lengthRows (p : Public) (off n : Nat) (size : UInt8) : List Row :=
  [readRow p 15 off, bare p 16] ++
    if size == 0 then [] else [bare p 17, bare p 18, bare p 19, bare p 20] ++
      if n < size.toNat then [] else [bare p 21, bare p 22]

theorem checkLength (p : Public) (s : State) (off n : Nat) (acc : Bool)
    (pc : s.pc = site p.entry 15) (cur : Cursor p s off (n+1) acc) (small : n+1 < 2^64)
    (rd : s.mem.canRead (address p.span off) 1 = true) :
    let size := UInt8.ofBitVec (s.mem.read8 (address p.span off))
    let rows := lengthRows p off n size
    let t := along p.entry s rows
    plan p.entry rows s t ∧ Indices rows ∧ t.mem = s.mem ∧
      t.regs.regs 2#5 = p.output ∧ t.regs.regs 30#5 = p.returnPC ∧
      (if 1 ≤ size.toNat ∧ size.toNat ≤ n then
        t.pc = site p.entry (if size == 6 then 23 else 42) ∧
        Cursor p t (off+1) n acc ∧ t.regs.regs 4#5 = BitVec.ofNat 64 size.toNat
       else t.pc = site p.entry 46) := by
  let a := s.mem.read8 (address p.span off)
  have ap : address p.span off + 1#64 = address p.span (off+1) := address_add p.span off 1
  have add0 (q : Address) : address q 0 = q := by simp [address]
  obtain ⟨inp, rem, out, link, found⟩ := cur
  have remWord : BitVec.ofNat 64 (n+1) - 1 = BitVec.ofNat 64 n := by
    rw [BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ (1#64)
  have remNat : (BitVec.ofNat 64 n).toNat = n := by simp [Nat.mod_eq_of_lt (show n < 2^64 by omega)]
  have an : (a.setWidth 64).toNat = a.toNat := byteNat a
  have aZero : a.setWidth 64 = 0 ↔ a.toNat = 0 := by rw [← BitVec.toNat_inj, byteNat]; rfl
  have aPos : 1 ≤ a.toNat ↔ a.toNat ≠ 0 := by omega
  have fits : a.toNat ≤ n ↔ ¬n < a.toNat := by omega
  have aword : a.setWidth 64 = BitVec.ofNat 64 a.toNat := by
    rw [← BitVec.toNat_inj, byteNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := a.isLt; omega)]
  change plan p.entry (lengthRows p off n (UInt8.ofBitVec a)) s _ ∧ _
  by_cases az : a.toNat = 0 <;> by_cases ab : n < a.toNat <;> by_cases ach : a.toNat = 6
  all_goals try omega
  all_goals
    have hz : (a.setWidth 64 = 0#64) = (a.toNat = 0) := propext aZero
    simp only [a] at az ab ach aZero hz an aPos fits aword
    simp [along, plan, lengthRows, readRow, readAt, bare, event, scalar, allowed, observe,
      instructions, evalAddrMode, r7, r64, use, State.setPC, State.writeReg64, State.setPState,
      State.readReg64, RegFile.read, RegFile.write, eqByte, pc, inp, rem, out, link, found,
      remWord, remNat, ap, add0, rd, aZero, aPos, fits, az, ab, ach, cursor_iff,
      Indices, words, a, -BitVec.toNat_ofNat, -BitVec.toNat_setWidth, -BitVec.toNat_sub]
    simp only [hz]
    try rw [ach] at ab
    have countNat : (BitVec.ofNat 64 (n+1) - 1#64).toNat = n :=
      (congrArg BitVec.toNat remWord).trans remNat
    simp [along, plan, bare, event, scalar, allowed, observe, instructions, evalAddrMode,
      r7, r64, use, State.setPC, State.writeReg64, State.setPState, State.readReg64,
      RegFile.read, RegFile.write, az, ab, ach, rem, remWord, remNat, countNat, an, out, link, found,
      inp, ap, address_add, cursor_iff, -BitVec.toNat_ofNat, -BitVec.toNat_setWidth, -BitVec.toNat_sub]
  all_goals try simp [Nat.not_le.mpr ab]
  all_goals try simp [Nat.le_of_not_gt ab]
  all_goals
    first
    | assumption
    | (rw [aword, ach] <;> rfl)
    | refine ⟨?_, remWord, ?_⟩
      · intro j e hj
        rcases hj with h | h <;> omega
      · rw [aword, ach]

theorem advanceRun (p : Public) (s : State) (off n size : Nat) (acc : Bool)
    (pc : s.pc = site p.entry 42) (cur : Cursor p s off n acc)
    (name : s.regs.regs 4#5 = BitVec.ofNat 64 size) (fits : size ≤ n) (small : n < 2^64) :
    let rows := [bare p 42, bare p 43, bare p 44]
    let t := along p.entry s rows
    plan p.entry rows s t ∧ Indices rows ∧ t.mem = s.mem ∧
      Cursor p t (off+size) (n-size) acc ∧ t.pc = site p.entry (if size = n then 45 else 15) := by
  obtain ⟨inp, rem, out, link, found⟩ := cur
  have nw : BitVec.ofNat 64 n - BitVec.ofNat 64 size = BitVec.ofNat 64 (n-size) := by
    rw [show n = (n-size) + size by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
    congr 1
    omega
  have zeroWord : BitVec.ofNat 64 (n-size) = 0 ↔ size = n := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change n - size = 0 ↔ size = n
    omega
  have ap : address p.span off + BitVec.ofNat 64 size = address p.span (off+size) := address_add p.span off size
  by_cases same : size = n <;>
    simp [along, plan, bare, event, scalar, allowed, observe, instructions, r7, r64, use,
      State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, pc, inp, rem, out, link,
      found, name, nw, zeroWord, same, cursor_iff, ap, Indices, words]
  · exact address_add p.span off n
  · have z : BitVec.ofNat 64 (n-size) ≠ 0#64 := fun h => same (zeroWord.mp h)
    simp [z, cursor_iff, out, link, found]


private theorem eqSize (a b : UInt8) : (a == b) = decide (a.toNat = b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, ← UInt8.toNat_inj]

private theorem scanAcc (acc : Bool) (r : Option Bool) : (r.map (acc || ·)).getD false =
    match r with
    | none => false
    | some found => acc || found := by cases r <;> rfl

theorem scanRun (p : Public) (s : State) (fuel off n : Nat) (acc : Bool)
    (hn : 0 < n) (hf : n ≤ fuel) (small : n < 2^64)
    (pc : s.pc = site p.entry 15) (cur : Cursor p s off n acc)
    (rd : ∀ j, off ≤ j → j < off+n → s.mem.canRead (address p.span j) 1 = true)
    (wr : s.mem.canWrite p.output 8 = true) :
    let bytes := slice s.mem.read8 (address p.span off) n
    ∃ rows t, plan p.entry rows s t ∧ Indices rows ∧ rows.map Prod.snd = scanTrace p fuel off bytes ∧
      t.pc = p.returnPC ∧ span t = 0 ∧
      t.mem = s.mem.write64 p.output (flag (((scan fuel bytes).map (acc || ·)).getD false)) := by
  induction fuel generalizing s off n acc with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    let size := UInt8.ofBitVec (s.mem.read8 (address p.span off))
    let rest := slice s.mem.read8 (address p.span (off+1)) n
    have bs : slice s.mem.read8 (address p.span off) (n+1) = size :: rest := by
      simp only [slice]
      have be : UInt8.ofNat (s.mem.read8 (address p.span off)).toNat = size := by
        apply UInt8.toBitVec_inj.mp
        exact BitVec.ofNat_toNat _ _
      rw [be]
      simp [rest, address, BitVec.ofNat_add, BitVec.add_assoc]
    let head := lengthRows p off n size
    let t := along p.entry s head
    have cl := checkLength p s off n acc pc cur small (rd off (by omega) (by omega))
    change plan p.entry head s t ∧ Indices head ∧ t.mem = s.mem ∧
      t.regs.regs 2#5 = p.output ∧ t.regs.regs 30#5 = p.returnPC ∧
      (if 1 ≤ size.toNat ∧ size.toNat ≤ n then
        t.pc = site p.entry (if size == 6 then 23 else 42) ∧
        Cursor p t (off+1) n acc ∧ t.regs.regs 4#5 = BitVec.ofNat 64 size.toNat
       else t.pc = site p.entry 46) at cl
    obtain ⟨hp, hi, hm, ho, hl, ht⟩ := cl
    by_cases valid : 1 ≤ size.toNat ∧ size.toNat ≤ n
    · rw [if_pos valid] at ht
      obtain ⟨tp, tc, tsz⟩ := ht
      let matched := rest.take size.toNat == protocol
      have cmp : ∃ rows u, plan p.entry rows t u ∧ Indices rows ∧
          rows.map Prod.snd = (if size == 6 then compareName p (off+1) 0 (rest.take 6) protocol else []) ∧
          u.mem = t.mem ∧ u.pc = site p.entry 42 ∧
          u.regs.regs 4#5 = BitVec.ofNat 64 size.toNat ∧ Cursor p u (off+1) n (acc || matched) := by
        by_cases mt : (size == 6) = true
        · have six : size.toNat = 6 := by simpa [eqSize] using mt
          obtain ⟨cr, u, cp, ci, ce, cm, cpc, csz, cc⟩ := compareRun p t (off+1) n 0 acc (by omega)
            (by simpa [mt] using tp) tc (by rw [hm]; intro j hj hj'; exact rd _ (by omega) (by omega))
          have r6 : rest.take 6 = slice s.mem.read8 (address p.span (off+1)) 6 :=
            slice_take _ _ _ _ (by omega)
          rw [hm] at ce cc
          refine ⟨cr, u, cp, ci, ?_, cm, cpc, csz.trans tsz, ?_⟩
          · simpa [mt, r6] using ce
          · simpa [matched, six, r6] using cc
        · have no : matched = false := by
            apply Bool.eq_false_iff.mpr
            intro mh
            have lengths := congrArg List.length (beq_iff_eq.mp mh)
            have ln : size.toNat = 6 := by simpa [rest, sliceLength, Nat.min_eq_left valid.2, protocol] using lengths
            exact mt (by simp [eqSize, ln])
          exact ⟨[], t, rfl, by simp [Indices], by simp [mt], rfl,
            by simpa [mt] using tp, tsz, by simpa [no] using tc⟩
      obtain ⟨cr, u, cp, ci, ce, cm, up, usz, uc⟩ := cmp
      let advance := [bare p 42, bare p 43, bare p 44]
      let v := along p.entry u advance
      obtain ⟨ap, ai, am, ac, vp⟩ := advanceRun p u (off+1) n size.toNat (acc || matched)
        up uc usz valid.2 (by omega)
      change plan p.entry advance u v at ap
      change v.mem = u.mem at am
      have vm : v.mem = s.mem := am.trans (cm.trans hm)
      have zm : ¬ (size == 0) = true := by simp [eqSize]; omega
      have within : ¬rest.length < size.toNat := by simp [rest, sliceLength]; omega
      have dv : 1 ≤ size.toNat ∧ size.toNat ≤ rest.length := by simpa [rest, sliceLength] using valid
      have events :
          (head ++ cr ++ advance).map Prod.snd =
            [readAt p 15 off, event p 16] ++ sites p [17,18,19,20,21,22] ++
              (if size == 6 then compareName p (off+1) 0 (rest.take 6) protocol else []) ++
              sites p [42,43,44] := by
        simp [head, lengthRows, zm, Nat.not_lt.mpr valid.2, ce, advance, readRow, bare, sites]
      by_cases last : size.toNat = n
      · let w := scalar p.entry v 45
        have wp : plan p.entry [bare p 45] v w := by
          simp [plan, bare, observe, instructions, event, allowed, last] at vp ⊢
          exact ⟨vp, rfl⟩
        have wi : Indices [bare p 45] := by simp [Indices, words, bare]
        have wc : Cursor p w (off+1+size.toNat) (n-size.toNat) (acc || matched) := ⟨ac.input, ac.remaining, ac.output, ac.link, ac.acc⟩
        have wm : w.mem = s.mem := vm
        obtain ⟨sp, rp, stat, mem⟩ := finish p w rfl wc.output (wm ▸ wr) wc.link
        have si : Indices (storeRows p) := by simp [Indices, storeRows, bare, outputRow, words]
        have dropEmpty : rest.drop size.toNat = [] := by
          rw [last]
          apply List.drop_eq_nil_of_le
          exact Nat.le_of_eq (sliceLength _ _ _)
        refine ⟨(head ++ cr ++ advance) ++ ([bare p 45] ++ storeRows p), _,
          appendPlan (appendPlan (appendPlan hp cp) ap) (appendPlan wp sp),
          ((hi.append ci).append ai).append (wi.append si), ?_, rp, stat, ?_⟩
        · rw [List.map_append, events, bs]
          simp [scanTrace, zm, within, rest, sliceLength, last, List.map_append, List.append_assoc,
            show (storeRows p).map Prod.snd = store p from rfl, bare, Nat.not_lt.mpr valid.2]
          rfl
        · simpa [bs, scan, dv, dropEmpty, wm, show w.readReg64 r7 = flag (acc || matched) from wc.acc,
            matched] using mem
      · have nextRead : ∀ j, off+1+size.toNat ≤ j → j < off+1+size.toNat+(n-size.toNat) →
            v.mem.canRead (address p.span j) 1 = true := by
          rw [vm]
          intro j h1 h2
          exact rd _ (by omega) (by omega)
        obtain ⟨suffix, w, ep, ei, ee, epc, est, em⟩ :=
          ih v (off+1+size.toNat) (n-size.toNat) (acc || matched) (by omega) (by omega) (by omega)
            (by simpa [last] using vp) ac nextRead (vm ▸ wr)
        have eqDrop : rest.drop size.toNat = slice v.mem.read8 (address p.span (off+1+size.toNat)) (n-size.toNat) := by
          rw [vm]
          simp [rest, slice_drop, address_add]
        refine ⟨(head ++ cr ++ advance) ++ suffix, w,
          appendPlan (appendPlan (appendPlan hp cp) ap) ep, ((hi.append ci).append ai).append ei,
          ?_, epc, est, ?_⟩
        · rw [List.map_append, events, ee, ← eqDrop, bs]
          simp [scanTrace, zm, within, rest, sliceLength, last, List.append_assoc, Nat.not_lt.mpr valid.2]
          rfl
        · change w.mem = v.mem.write64 p.output
              (flag (((scan fuel (slice v.mem.read8 (address p.span (off+1+size.toNat)) (n-size.toNat))).map
                ((acc || matched) || ·)).getD false)) at em
          rw [← eqDrop, vm] at em
          rw [bs, scan, if_pos dv]
          simpa [matched, Option.map_map, Function.comp_def, Bool.or_assoc] using em
    · rw [if_neg valid] at ht
      obtain ⟨suffix, u, sp, si, se, upc, stat, mem⟩ := rejectRun p t ht ho hl (hm ▸ wr)
      refine ⟨head ++ suffix, u, appendPlan hp sp, hi.append si, ?_, upc, stat, ?_⟩
      · by_cases z : (size == 0) = true
        · simp [bs, scanTrace, head, lengthRows, z, se, readRow, bare]
        · have positive : 1 ≤ size.toNat := by simp [eqSize] at z; omega
          have tooLong : n < size.toNat := by omega
          simp [bs, scanTrace, head, lengthRows, z, tooLong, se, readRow, bare, sites, rest, sliceLength]
      · have hv : ¬ (1 ≤ size.toNat ∧ size.toNat ≤ rest.length) := by
          simpa [rest, sliceLength] using valid
        simpa [bs, scan, hv, flag, hm] using mem

end Quic.AlpnLibp2p.ARM64
