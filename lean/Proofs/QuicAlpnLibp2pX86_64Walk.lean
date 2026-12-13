import Proofs.QuicAlpnLibp2pX86_64Steps
import Proofs.QuicAlpnLibp2pReference
import Std.Tactic.BVDecide

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option pp.maxSteps 140

namespace Quic.AlpnLibp2p.X86_64

open X86
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load)

@[simp] theorem cmpB (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, Value.uval, Value.trunc_q]

@[simp] theorem cmpNE (a b : Val) (f : Flags) :
    Cc.eval .ne (Flags.sub .q a b f) = decide (a.toNat ≠ b.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.trunc_q, Value.isZero]
  apply Bool.eq_iff_iff.mpr
  simp [beq_iff_eq, ← BitVec.toNat_inj]
  bv_omega

@[simp] theorem cmpA (a b : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  change (!(Cc.eval .b (Flags.sub .q a b f)) && Cc.eval .ne (Flags.sub .q a b f)) = _
  rw [cmpB, cmpNE]
  by_cases h : b.toNat < a.toNat
  · simp [h, show ¬a.toNat < b.toNat from by omega, show a.toNat ≠ b.toNat from by omega]
  · by_cases h' : a.toNat < b.toNat
    · simp [h, h']
    · simp [h, h', show a.toNat = b.toNat from by omega]

@[simp] theorem cmpNE32 (a b : Val) (f : Flags) :
    Cc.eval .ne (Flags.sub .d a b f) = decide (a.setWidth 32 ≠ b.setWidth 32) := by
  unfold Cc.eval Flags.sub Flags.fromResult Flags.subResult Value.isZero Value.trunc Size.mask
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, ne_eq]
  rw [← Bool.not_eq_true, beq_iff_eq]
  change ¬ (((a-b) &&& 4294967295#64 &&& 4294967295#64) = 0) ↔ ¬ (a.setWidth 32 = b.setWidth 32)
  have once : (a-b) &&& 4294967295#64 &&& 4294967295#64 = ((a-b).setWidth 32).setWidth 64 := by
    rw [BitVec.and_assoc, BitVec.and_self, mask32]
  have sub : (a-b).setWidth 32 = a.setWidth 32 - b.setWidth 32 := by
    simp only [BitVec.sub_eq_add_neg]
    rw [BitVec.setWidth_add _ _ (by decide), BitVec.neg_eq_not_add b,
      BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_not (by decide),
      BitVec.neg_eq_not_add (b.setWidth 32)]
    rfl
  rw [once, sub]
  have nz (x : BitVec 32) : x.setWidth 64 = 0 ↔ x = 0 := by
    rw [← BitVec.toNat_inj, ← BitVec.toNat_inj (x := x)]
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := x.isLt; omega : x.toNat < 2^64)]
  rw [nz]
  bv_omega

@[simp] theorem testE (w : Val) (u : Bool) (f : Flags) :
    Cc.eval .e (Flags.logic .d w u f) = decide (w.setWidth 32 = 0) := by
  unfold Cc.eval Flags.logic Flags.fromResult Value.isZero Value.trunc Size.mask
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  change (w &&& 4294967295#64 = 0) ↔ w.setWidth 32 = 0
  rw [mask32]
  constructor
  · intro h
    have reduced := congrArg (BitVec.setWidth 32) h
    simpa using reduced
  · intro h
    rw [h]
    rfl

@[simp] theorem byteVal32 (a : BitVec 8) : ((a.setWidth 64).setWidth 32) = a.setWidth 32 := by
  simp [BitVec.setWidth_setWidth_of_le]

private theorem shortShift (a : BitVec 8) :
    (a.setWidth 32 <<< 8).setWidth 64 = (a.setWidth 64 <<< 8) := by
  have h : a.toNat <<< 8 < 2^32 := by
    have := a.isLt
    rw [Nat.shiftLeft_eq]
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft]
  rw [Nat.mod_eq_of_lt (by have := a.isLt; omega : a.toNat < 2^32),
    Nat.mod_eq_of_lt (by have := a.isLt; omega : a.toNat < 2^64),
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : a.toNat <<< 8 < 2^64)]

@[simp] theorem widthShift (a b : BitVec 8) :
    ((((((a.setWidth 64).setWidth 32).setWidth 64 <<< 8).setWidth 32).setWidth 64 |||
      b.setWidth 64).setWidth 32).setWidth 64 =
      (a.setWidth 64 <<< 8) ||| b.setWidth 64 := by
  rw [byteVal32, BitVec.setWidth_shiftLeft_of_le (by decide : 32 ≤ 64),
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq, shortShift]
  let v := (a.setWidth 64 <<< 8) ||| b.setWidth 64
  change (v.setWidth 32).setWidth 64 = v
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have ha : (a.setWidth 64 <<< 8).toNat < 2^32 := by
    rw [← shortShift a, BitVec.toNat_setWidth]
    have := (a.setWidth 32 <<< 8).isLt
    omega
  have hb : (b.setWidth 64).toNat < 2^32 := by
    simp only [BitVec.toNat_setWidth]
    have := b.isLt
    omega
  have hv : v.toNat < 2^32 := by
    dsimp only [v]
    rw [BitVec.toNat_or]
    exact Nat.or_lt_two_pow ha hb
  rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (by omega : v.toNat < 2^64)]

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

abbrev Row := Nat × Access

def plan (base : Address) : List Row → Cpu → Cpu → Prop
  | [], s, t => s = t
  | (i, event) :: tail, s, t =>
    s.rip = site base i ∧
      observe (opAt i) s = event ∧
      plan base tail (scalar base s i) t

def along (base : Address) (s : Cpu) (rows : List Row) : Cpu :=
  rows.foldl (fun s row => scalar base s row.1) s

theorem appendPlan {base s t u head tail} (a : plan base head s t)
    (b : plan base tail t u) : plan base (head ++ tail) s u := by
  induction head generalizing s with
  | nil => subst t; exact b
  | cons row rest ih =>
    rcases row with ⟨i, ev⟩
    exact ⟨a.1, a.2.1, ih a.2.2⟩

def bare (p : Public) (i : Nat) : Row := (i, event p i)
def counted (p : Public) : Row := (0, event p 0 (some (p.countPointer, 8)))
def readRow (p : Public) (i off : Nat) : Row := (i, readAt p i off)
def outputRow (p : Public) : Row := (47, event p 47 none (some (p.output, 8)))
def storeRows (p : Public) : List Row := [outputRow p, bare p 48, bare p 49]

theorem planAlong {base rows s t} (h : plan base rows s t) : along base s rows = t := by
  induction rows generalizing s with
  | nil => exact h
  | cons row rest ih =>
    rcases row with ⟨i, e⟩
    exact ih h.2.2

private theorem eqByte (a : BitVec 8) (n : UInt8) :
    (UInt8.ofBitVec a == n) = decide (a.toNat = n.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, ← UInt8.toNat_inj]
  rfl

def Indices (rows : List Row) : Prop := ∀ row ∈ rows, row.1 < offsets.length

theorem Indices.append {a b : List Row} (ha : Indices a) (hb : Indices b) :
    Indices (a ++ b) := by
  intro row h
  rcases List.mem_append.mp h with h | h
  · exact ha row h
  · exact hb row h

def flag (matched : Bool) : BitVec 64 := if matched then 1 else 0

structure Cursor (p : Public) (s : Cpu) (off n : Nat) (matched : Bool) : Prop where
  input : s.regs.rdi = address p.span off
  remaining : s.regs.r8 = BitVec.ofNat 64 n
  output : s.regs.rdx = p.output
  link : s.regs.rsp = p.stack
  acc : s.regs.rax = flag matched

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

private theorem cursor_iff (p : Public) (s : Cpu) (off n : Nat) (matched : Bool) :
    Cursor p s off n matched ↔
      s.regs.rdi = address p.span off ∧ s.regs.r8 = BitVec.ofNat 64 n ∧
      s.regs.rdx = p.output ∧ s.regs.rsp = p.stack ∧ s.regs.rax = flag matched :=
  ⟨fun h => ⟨h.input, h.remaining, h.output, h.link, h.acc⟩,
    fun ⟨i,n,o,l,a⟩ => ⟨i,n,o,l,a⟩⟩

theorem loadCompare (p : Public) (s : Cpu) (off n i : Nat) (acc : Bool)
    (hi : i < 6) (pc : s.rip = site p.entry (23 + 3*i)) (cur : Cursor p s off n acc) :
    let expected := protocol[i]'(by exact hi)
    let byte := UInt8.ofBitVec (s.mem.read (address p.span (off+i)))
    let rows := [readRow p (23+3*i) (off+i), bare p (24+3*i), bare p (25+3*i)]
    let t := along p.entry s rows
    plan p.entry rows s t ∧ Indices rows ∧ t.mem = s.mem ∧ Cursor p t off n acc ∧
      t.regs.rcx = s.regs.rcx ∧
      t.rip = site p.entry (if byte == expected then 23 + 3*(i+1) else 42) := by
  have ii : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  have ap (j : Nat) : address (address p.span off) j = address p.span (off+j) :=
    address_add p.span off j
  have byteEq (w : BitVec 8) (b : UInt8) : (w.setWidth 32 = b.toBitVec.setWidth 32) ↔
      UInt8.ofBitVec w = b := by
    rw [← UInt8.toBitVec_inj]
    change (w.setWidth 32 = b.toBitVec.setWidth 32) ↔ w = b.toBitVec
    constructor
    · intro h
      have h' := congrArg (BitVec.setWidth 8) h
      simpa using h'
    · exact congrArg (BitVec.setWidth 32)
  have same := byteEq (s.mem.read (address p.span (off + i))) (protocol[i]'hi)
  obtain ⟨inp, remaining, out, stk, found⟩ := cur
  rcases ii with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [protocol, address, BitVec.ofNat_add, BitVec.add_assoc] at same inp
    simp [along, plan, Indices, readRow, readAt, event, bare, offsets, scalar, observe,
      opAt, encodings, Ea.addr, Ea.offset, Regs.get, Regs.set, cursor_iff,
      pc, inp, remaining, out, stk, found, ap, address_add, protocol, ← beq_iff_eq]
    try simp [site, opAt, encodings, offsets, address, BitVec.ofNat_add, BitVec.add_assoc]
    simp only [same]
    try (split <;> rename_i h <;> simp [h, inp])
    all_goals
      try refine ⟨?_, trivial⟩
      intro a e ha
      rcases ha with h | h | h <;> omega

theorem compareRun (p : Public) (s : Cpu) (off n i : Nat) (acc : Bool)
    (hi : i ≤ 6) (pc : s.rip = site p.entry (23 + 3*i))
    (cur : Cursor p s off n acc) :
    let tail := slice s.mem.read (address p.span (off+i)) (6-i)
    let name := protocol.drop i
    ∃ rows t, plan p.entry rows s t ∧ Indices rows ∧ rows.map Prod.snd = compareName p off i tail name ∧
      t.mem = s.mem ∧ t.rip = site p.entry 42 ∧ t.regs.rcx = s.regs.rcx ∧ Cursor p t off n (acc || (tail == name)) := by
  intro tail name
  by_cases done : i = 6
  · subst i
    let t := scalar p.entry s 41
    have head : plan p.entry [bare p 41] s t := by
      simp [plan, bare, observe, opAt, encodings, event, pc, t, site, offsets]
    have idx : Indices [bare p 41] := by simp [Indices, offsets, bare]
    refine ⟨_, t, head, idx, rfl, rfl, rfl, rfl, ?_⟩
    refine ⟨cur.input, cur.remaining, cur.output, cur.link, ?_⟩
    change 1 = flag (acc || tail == name)
    simp [tail, name, flag, slice, protocol]
  · have parti : i < 6 := by omega
    let j := i+1
    let byte := UInt8.ofBitVec (s.mem.read (address p.span (off+i)))
    let expected := protocol[i]'(by exact parti)
    let rows := [readRow p (23+3*i) (off+i), bare p (24+3*i), bare p (25+3*i)]
    let t := along p.entry s rows
    have h := loadCompare p s off n i acc parti pc cur
    change plan p.entry rows s t ∧ Indices rows ∧ t.mem = s.mem ∧ Cursor p t off n acc ∧
      t.regs.rcx = s.regs.rcx ∧
      t.rip = site p.entry (if byte == expected then 23 + 3*j else 42) at h
    obtain ⟨hplan, hidx, hm, hcur, hsize, ht⟩ := h
    have tsplit : tail = byte :: slice s.mem.read (address p.span (off+j)) (6-j) := by
      change slice s.mem.read (address p.span (off+i)) (6-i) = _
      rw [show 6-i = (6-j)+1 by omega]
      simp only [slice]
      have be : UInt8.ofNat (s.mem.read (address p.span (off+i))).toNat = byte := by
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
      refine ⟨rows ++ suffix, u, appendPlan hplan hp, hidx.append hix, ?_, hu.trans hm, uPC, usz.trans hsize, ?_⟩
      · simp [rows, tsplit, nsplit, compareName, equal, he, hm, readRow, bare, sites, j]
      · simpa [tsplit, nsplit, equal, hm] using uc
    · refine ⟨rows, t, hplan, hidx, ?_, hm, by simpa [equal] using ht, hsize, ?_⟩
      · simp [rows, tsplit, nsplit, compareName, equal, readRow, bare, sites]
      · simpa [tsplit, nsplit, equal] using hcur
termination_by 6-i


def ReturnWord (p : Public) (m : Mem) : Prop :=
  ∀ v, (m.writeSize .q p.output v).readSize .q p.stack = p.returnPC

def tailRows (p : Public) : List Row :=
  [outputRow p, bare p 48, (49, event p 49 (some (p.stack, 8)))]

theorem finish (p : Public) (s : Cpu) (pc : s.rip = site p.entry 47)
    (out : s.regs.rdx = p.output) (stk : s.regs.rsp = p.stack)
    (ret : ReturnWord p s.mem) :
    let t := along p.entry s (tailRows p)
    plan p.entry (tailRows p) s t ∧ t.rip = p.returnPC ∧ t.regs.rax = 0 ∧
    t.mem = s.mem.writeSize .q p.output s.regs.rax := by
  simp [along, plan, tailRows, outputRow, bare, event, scalar, logicState, observe, opAt,
    encodings, Ea.addr, Ea.offset, Regs.get, Regs.set, Cpu.undefBit, Oracle.draw, pc, out, stk, ret _]

theorem rejectRun (p : Public) (s : Cpu) (pc : s.rip = site p.entry 46)
    (out : s.regs.rdx = p.output) (stk : s.regs.rsp = p.stack) (ret : ReturnWord p s.mem) :
    ∃ rows t, plan p.entry rows s t ∧ Indices rows ∧ rows.map Prod.snd = reject p ∧
      t.rip = p.returnPC ∧ t.regs.rax = 0 ∧ t.mem = s.mem.writeSize .q p.output 0 := by
  let u := scalar p.entry s 46
  have head : plan p.entry [bare p 46] s u := by
    simp [plan, bare, observe, opAt, encodings, event, pc, u]
  obtain ⟨h, pc', status, mem⟩ := finish p u rfl out stk ret
  refine ⟨bare p 46 :: tailRows p, _, appendPlan head h, ?_, rfl, pc', status, mem⟩
  simp [Indices, tailRows, bare, outputRow, offsets]

def lengthRows (p : Public) (off n : Nat) (size : UInt8) : List Row :=
  [readRow p 14 off, bare p 15, bare p 16] ++
    if size == 0 then [] else [bare p 17, bare p 18, bare p 19, bare p 20] ++
      if n < size.toNat then [] else [bare p 21, bare p 22]

theorem checkLength (p : Public) (s : Cpu) (off n : Nat) (acc : Bool)
    (pc : s.rip = site p.entry 14) (cur : Cursor p s off (n+1) acc) (small : n+1 < 2^64) :
    let size := UInt8.ofBitVec (s.mem.read (address p.span off))
    let rows := lengthRows p off n size
    let t := along p.entry s rows
    plan p.entry rows s t ∧ Indices rows ∧ t.mem = s.mem ∧
      t.regs.rdx = p.output ∧ t.regs.rsp = p.stack ∧
      (if 1 ≤ size.toNat ∧ size.toNat ≤ n then
        t.rip = site p.entry (if size == 6 then 23 else 42) ∧
        Cursor p t (off+1) n acc ∧ t.regs.rcx = BitVec.ofNat 64 size.toNat
       else t.rip = site p.entry 46) := by
  let byte := s.mem.read (address p.span off)
  obtain ⟨inp, rem, out, stk, found⟩ := cur
  have remWord : BitVec.ofNat 64 (n+1) - 1#64 = BitVec.ofNat 64 n := by
    rw [BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ (1#64)
  have remNat : (BitVec.ofNat 64 n).toNat = n := by simp [Nat.mod_eq_of_lt (show n < 2^64 by omega)]
  have byteZero : byte.setWidth 32 = 0#32 ↔ byte.toNat = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 32)]
    rfl
  have byteSix : byte.setWidth 32 = 6#32 ↔ byte.toNat = 6 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 32)]
    rfl
  have bytePos : 1 ≤ byte.toNat ↔ byte.toNat ≠ 0 := by omega
  have byteWord : byte.setWidth 64 = BitVec.ofNat 64 byte.toNat := by
    rw [← BitVec.toNat_inj, byteNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := byte.isLt; omega)]
  by_cases zero : byte.toNat = 0 <;> by_cases over : n < byte.toNat <;> by_cases six : byte.toNat = 6
  all_goals try omega
  all_goals
    have bound : byte.toNat ≤ n ↔ ¬n < byte.toNat := by omega
    simp only [byte] at zero over six byteZero byteSix bytePos byteWord bound
    try rw [six] at over
    simp [along, plan, lengthRows, readRow, readAt, bare, event, scalar, observe, logicState,
      opAt, encodings, Ea.addr, Ea.offset, Regs.get, Regs.set, Cpu.undefBit, Oracle.draw,
      pc, inp, rem, out, stk, found, eqByte, remWord, remNat, address_add, cursor_iff,
      byteZero, byteSix, bytePos, bound, zero, over, six, Indices, offsets,
      -BitVec.toNat_ofNat, -BitVec.toNat_setWidth, -BitVec.toNat_sub]
  all_goals try simp only [propext byteZero, propext byteSix]
  all_goals try simp [zero, six]
  all_goals try simp [Nat.not_le.mpr over]
  all_goals try simp [Nat.le_of_not_gt over]
  all_goals try
    simp [cursor_iff, inp, out, stk, found, remWord, eqByte, zero, over, six, byteZero, byteSix] <;> done
  all_goals try
    constructor <;> first | assumption | rfl | (rw [byteWord, six] <;> rfl) <;> done
  all_goals try
    refine ⟨?_, remWord, ?_⟩
    · intro j e h
      rcases h with h | h <;> omega
    · rw [byteWord, six]
  all_goals first
    | exact byteWord
    | (rw [byteWord, six] <;> rfl)
    | (intro j e h; first
       | rcases h with h | h <;> omega
       | rcases h with h | h | h | h | h | h | h | h | h <;> omega)

theorem advanceRun (p : Public) (s : Cpu) (off n size : Nat) (acc : Bool)
    (pc : s.rip = site p.entry 42) (cur : Cursor p s off n acc)
    (name : s.regs.rcx = BitVec.ofNat 64 size) (fits : size ≤ n) (small : n < 2^64) :
    let rows := [bare p 42, bare p 43, bare p 44]
    let t := along p.entry s rows
    plan p.entry rows s t ∧ Indices rows ∧ t.mem = s.mem ∧
      Cursor p t (off+size) (n-size) acc ∧ t.rip = site p.entry (if size = n then 45 else 14) := by
  obtain ⟨inp, rem, out, stk, found⟩ := cur
  have nw : BitVec.ofNat 64 n - BitVec.ofNat 64 size = BitVec.ofNat 64 (n-size) := by
    rw [show n = (n-size) + size by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
    congr 1
    omega
  have nn : (BitVec.ofNat 64 n).toNat = n := by simp [Nat.mod_eq_of_lt small]
  have sn : (BitVec.ofNat 64 size).toNat = size := by simp [Nat.mod_eq_of_lt (show size < 2^64 by omega)]
  have ap (i : Nat) : address p.span off + BitVec.ofNat 64 i = address p.span (off+i) :=
    address_add p.span off i
  by_cases same : size = n <;>
    simp [along, plan, bare, event, scalar, observe, opAt, encodings, Regs.get,
      pc, inp, rem, out, stk, found, name, nw, nn, sn, eq_comm (a := size), same, cursor_iff, ap, Indices, offsets,
      -BitVec.toNat_ofNat]
  all_goals (intro j e h; rcases h with h | h | h <;> omega)

private theorem eqSize (a b : UInt8) : (a == b) = decide (a.toNat = b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, ← UInt8.toNat_inj]

private theorem scanAcc (acc : Bool) (r : Option Bool) : (r.map (acc || ·)).getD false =
    match r with
    | none => false
    | some found => acc || found := by cases r <;> rfl

theorem scanRun (p : Public) (s : Cpu) (fuel off n : Nat) (acc : Bool)
    (hn : 0 < n) (hf : n ≤ fuel) (small : n < 2^64)
    (pc : s.rip = site p.entry 14) (cur : Cursor p s off n acc)
    (ret : ReturnWord p s.mem) :
    let bytes := slice s.mem.read (address p.span off) n
    ∃ rows t, plan p.entry rows s t ∧ Indices rows ∧ rows.map Prod.snd = scanTrace p fuel off bytes ∧
      t.rip = p.returnPC ∧ t.regs.rax = 0 ∧
      t.mem = s.mem.writeSize .q p.output (flag (((scan fuel bytes).map (acc || ·)).getD false)) := by
  induction fuel generalizing s off n acc with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    let size := UInt8.ofBitVec (s.mem.read (address p.span off))
    let rest := slice s.mem.read (address p.span (off+1)) n
    have bs : slice s.mem.read (address p.span off) (n+1) = size :: rest := by
      simp only [slice]
      have be : UInt8.ofNat (s.mem.read (address p.span off)).toNat = size := by
        apply UInt8.toBitVec_inj.mp
        exact BitVec.ofNat_toNat _ _
      rw [be]
      simp [rest, address, BitVec.ofNat_add, BitVec.add_assoc]
    let head := lengthRows p off n size
    let t := along p.entry s head
    have cl := checkLength p s off n acc pc cur small
    change plan p.entry head s t ∧ Indices head ∧ t.mem = s.mem ∧
      t.regs.rdx = p.output ∧ t.regs.rsp = p.stack ∧
      (if 1 ≤ size.toNat ∧ size.toNat ≤ n then
        t.rip = site p.entry (if size == 6 then 23 else 42) ∧
        Cursor p t (off+1) n acc ∧ t.regs.rcx = BitVec.ofNat 64 size.toNat
       else t.rip = site p.entry 46) at cl
    obtain ⟨hp, hi, hm, ho, hl, ht⟩ := cl
    by_cases valid : 1 ≤ size.toNat ∧ size.toNat ≤ n
    · rw [if_pos valid] at ht
      obtain ⟨tp, tc, tsz⟩ := ht
      let matched := rest.take size.toNat == protocol
      have cmp : ∃ rows u, plan p.entry rows t u ∧ Indices rows ∧
          rows.map Prod.snd = (if size == 6 then compareName p (off+1) 0 (rest.take 6) protocol else []) ∧
          u.mem = t.mem ∧ u.rip = site p.entry 42 ∧
          u.regs.rcx = BitVec.ofNat 64 size.toNat ∧ Cursor p u (off+1) n (acc || matched) := by
        by_cases mt : (size == 6) = true
        · have six : size.toNat = 6 := by simpa [eqSize] using mt
          obtain ⟨cr, u, cp, ci, ce, cm, cpc, csz, cc⟩ := compareRun p t (off+1) n 0 acc (by omega)
            (by simpa [mt] using tp) tc
          have r6 : rest.take 6 = slice s.mem.read (address p.span (off+1)) 6 :=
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
            [readAt p 14 off, event p 15, event p 16] ++ sites p [17,18,19,20,21,22] ++
              (if size == 6 then compareName p (off+1) 0 (rest.take 6) protocol else []) ++
              sites p [42,43,44] := by
        simp [head, lengthRows, zm, Nat.not_lt.mpr valid.2, ce, advance, readRow, bare, sites]
      by_cases last : size.toNat = n
      · let w := scalar p.entry v 45
        have wp : plan p.entry [bare p 45] v w := by
          simp [plan, bare, observe, opAt, encodings, event, last] at vp ⊢
          exact ⟨vp, rfl⟩
        have wi : Indices [bare p 45] := by simp [Indices, offsets, bare]
        have wc : Cursor p w (off+1+size.toNat) (n-size.toNat) (acc || matched) := ⟨ac.input, ac.remaining, ac.output, ac.link, ac.acc⟩
        have wm : w.mem = s.mem := vm
        obtain ⟨sp, rp, stat, mem⟩ := finish p w rfl wc.output wc.link (wm ▸ ret)
        have si : Indices (tailRows p) := by simp [Indices, tailRows, bare, outputRow, offsets]
        have dropEmpty : rest.drop size.toNat = [] := by
          rw [last]
          apply List.drop_eq_nil_of_le
          exact Nat.le_of_eq (sliceLength _ _ _)
        refine ⟨(head ++ cr ++ advance) ++ ([bare p 45] ++ tailRows p), _,
          appendPlan (appendPlan (appendPlan hp cp) ap) (appendPlan wp sp),
          ((hi.append ci).append ai).append (wi.append si), ?_, rp, stat, ?_⟩
        · rw [List.map_append, events, bs]
          simp [scanTrace, zm, within, rest, sliceLength, last, List.map_append, List.append_assoc,
            show (tailRows p).map Prod.snd = store p from rfl, bare, Nat.not_lt.mpr valid.2]
          rfl
        · simpa [bs, scan, dv, dropEmpty, wm, show w.regs.rax = flag (acc || matched) from wc.acc,
            matched] using mem
      · obtain ⟨suffix, w, ep, ei, ee, epc, est, em⟩ :=
          ih v (off+1+size.toNat) (n-size.toNat) (acc || matched) (by omega) (by omega) (by omega)
            (by simpa [last] using vp) ac (vm ▸ ret)
        have eqDrop : rest.drop size.toNat = slice v.mem.read (address p.span (off+1+size.toNat)) (n-size.toNat) := by
          rw [vm]
          simp [rest, slice_drop, address_add]
        refine ⟨(head ++ cr ++ advance) ++ suffix, w,
          appendPlan (appendPlan (appendPlan hp cp) ap) ep, ((hi.append ci).append ai).append ei,
          ?_, epc, est, ?_⟩
        · rw [List.map_append, events, ee, ← eqDrop, bs]
          simp [scanTrace, zm, within, rest, sliceLength, last, List.append_assoc, Nat.not_lt.mpr valid.2]
          rfl
        · change w.mem = v.mem.writeSize .q p.output
              (flag (((scan fuel (slice v.mem.read (address p.span (off+1+size.toNat)) (n-size.toNat))).map
                ((acc || matched) || ·)).getD false)) at em
          rw [← eqDrop, vm] at em
          rw [bs, scan, if_pos dv]
          simpa [matched, Option.map_map, Function.comp_def, Bool.or_assoc] using em
    · rw [if_neg valid] at ht
      obtain ⟨suffix, u, sp, si, se, upc, stat, mem⟩ := rejectRun p t ht ho hl (hm ▸ ret)
      refine ⟨head ++ suffix, u, appendPlan hp sp, hi.append si, ?_, upc, stat, ?_⟩
      · by_cases z : (size == 0) = true
        · simp [bs, scanTrace, head, lengthRows, z, se, readRow, bare]
        · have positive : 1 ≤ size.toNat := by simp [eqSize] at z; omega
          have tooLong : n < size.toNat := by omega
          simp [bs, scanTrace, head, lengthRows, z, tooLong, se, readRow, bare, sites, rest, sliceLength]
      · have hv : ¬ (1 ≤ size.toNat ∧ size.toNat ≤ rest.length) := by
          simpa [rest, sliceLength] using valid
        simpa [bs, scan, hv, flag, hm] using mem


def guards (p : Public) : Bool :=
  decide (4 ≤ p.extent ∧ p.extent ≤ 65535)

def entryRows (p : Public) : List Row :=
  counted p :: [bare p 1, bare p 2, bare p 3] ++
    if p.extent < 4 then [] else [bare p 4, bare p 5]

theorem checkEntry (os : OS) (l : Load os.profile) (s : Cpu) (entry : Loaded os l s) :
    let p := key (os := os) l s
    let t := along p.entry s (entryRows p)
    plan p.entry (entryRows p) s t ∧ t.mem = s.mem ∧
      t.regs.rdi = p.span ∧ t.regs.rdx = p.output ∧
      t.regs.r8 = extent s ∧ t.regs.rax = 0 ∧ t.regs.rsp = p.stack ∧
      t.rip = site p.entry (if guards p then 6 else 46) := by
  let p := key (os := os) l s
  let n := extent s
  have he : p.extent = n.toNat := rfl
  have hcount : s.mem.readSize .q s.regs.rsi = n := rfl
  have pc : s.rip = site p.entry 0 := by simpa [p, key, site, offsets, address] using entry.pc
  have hp : s.regs.rsi = p.countPointer := rfl
  have hout : s.regs.rdx = p.output := rfl
  have hspan : s.regs.rdi = p.span := rfl
  have hstk : s.regs.rsp = p.stack := rfl
  rw [hp] at hcount
  change plan p.entry (entryRows p) s (along p.entry s (entryRows p)) ∧
    (along p.entry s (entryRows p)).mem = s.mem ∧
    (along p.entry s (entryRows p)).regs.rdi = p.span ∧
    (along p.entry s (entryRows p)).regs.rdx = p.output ∧
    (along p.entry s (entryRows p)).regs.r8 = n ∧
    (along p.entry s (entryRows p)).regs.rax = 0 ∧
    (along p.entry s (entryRows p)).regs.rsp = p.stack ∧
    (along p.entry s (entryRows p)).rip = site p.entry (if guards p then 6 else 46)
  by_cases hs : n.toNat < 4 <;> by_cases hl : 65535 < n.toNat
  all_goals
    have h1 : 4 ≤ n.toNat ↔ ¬n.toNat < 4 := by omega
    have h2 : n.toNat ≤ 65535 ↔ ¬ 65535 < n.toNat := by omega
    simp [entryRows, along, plan, guards, counted, bare, event, scalar, observe, opAt, encodings,
      logicState, Ea.addr, Ea.offset, Regs.get, Regs.set, Cpu.undefBit, Oracle.draw,
      pc, hcount, hp, hout, hspan, hstk, he, hs, hl, h1, h2]

def validationRows (p : Public) : List Row :=
  [readRow p 6 0, readRow p 7 1, bare p 8, bare p 9, bare p 10, bare p 11, bare p 12]

theorem checkValidation (p : Public) (s : Cpu)
    (pc : s.rip = site p.entry 6) (input : s.regs.rdi = p.span)
    (out : s.regs.rdx = p.output) (stk : s.regs.rsp = p.stack)
    (zero : s.regs.rax = 0) (extentEq : s.regs.r8.toNat = p.extent) (small : 4 ≤ p.extent) :
    let hi := UInt8.ofBitVec (s.mem.read (address p.span 0))
    let lo := UInt8.ofBitVec (s.mem.read (address p.span 1))
    let t := along p.entry s (validationRows p)
    plan p.entry (validationRows p) s t ∧ t.mem = s.mem ∧ t.regs.rdx = p.output ∧
      t.regs.rax = 0 ∧ t.regs.rsp = p.stack ∧ t.regs.rdi = p.span ∧
      t.regs.r8 = BitVec.ofNat 64 (p.extent-2) ∧
      t.rip = site p.entry (if uint16 hi lo = p.extent - 2 then 13 else 46) := by
  let w := s.regs.r8
  have hsub : w - 2#64 = BitVec.ofNat 64 (p.extent-2) := by
    have h' : w = BitVec.ofNat 64 ((p.extent - 2) + 2) := by
      rw [show p.extent - 2 + 2 = p.extent by omega, ← extentEq]
      exact (BitVec.ofNat_toNat 64 w).symm
    rw [h', BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ (2#64)
  have hLen : p.extent - 2 < 2^64 := by have h := w.isLt; omega
  have hsubNat : (w - 2#64).toNat = p.extent - 2 := by
    rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLen]
  have he : p.span + 1#64 = address p.span 1 := rfl
  have h0 : address p.span 0 = p.span := by simp [address]
  have shiftOr (a b : BitVec 8) : (a.setWidth 32 <<< 8).setWidth 64 ||| b.setWidth 64 =
      (a.setWidth 64 <<< 8) ||| b.setWidth 64 := by rw [shortShift]
  have hsn : (s.regs.r8 - 2#64).toNat = p.extent-2 := hsubNat
  by_cases same : uint16 (UInt8.ofBitVec (s.mem.read (address p.span 0)))
      (UInt8.ofBitVec (s.mem.read (address p.span 1))) = p.extent - 2
  all_goals
    rw [h0] at same
    simp [plan, along, validationRows, readRow, readAt, bare, event, scalar, shiftState, logicState,
      observe, opAt, encodings, Ea.addr, Ea.offset, Regs.get, Regs.set, Cpu.undefBit, Oracle.draw,
      pc, input, out, stk, zero, extentEq, hsubNat, widthShift, packed, he, h0, same,
      -BitVec.toNat_setWidth, -BitVec.toNat_sub, -BitVec.toNat_or, -BitVec.toNat_shiftLeft]
  all_goals
    simp [shiftOr, packed, hsn, same, -BitVec.toNat_setWidth, -BitVec.toNat_or, -BitVec.toNat_shiftLeft]
    exact hsub

end Quic.AlpnLibp2p.X86_64
