import Proofs.QuicSigalgsOkX86_64Steps

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
set_option pp.maxSteps 160

namespace Quic.SigalgsOk.X86_64
open X86
open Quic.Baseline (Address)

@[simp] theorem widthAt0 : width 0 = 3 := rfl
@[simp] theorem widthAt3 : width 3 = 2 := rfl
@[simp] theorem widthAt5 : width 5 = 4 := rfl
@[simp] theorem widthAt9 : width 9 = 2 := rfl
@[simp] theorem widthAt11 : width 11 = 7 := rfl
@[simp] theorem widthAt18 : width 18 = 2 := rfl
@[simp] theorem widthAt20 : width 20 = 7 := rfl
@[simp] theorem widthAt27 : width 27 = 2 := rfl
@[simp] theorem widthAt29 : width 29 = 3 := rfl
@[simp] theorem widthAt32 : width 32 = 4 := rfl
@[simp] theorem widthAt36 : width 36 = 3 := rfl
@[simp] theorem widthAt39 : width 39 = 2 := rfl
@[simp] theorem widthAt41 : width 41 = 4 := rfl
@[simp] theorem widthAt45 : width 45 = 3 := rfl
@[simp] theorem widthAt48 : width 48 = 2 := rfl
@[simp] theorem widthAt50 : width 50 = 4 := rfl
@[simp] theorem widthAt54 : width 54 = 3 := rfl
@[simp] theorem widthAt57 : width 57 = 4 := rfl
@[simp] theorem widthAt61 : width 61 = 3 := rfl
@[simp] theorem widthAt64 : width 64 = 2 := rfl
@[simp] theorem widthAt66 : width 66 = 3 := rfl
@[simp] theorem widthAt69 : width 69 = 2 := rfl
@[simp] theorem widthAt71 : width 71 = 4 := rfl
@[simp] theorem widthAt75 : width 75 = 2 := rfl
@[simp] theorem widthAt77 : width 77 = 2 := rfl
@[simp] theorem widthAt79 : width 79 = 5 := rfl
@[simp] theorem widthAt84 : width 84 = 3 := rfl
@[simp] theorem widthAt87 : width 87 = 2 := rfl
@[simp] theorem widthAt89 : width 89 = 1 := rfl

private theorem qMask (a : Address) : a &&& 18446744073709551615#64 = a :=
  BitVec.and_allOnes

@[simp] theorem compareExpectedTag (a b : Address) (f : Flags) :
    Cc.ne.eval (Flags.sub .q a b f) = decide (a.toNat ≠ b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval, Flags.sub, Flags.subResult, Flags.fromResult, Value.isZero,
    Value.trunc, Size.mask, qMask, ← BitVec.toNat_inj, qMask]
  have ha := a.isLt
  have hb := b.isLt
  omega

@[simp] theorem compareBelow (a b : Address) (f : Flags) :
    Cc.b.eval (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, Value.uval, Value.trunc, Size.mask, qMask]

@[simp] theorem byteDword (a : BitVec 8) : dword (a.setWidth 64) = a.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [dword, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [Nat.and_two_pow_sub_one_eq_mod (n := 32)]
  have hi := a.isLt
  simp only [BitVec.toNat_setWidth, Nat.reducePow]
  omega

@[simp] theorem compareAbove (a b : Address) (f : Flags) :
    Cc.a.eval (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  have hv : Cc.a.eval (Flags.sub .q a b f) =
      (!Cc.b.eval (Flags.sub .q a b f) && Cc.ne.eval (Flags.sub .q a b f)) := by
    simp [Cc.eval]
  rw [hv]
  rw [compareBelow, compareExpectedTag]
  by_cases h : a.toNat < b.toNat
  · have hn : ¬ b.toNat < a.toNat := by omega
    simp [h, hn]
  · by_cases he : a.toNat = b.toNat
    · simp [he]
    · have hg : b.toNat < a.toNat := by omega
      simp [h, he, hg]

@[simp] theorem compareByteNE (a : BitVec 8) (b : Nat) (hb : b < 256) (f : Flags) :
    Cc.ne.eval (Flags.sub .d (a.setWidth 64) (BitVec.ofNat 64 b) f) =
      decide (a.toNat ≠ b) := by
  change (!(_ == 0)) = _
  have ha := a.isLt
  simp only [Flags.subResult, Value.trunc, Size.mask, BitVec.toNat_setWidth]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj,
    BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth]
  simp [ne_eq, ← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_setWidth]
  rw [Nat.and_two_pow_sub_one_eq_mod (n := 32), Nat.and_two_pow_sub_one_eq_mod (n := 32)]
  omega

@[simp] theorem compareByteEQ (a : BitVec 8) (b : Nat) (hb : b < 256) (f : Flags) :
    Cc.e.eval (Flags.sub .d (a.setWidth 64) (BitVec.ofNat 64 b) f) =
      decide (a.toNat = b) := by
  have he : Cc.e.eval (Flags.sub .d (a.setWidth 64) (BitVec.ofNat 64 b) f) =
      (!Cc.ne.eval (Flags.sub .d (a.setWidth 64) (BitVec.ofNat 64 b) f)) := by
    simp [Cc.eval]
  rw [he]
  rw [compareByteNE a b hb f]
  by_cases h : a.toNat = b <;> simp [h]

@[simp] theorem parityNE (n : Address) (u : Bool) (f : Flags) :
    Cc.ne.eval (Flags.logic .q (n &&& 1) u f) = decide (n.toNat % 2 ≠ 0) := by
  rw [show n &&& 1 = BitVec.ofNat 64 (n.toNat % 2) by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_and]
    omega]
  simp [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask,
    ← BitVec.toNat_inj, qMask]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_zero,
    Bool.not_eq_true', decide_eq_false_iff_not]
  omega

@[simp] private theorem byteNat (a : BitVec 8) : (a.setWidth 64).toNat = a.toNat := by
  have h := a.isLt
  simp [BitVec.toNat_setWidth]
  omega

private theorem dwordNat (v : Address) : (dword v).toNat = v.toNat % 2^32 := by
  simp only [dword, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [Nat.and_two_pow_sub_one_eq_mod (n := 32)]

@[simp] theorem x86Packed (a b : BitVec 8) :
    (dword (dword (dword (a.setWidth 64 <<< 8)) ||| b.setWidth 64)).toNat =
      uint16 (UInt8.ofBitVec a) (UInt8.ofBitVec b) := by
  have ha := a.isLt
  have hb := b.isLt
  have e0 : a.toNat <<< 8 < 2 ^ 32 := by simp [Nat.shiftLeft_eq]; omega
  have e1 : a.toNat <<< 8 < 2 ^ 64 := by omega
  rw [dwordNat, BitVec.toNat_or, dwordNat, dwordNat, BitVec.toNat_shiftLeft, byteNat, byteNat,
    Nat.mod_eq_of_lt e1, Nat.mod_eq_of_lt e0, Nat.mod_eq_of_lt e0,
    ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]
  simp [uint16, UInt8.toNat]
  omega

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

def plan (base : Address) : List Row → Cpu → Cpu → Prop
  | [], s, t => s = t
  | (i, event) :: tail, s, t =>
    s.rip = address base offsets[i]! ∧
      (((encodings[i]?).map Prod.snd).map (fun instr => observe instr s)) = some event ∧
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
def outputRow (p : Public) : Row := (26, event p 26 none (some (p.output, 8)))
def storeRows (p : Public) : List Row := [outputRow p, bare p 27, ((28, event p 28 (some (p.stack, 8))) : Row)]

theorem memoryOther (m : Mem) (p q v : Address) (n : Nat)
    (apart : ∀ i, i < n → q ≠ address p i) : (m.writeN p v n).read q = m.read q := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    rw [ih]
    · apply Mem.read_write_ne
      simpa [address] using apart 0 (by omega)
    · intro i hi
      have eq : address (p + 1) i = address p (i+1) := by
        simp [address, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64]
      rw [eq]
      exact apart (i+1) (by omega)

theorem wordOther (m : Mem) (a b v : Address)
    (apart : ∀ j < 8, ∀ i < 8, address a j ≠ address b i) :
    (m.writeSize .q b v).readSize .q a = m.readSize .q a := by
  apply Mem.readN_congr
  intro j hj
  apply memoryOther
  intro i hi
  exact apart j hj i hi

theorem finish (p : Public) (s : Cpu) (hp : s.rip = address p.entry 84)
    (ho : s.regs.rdx = p.output) (sp : s.regs.rsp = p.stack)
    (ret : s.mem.readSize .q p.stack = p.returnPC)
    (separate : ∀ i < 8, ∀ j < 8, address p.stack i ≠ address p.output j) :
    let t := along p.entry s (storeRows p)
    plan p.entry (storeRows p) s t ∧ t.rip = p.returnPC ∧ t.regs.rax = 0 ∧
    t.regs.rsp = p.stack + 8 ∧ t.mem = s.mem.writeSize .q p.output s.regs.rax := by
  have keep : (s.mem.writeSize .q p.output s.regs.rax).readSize .q p.stack = p.returnPC :=
    (wordOther _ _ _ _ separate).trans ret
  simp [along, plan, bare, outputRow, storeRows, scalar, observe, event, hp, ho, sp, keep,
    address, offsets, encodings, Ea.addr, Ea.offset, atPC, Regs.set, Regs.get, write, publish,
    returned, logical, Cpu.undefBit, Scale.toVal]

def scanHead (p : Public) (k : Nat) (hi lo : UInt8) : List Row :=
  [bare p 15, readRow p 16 (k+2), readRow p 17 (k+2+1), bare p 18, bare p 19] ++
  (if hi == 4 then [bare p 20, bare p 21] else []) ++
  (if hi == 4 && lo == 3 then [bare p 25] else [bare p 22, bare p 23])

structure ScanStart (p : Public) (s : Cpu) (k n : Nat) : Prop where
  pc : s.rip = address p.entry 50
  input : s.regs.rdi = address p.span k
  count : s.regs.r8 = BitVec.ofNat 64 n
  output : s.regs.rdx = p.output
  link : s.regs.rsp = p.stack
  noMatch : s.regs.rax = 0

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

theorem checkScanHead (p : Public) (s : Cpu) (k n : Nat)
    (hs : ScanStart p s k (n+2)) (hn : n + 2 < 2^64) :
    let hi := UInt8.ofBitVec (s.mem.read (address p.span (k+2)))
    let lo := UInt8.ofBitVec (s.mem.read (address p.span (k+2+1)))
    let rows := scanHead p k hi lo
    let t := along p.entry s rows
    plan p.entry rows s t ∧ t.mem = s.mem ∧ t.regs.rdx = p.output ∧
      t.regs.rsp = p.stack ∧
      (if hi == 4 && lo == 3 then
        t.rip = address p.entry 84 ∧ t.regs.rax = 1
       else if n = 0 then t.rip = address p.entry 77 ∧ t.regs.rax = 0
       else ScanStart p t (k+2) n) := by
  let a := s.mem.read (address p.span (k+2))
  let b := s.mem.read (address p.span (k+2+1))
  have ap : address p.span k + 2#64 = address p.span (k+2) := address_add p.span k 2
  have bp : address p.span (k+2) + 1#64 = address p.span (k+2+1) := address_add p.span (k+2) 1
  have add0 (q : Address) : address q 0 = q := by simp [address]
  have add1 (q : Address) : q + 1#64 = address q 1 := rfl
  obtain ⟨pc, cursor, remaining, out, lr, result⟩ := hs
  have lengthWord : (BitVec.ofNat 64 (n+2)).toNat = n+2 := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have remainingWord : BitVec.ofNat 64 (n+2) - 2 = BitVec.ofNat 64 n := by
    rw [BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ (2#64)
  have am : a.toNat % 18446744073709551616 = a.toNat := by
    have h := a.isLt
    omega
  have bm : b.toNat % 18446744073709551616 = b.toNat := by
    have h := b.isLt
    omega
  change plan p.entry (scanHead p k (UInt8.ofBitVec a) (UInt8.ofBitVec b)) s _ ∧ _
  have haCMP (f : Flags) :
      Cc.ne.eval (Flags.sub .d (a.setWidth 64) 4 f) = decide (a.toNat ≠ 4) :=
    compareByteNE a 4 (by decide) f
  have hbCMP (f : Flags) :
      Cc.e.eval (Flags.sub .d (b.setWidth 64) 3 f) = decide (b.toNat = 3) :=
    compareByteEQ b 3 (by decide) f
  by_cases ha : a.toNat = 4 <;> by_cases hb : b.toNat = 3 <;> by_cases hz : n = 0
  all_goals
    simp [a, b, along, plan, scanHead, bare, readRow, readAt, event, scalar, branch, observe,
      encodings, offsets, Ea.addr, Ea.offset, Scale.toVal, write, cmp, subtract, byteWord,
      atPC, Regs.set, Regs.get, eqByte, pc, cursor, remaining, out, lr, result, haCMP, hbCMP,
      remainingWord, lengthWord, ap, bp, add0, add1, address_add, ha, hb, hz, am, bm, ScanStart,
      -BitVec.toNat_ofNat, -BitVec.toNat_setWidth]
  all_goals first | rfl | exact ⟨rfl, rfl, remainingWord, rfl, rfl, rfl⟩


def Indices (rows : List Row) : Prop := ∀ row ∈ rows, row.1 < encodings.length

theorem Indices.append {a b : List Row} (ha : Indices a) (hb : Indices b) :
    Indices (a ++ b) := by
  intro row h
  rcases List.mem_append.mp h with h | h
  · exact ha row h
  · exact hb row h

private theorem scanIndices (p : Public) (k : Nat) (hi lo : UInt8) :
    Indices (scanHead p k hi lo) := by
  by_cases ha : hi == 4 <;> by_cases hb : lo == 3 <;>
    simp [Indices, scanHead, ha, hb, bare, readRow, encodings]

theorem storeIndices (p : Public) : Indices (storeRows p) := by
  simp [Indices, storeRows, outputRow, bare, encodings]

theorem scan (p : Public) (s : Cpu) (k n : Nat) (hs : ScanStart p s k n)
    (positive : 0 < n) (even : n % 2 = 0) (fits : k+2+n ≤ p.extent)
    (bound : n < 2^64)
    (returnWord : s.mem.readSize .q p.stack = p.returnPC)
    (separate : ∀ i < 8, ∀ j < 8, address p.stack i ≠ address p.output j) :
    let bytes := slice s.mem.read (address p.span (k+2)) n
    ∃ rows t, plan p.entry rows s t ∧ Indices rows ∧ rows.map Prod.snd = scanTrace p (k+2) bytes ∧
      t.rip = p.returnPC ∧ t.regs.rax = 0 ∧ t.regs.rsp = p.stack + 8 ∧
      t.mem = s.mem.writeSize .q p.output (if containsP256 bytes then 1 else 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n-2, by omega⟩
  let hi := UInt8.ofBitVec (s.mem.read (address p.span (k+2)))
  let lo := UInt8.ofBitVec (s.mem.read (address p.span (k+2+1)))
  let rest := slice s.mem.read (address p.span ((k+2)+2)) m
  have splitBytes : slice s.mem.read (address p.span (k+2)) (m+2) = hi :: lo :: rest := by
    rw [sliceFirst]
    simp [hi, lo, rest, address_add, address]
    simp [BitVec.ofNat_add, BitVec.add_assoc]
  simp only [splitBytes, scanTrace, containsP256]
  let head := scanHead p k hi lo
  let v := along p.entry s head
  have chunk := checkScanHead p s k m hs bound
  change plan p.entry head s v ∧ v.mem = s.mem ∧ v.regs.rdx = p.output ∧
    v.regs.rsp = p.stack ∧ _ at chunk
  obtain ⟨headPlan, mem, out, ret, route⟩ := chunk
  by_cases hm : (hi == 4 && lo == 3) = true
  · rw [if_pos hm] at route
    obtain ⟨body, pc, status, stack, written⟩ := finish p v route.1 out ret (mem ▸ returnWord) separate
    refine ⟨head ++ storeRows p, _, appendPlan headPlan body,
      (scanIndices p k hi lo).append (storeIndices p), ?_, pc, status, stack, ?_⟩
    · simp [head, scanHead, hm, bare, readRow, storeRows, outputRow, store, sites]
      split <;> rfl
    · have value : v.regs.rax = 1 := route.2
      simpa [mem, hm, value] using written
  · rw [if_neg hm] at route
    by_cases hz : m = 0
    · rw [if_pos hz] at route
      let w := scalar p.entry v 24
      have atBranch : v.rip = address p.entry 77 := route.1
      have jumpIndex : Indices [bare p 24] := by simp [Indices, bare, encodings]
      have branch : plan p.entry [bare p 24] v w := by
        simp [plan, bare, event, encodings, offsets, observe, atBranch, w]
      have hw : w.mem = s.mem := by simpa [w, scalar, atPC] using mem
      have hv : w.regs.rax = 0 := route.2
      obtain ⟨body, pc, status, stack, written⟩ := finish p w rfl out ret (hw ▸ returnWord) separate
      refine ⟨head ++ ([bare p 24] ++ storeRows p), _, appendPlan headPlan (appendPlan branch body),
        (scanIndices p k hi lo).append (jumpIndex.append (storeIndices p)),
        ?_, pc, status, stack, ?_⟩
      · simp [head, scanHead, hm, bare, readRow, storeRows, outputRow, store, sites, rest, hz, slice]
        split <;> rfl
      · simpa [hw, hm, hv, hz, rest, slice, containsP256] using written
    · rw [if_neg hz] at route
      obtain ⟨tail, t, tailPlan, valid, events, pc, status, stack, written⟩ :=
        scan p v (k+2) m route (by omega) (by omega) (by omega) (by omega)
          (mem ▸ returnWord) separate
      have bytesEq : slice v.mem.read (address p.span (k+2+2)) m = rest := by simp [rest, mem]
      rw [bytesEq] at events written
      have nonempty : rest.isEmpty = false := by
        cases h : rest with
        | nil =>
          have len := congrArg List.length h
          simp [rest] at len
          contradiction
        | cons a tail => rfl
      refine ⟨head ++ tail, t, appendPlan headPlan tailPlan,
        (scanIndices p k hi lo).append valid, ?_, pc, status, stack, ?_⟩
      · simp [head, scanHead, hm, nonempty, bare, readRow, sites, events]
        split <;> rfl
      · simpa [hm, mem] using written
termination_by n


end Quic.SigalgsOk.X86_64
