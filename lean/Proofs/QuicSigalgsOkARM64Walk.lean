import Proofs.QuicSigalgsOkARM64Steps
import Proofs.QuicSigalgsOkReference
import Std.Tactic.BVDecide

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option pp.maxSteps 140

namespace Quic.SigalgsOk.ARM64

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
  have e : (((a.setWidth 64 <<< 8) ||| b.setWidth 64) : BitVec 64)  = a.setWidth 64 * 256 + b.setWidth 64 := by
    bv_decide
  simp only [e, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, byteNat]
  have ha := a.isLt
  have hb := b.isLt
  simp [UInt8.toNat, uint16]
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
def outputRow (p : Public) : Row := (26, event p 26 none (some (p.output, 8)))
def storeRows (p : Public) : List Row := [outputRow p, bare p 27, bare p 28]

private theorem writePerm (m : Memory) (p a : Address) (v : BitVec 64) :
    (m.write64 p v).perm a = m.perm a := by
  have single (q : Address) (b : BitVec 8) (M : Memory) : (M.write8 q b).perm a = M.perm a := by
    by_cases h : a = q
    · subst a
      cases e : M.cells q with
      | none => simp [Memory.perm, Memory.write8, Memory.rawPerm, e]
      | some cell =>
        obtain ⟨perms, byte⟩ := cell
        cases perms <;> simp [Memory.perm, Memory.write8, Memory.rawPerm, e, Perm.rwx]
    · simp [Memory.perm, Memory.write8, h]
  simp only [Memory.write64, single]

theorem finish (p : Public) (s : State) (hp : s.pc = site p.entry 26)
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


def scanHead (p : Public) (k : Nat) (hi lo : UInt8) : List Row :=
  [bare p 15, readRow p 16 (k+2), readRow p 17 (k+2+1), bare p 18, bare p 19] ++
  (if hi == 4 then [bare p 20, bare p 21] else []) ++
  (if hi == 4 && lo == 3 then [bare p 25] else [bare p 22, bare p 23])

structure ScanStart (p : Public) (s : State) (k n : Nat) : Prop where
  pc : s.pc = site p.entry 15
  input : s.regs.regs 0#5 = address p.span k
  count : s.regs.regs 3#5 = BitVec.ofNat 64 n
  output : s.regs.regs 2#5 = p.output
  link : s.regs.regs 30#5 = p.returnPC
  noMatch : s.regs.regs 7#5 = 0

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

theorem checkScanHead (p : Public) (s : State) (k n : Nat)
    (hs : ScanStart p s k (n+2)) (hn : n + 2 < 2^64)
    (rd0 : s.mem.canRead (address p.span (k+2)) 1 = true)
    (rd1 : s.mem.canRead (address p.span (k+2+1)) 1 = true) :
    let hi := UInt8.ofBitVec (s.mem.read8 (address p.span (k+2)))
    let lo := UInt8.ofBitVec (s.mem.read8 (address p.span (k+2+1)))
    let rows := scanHead p k hi lo
    let t := along p.entry s rows
    plan p.entry rows s t ∧ t.mem = s.mem ∧ t.regs.regs 2#5 = p.output ∧
      t.regs.regs 30#5 = p.returnPC ∧
      (if hi == 4 && lo == 3 then
        t.pc = site p.entry 26 ∧ t.regs.regs 7#5 = 1
       else if n = 0 then t.pc = site p.entry 24 ∧ t.regs.regs 7#5 = 0
       else ScanStart p t (k+2) n) := by
  let a := s.mem.read8 (address p.span (k+2))
  let b := s.mem.read8 (address p.span (k+2+1))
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
  by_cases ha : a.toNat = 4 <;> by_cases hb : b.toNat = 3 <;> by_cases hz : n = 0
  all_goals
    simp [a, b, along, plan, scanHead, bare, readRow, readAt, event, scalar, allowed, observe,
      instructions, evalAddrMode, r7, r64, use, State.setPC, State.writeReg64, State.setPState,
      State.readReg64, RegFile.read, RegFile.write, eqByte, pc, cursor, remaining, out, lr, result,
      remainingWord, lengthWord, ap, bp, add0, add1, address_add, rd0, rd1, ha, hb, hz, am, bm, ScanStart,
      -BitVec.toNat_ofNat, -BitVec.toNat_setWidth]
  all_goals exact ⟨rfl, rfl, remainingWord, out, lr, result⟩


def Indices (rows : List Row) : Prop := ∀ row ∈ rows, row.1 < words.length

theorem Indices.append {a b : List Row} (ha : Indices a) (hb : Indices b) :
    Indices (a ++ b) := by
  intro row h
  rcases List.mem_append.mp h with h | h
  · exact ha row h
  · exact hb row h

private theorem scanIndices (p : Public) (k : Nat) (hi lo : UInt8) :
    Indices (scanHead p k hi lo) := by
  by_cases ha : hi == 4 <;> by_cases hb : lo == 3 <;>
    simp [Indices, scanHead, ha, hb, bare, readRow, words]

private theorem storeIndices (p : Public) : Indices (storeRows p) := by
  simp [Indices, storeRows, outputRow, bare, words]

theorem scan (p : Public) (s : State) (k n : Nat) (hs : ScanStart p s k n)
    (positive : 0 < n) (even : n % 2 = 0) (fits : k+2+n ≤ p.extent)
    (bound : n < 2^64)
    (readable : ∀ i, i < p.extent → s.mem.canRead (address p.span i) 1 = true)
    (writable : s.mem.canWrite p.output 8 = true) :
    let bytes := slice s.mem.read8 (address p.span (k+2)) n
    ∃ rows t, plan p.entry rows s t ∧ Indices rows ∧ rows.map Prod.snd = scanTrace p (k+2) bytes ∧
      t.pc = p.returnPC ∧ span t = 0 ∧
      t.mem = s.mem.write64 p.output (if containsP256 bytes then 1 else 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n-2, by omega⟩
  let hi := UInt8.ofBitVec (s.mem.read8 (address p.span (k+2)))
  let lo := UInt8.ofBitVec (s.mem.read8 (address p.span (k+2+1)))
  let rest := slice s.mem.read8 (address p.span ((k+2)+2)) m
  have splitBytes : slice s.mem.read8 (address p.span (k+2)) (m+2) = hi :: lo :: rest := by
    rw [sliceFirst]
    simp [hi, lo, rest, address_add, address]
    simp [BitVec.ofNat_add, BitVec.add_assoc]
  simp only [splitBytes, scanTrace, containsP256]
  let head := scanHead p k hi lo
  let v := along p.entry s head
  have chunk := checkScanHead p s k m hs bound (readable _ (by omega)) (readable _ (by omega))
  change plan p.entry head s v ∧ v.mem = s.mem ∧ v.regs.regs 2#5 = p.output ∧
    v.regs.regs 30#5 = p.returnPC ∧ _ at chunk
  obtain ⟨headPlan, mem, out, ret, route⟩ := chunk
  by_cases hm : (hi == 4 && lo == 3) = true
  · rw [if_pos hm] at route
    obtain ⟨body, pc, status, written⟩ := finish p v route.1 out (mem ▸ writable) ret
    refine ⟨head ++ storeRows p, _, appendPlan headPlan body,
      (scanIndices p k hi lo).append (storeIndices p), ?_, pc, status, ?_⟩
    · simp [head, scanHead, hm, bare, readRow, storeRows, outputRow, store, sites]
      split <;> rfl
    · have value : v.readReg64 r7 = 1 := route.2
      simpa [mem, hm, value] using written
  · rw [if_neg hm] at route
    by_cases hz : m = 0
    · rw [if_pos hz] at route
      let w := scalar p.entry v 24
      have atBranch : v.pc = site p.entry 24 := route.1
      have jumpIndex : Indices [bare p 24] := by simp [Indices, bare, words]
      have branch : plan p.entry [bare p 24] v w := by
        simp [plan, bare, event, allowed, instructions, observe, atBranch, w]
      have hw : w.mem = s.mem := by simpa [w, scalar, State.setPC] using mem
      have hv : w.readReg64 r7 = 0 := route.2
      obtain ⟨body, pc, status, written⟩ := finish p w rfl out (hw ▸ writable) ret
      refine ⟨head ++ ([bare p 24] ++ storeRows p), _, appendPlan headPlan (appendPlan branch body),
        (scanIndices p k hi lo).append (jumpIndex.append (storeIndices p)),
        ?_, pc, status, ?_⟩
      · simp [head, scanHead, hm, bare, readRow, storeRows, outputRow, store, sites, rest, hz, slice]
        split <;> rfl
      · simpa [hw, hm, hv, hz, rest, slice, containsP256] using written
    · rw [if_neg hz] at route
      obtain ⟨tail, t, tailPlan, valid, events, pc, status, written⟩ :=
        scan p v (k+2) m route (by omega) (by omega) (by omega) (by omega)
          (by simpa [mem] using readable) (by simpa [mem] using writable)
      have bytesEq : slice v.mem.read8 (address p.span (k+2+2)) m = rest := by simp [rest, mem]
      rw [bytesEq] at events written
      have nonempty : rest.isEmpty = false := by
        cases h : rest with
        | nil =>
          have len := congrArg List.length h
          simp [rest] at len
          contradiction
        | cons a tail => rfl
      refine ⟨head ++ tail, t, appendPlan headPlan tailPlan,
        (scanIndices p k hi lo).append valid, ?_, pc, status, ?_⟩
      · simp [head, scanHead, hm, nonempty, bare, readRow, sites, events]
        split <;> rfl
      · simpa [hm, mem] using written
termination_by n


def guards (p : Public) : Bool :=
  decide (4 ≤ p.extent ∧ p.extent ≤ 65535 ∧ p.extent % 2 = 0)

def entryRows (p : Public) : List Row :=
  counted p :: [bare p 1, bare p 2, bare p 3] ++
    if p.extent < 4 then []
    else [bare p 4, bare p 5, bare p 6] ++ if 65535 < p.extent then [] else [bare p 7]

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
      t.pc = site p.entry (if guards p then 8 else 26) := by
  let p := key (os := os) l s
  let n := s.mem.read64 (count s)
  let t := along p.entry s (entryRows p)
  change plan p.entry (entryRows p) s t ∧ t.mem = s.mem ∧
    t.regs.regs 0#5 = p.span ∧ t.regs.regs 2#5 = p.output ∧
    t.regs.regs 3#5 = n ∧ t.regs.regs 7#5 = 0 ∧ t.regs.regs 30#5 = p.returnPC ∧
    t.pc = site p.entry (if guards p then 8 else 26)
  have he : p.extent = n.toNat := rfl
  have hcount : s.mem.read64 (s.regs.regs 1#5) = n := rfl
  have rd : s.mem.canRead (s.regs.regs 1#5) 8 = true := entry.countReadable
  have pc : s.pc = site p.entry 0 := by simpa [p, key, site, address] using entry.pc
  have hp : s.regs.regs 1#5 = p.countPointer := rfl
  rw [hp] at hcount rd
  have hout : s.regs.regs 2#5 = p.output := rfl
  have hspan : s.regs.regs 0#5 = p.span := rfl
  have hr : s.regs.regs 30#5 = p.returnPC := entry.link
  have lo : n[0] = decide (n.toNat % 2 = 1) := by
    rw [← BitVec.getLsbD_eq_getElem (by decide)]
    simp [BitVec.getLsbD]
  by_cases hs : n.toNat < 4 <;> by_cases hl : 65535 < n.toNat <;> by_cases heven : n.toNat % 2 = 0
  all_goals
    have s' : 4 ≤ n.toNat ↔ ¬ n.toNat < 4 := by omega
    have l' : n.toNat ≤ 65535 ↔ ¬ 65535 < n.toNat := by omega
    have e' : n.toNat % 2 = 1 ↔ ¬ n.toNat % 2 = 0 := by omega
    simp [t, entryRows, along, plan, guards, counted, bare, event, scalar, allowed, observe, instructions,
      evalAddrMode, r7, r64, use, State.setPC, State.writeReg64, State.setPState, State.readReg64,
      RegFile.read, RegFile.write, rd, pc, hcount, hp, hout, hspan, hr, he, lo, e', hs, hl, heven,
      s', l', address]

def validationRows (p : Public) : List Row :=
  [readRow p 8 0, readRow p 9 1, bare p 10, bare p 11, bare p 12, bare p 13, bare p 14]

private theorem validationIndices (p : Public) : Indices (validationRows p) := by
  simp [Indices, validationRows, readRow, bare, words]

theorem checkValidation (p : Public) (s : State)
    (pc : s.pc = site p.entry 8) (input : s.regs.regs 0#5 = p.span)
    (out : s.regs.regs 2#5 = p.output) (ret : s.regs.regs 30#5 = p.returnPC)
    (zero : s.regs.regs 7#5 = 0) (extentEq : (s.regs.regs 3#5).toNat = p.extent)
    (small : 4 ≤ p.extent) (rd0 : s.mem.canRead (address p.span 0) 1 = true)
    (rd1 : s.mem.canRead (address p.span 1) 1 = true) :
    let hi := UInt8.ofBitVec (s.mem.read8 (address p.span 0))
    let lo := UInt8.ofBitVec (s.mem.read8 (address p.span 1))
    let t := along p.entry s (validationRows p)
    plan p.entry (validationRows p) s t ∧ t.mem = s.mem ∧ t.regs.regs 2#5 = p.output ∧
      t.regs.regs 7#5 = 0 ∧ t.regs.regs 30#5 = p.returnPC ∧
      if uint16 hi lo = p.extent - 2 then ScanStart p t 0 (p.extent-2)
      else t.pc = site p.entry 26 := by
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
  exact ⟨rfl, input.trans h0.symm, hsub, out, ret, zero⟩

end Quic.SigalgsOk.ARM64
