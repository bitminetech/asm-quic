import Proofs.QuicAlpnLibp2pX86_64Walk

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Quic.AlpnLibp2p.X86_64

open X86
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load)

private theorem entryIndices (p : Public) : Indices (entryRows p) := by
  by_cases hs : p.extent < 4 <;> by_cases hl : 65535 < p.extent <;>
    simp [Indices, entryRows, hs, hl, counted, bare, offsets]

private theorem validationIndices (p : Public) : Indices (validationRows p) := by
  simp [Indices, validationRows, readRow, bare, offsets]

theorem traceSplit (p : Public) :
    trace p = (entryRows p).map Prod.snd ++
      if guards p then (validationRows p).map Prod.snd ++
        (match p.bytes with
          | hi :: lo :: rest => if uint16 hi lo = rest.length then
              event p 13 :: scanTrace p rest.length 2 rest else reject p
          | _ => reject p)
      else reject p := by
  have h1 : 4 ≤ p.extent ↔ ¬p.extent < 4 := by omega
  have h2 : p.extent ≤ 65535 ↔ ¬65535 < p.extent := by omega
  by_cases hs : p.extent < 4 <;> by_cases hl : 65535 < p.extent <;>
    simp [trace, entryRows, validationRows, readRow, guards, counted, sites, bare, h1, h2, hs, hl] <;> rfl

theorem wireOnGuardsFalse (p : Public) (lengthEq : p.bytes.length = p.extent)
    (h : ¬ guards p = true) : wireOffers p.bytes = false := by
  cases hs : p.bytes with
  | nil => rfl
  | cons hi tail =>
    cases tail with
    | nil => rfl
    | cons lo rest =>
      have hlen : p.extent = rest.length + 2 := by simp [hs] at lengthEq; omega
      have hfail : ¬ (rest.length ≤ 65533 ∧ 2 ≤ rest.length ∧ uint16 hi lo = rest.length) := by
        intro ⟨max, min, _⟩
        have ok : 4 ≤ p.extent ∧ p.extent ≤ 65535 := by omega
        simp [guards, ok] at h
      simp [wireOffers, hfail]

theorem writeN_other (m : Mem) (p q v : Val) (n : Nat)
    (apart : ∀ i : Nat, i < n → q ≠ address p i) :
    (m.writeN p v n).read q = m.read q := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    rw [ih _ _ _ ?_, Mem.read_write_ne _ _ _ _ (by simpa [address] using apart 0 (by omega))]
    intro i hi
    have ap := address_add p 1 i
    change q ≠ address (p+1#64) i
    rw [show p + 1#64 = address p 1 from rfl, ap]
    exact apart (1+i) (by omega)

theorem readN_eq (a b : Mem) (p : Val) (n : Nat)
    (h : ∀ i, i < n → a.read (address p i) = b.read (address p i)) :
    a.readN p n = b.readN p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    unfold Mem.readN
    rw [show a.read p = b.read p from by simpa [address] using h 0 (by omega)]
    rw [ih]
    intro i hi
    change a.read (address (address p 1) i) = b.read (address (address p 1) i)
    rw [address_add]
    exact h _ (by omega)

theorem addressNat (base : Address) (size i : Nat) (valid : (region base size).Valid)
    (h : i < size) : (address base i).toNat = base.toNat + i := by
  change base.toNat + size ≤ 2^64 at valid
  have hi : i < 2^64 := by omega
  have hsum : base.toNat + i < 2^64 := by omega
  simp [address, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hsum]

theorem addressInside (base : Address) (size i : Nat) (valid : (region base size).Valid)
    (h : i < size) : (region base size).Contains (address base i) := by
  change base.toNat ≤ (address base i).toNat ∧ (address base i).toNat < base.toNat + size
  rw [addressNat base size i valid h]
  omega

theorem stackSize (os : OS) : os.profile.stack = 8 := by cases os <;> rfl

theorem initialReturn (os : OS) (l : Load os.profile) (s : Cpu) (entry : Loaded os l s) :
    ReturnWord (key (os := os) l s) s.mem := by
  let p := key (os := os) l s
  intro v
  have eq : s.mem.readSize .q p.stack = p.returnPC := entry.returnWord
  rw [← eq]
  change (s.mem.writeN p.output v 8).readN p.stack 8 = s.mem.readN p.stack 8
  have valid : (region p.stack 8).Valid := by simpa only [stackSize os] using entry.geometry.stackValid
  have sep : (region p.output 8).Disjoint (region p.stack 8) := by
    simpa only [stackSize os] using entry.geometry.separatedStack
  apply readN_eq
  intro i hi
  apply writeN_other
  intro j hj eq
  exact sep _ (eq ▸ addressInside _ _ _ entry.geometry.outputValid hj) (addressInside _ _ _ valid hi)

theorem checkedPlan (os : OS) (l : Load os.profile) (s : Cpu) (entry : Loaded os l s) :
    let p := key (os := os) l s
    ∃ rows t, plan p.entry rows s t ∧ Indices rows ∧ rows.map Prod.snd = trace p ∧
      t.rip = p.returnPC ∧ t.regs.rax = 0 ∧
      t.mem = s.mem.writeSize .q p.output (reference p.bytes).2 := by
  let p := key (os := os) l s
  change ∃ rows t, plan p.entry rows s t ∧ Indices rows ∧ rows.map Prod.snd = trace p ∧
    t.rip = p.returnPC ∧ t.regs.rax = 0 ∧ t.mem = s.mem.writeSize .q p.output (reference p.bytes).2
  let head := entryRows p
  let v := along p.entry s head
  have h := checkEntry os l s entry
  change plan p.entry head s v ∧ v.mem = s.mem ∧ v.regs.rdi = p.span ∧
    v.regs.rdx = p.output ∧ v.regs.r8 = extent s ∧
    v.regs.rax = 0 ∧ v.regs.rsp = p.stack ∧
    v.rip = site p.entry (if guards p then 6 else 46) at h
  obtain ⟨hPlan, vm, vIn, vOut, vCount, vZero, vRet, vp⟩ := h
  have ret := initialReturn os l s entry
  have len : p.bytes.length = p.extent := sliceLength _ _ _
  simp only [reference, reference_correct p.bytes]
  by_cases hgood : guards p = true
  · have ⟨lower, upper⟩ : 4 ≤ p.extent ∧ p.extent ≤ 65535 := by
      simpa only [guards, decide_eq_true_eq] using hgood
    have vlen : (v.regs.r8).toNat = p.extent := congrArg BitVec.toNat vCount
    let middle := validationRows p
    let u := along p.entry v middle
    let hi := UInt8.ofBitVec (s.mem.read (address p.span 0))
    let lo := UInt8.ofBitVec (s.mem.read (address p.span 1))
    let rest := slice s.mem.read (address p.span 2) (p.extent-2)
    have bytes : p.bytes = hi :: lo :: rest := by
      have hge : p.extent - 2 + 2 = p.extent := by omega
      change slice s.mem.read p.span p.extent = _
      rw [← hge, sliceFirst]
      simp [hi, lo, rest, address, hge]
    have vl := checkValidation p v (by simpa [hgood] using vp)
      vIn vOut vRet vZero vlen lower
    change plan p.entry middle v u ∧ u.mem = v.mem ∧ u.regs.rdx = p.output ∧
      u.regs.rax = 0 ∧ u.regs.rsp = p.stack ∧
      u.regs.rdi = p.span ∧ u.regs.r8 = BitVec.ofNat 64 (p.extent-2) ∧ _ at vl
    obtain ⟨mPlan, um, uOut, uZero, uRet, input, remaining, route⟩ := vl
    rw [vm] at um route
    change u.rip = site p.entry (if uint16 hi lo = p.extent - 2 then 13 else 46) at route
    by_cases sameLength : uint16 hi lo = p.extent - 2
    · rw [if_pos sameLength] at route
      let start := scalar p.entry u 13
      have step : plan p.entry [bare p 13] u start := by
        simp [plan, bare, observe, opAt, encodings, event, start, route]
      have idx : Indices [bare p 13] := by simp [Indices, offsets, bare]
      have startMem : start.mem = s.mem := um
      have cursor : Cursor p start 2 (p.extent-2) false := by
        exact ⟨congrArg (fun a => address a 2) input, remaining, uOut, uRet, uZero⟩
      obtain ⟨rows, t, run, si, events, pc, status, mem⟩ :=
        scanRun p start (p.extent-2) 2 (p.extent-2) false (by omega) (by omega) (by omega)
          rfl cursor (startMem ▸ ret)
      have sliceEq : slice start.mem.read (address p.span 2) (p.extent-2) = rest := by
        rw [startMem]
      change rows.map Prod.snd = scanTrace p (p.extent-2) 2
        (slice start.mem.read (address p.span 2) (p.extent-2)) at events
      change t.mem = start.mem.writeSize .q p.output
        (flag (((scan (p.extent-2) (slice start.mem.read (address p.span 2) (p.extent-2))).map
          (false || ·)).getD false)) at mem
      rw [sliceEq] at events mem
      refine ⟨head ++ (middle ++ ([bare p 13] ++ rows)), t,
        appendPlan hPlan (appendPlan mPlan (appendPlan step run)),
        (entryIndices p).append ((validationIndices p).append (idx.append si)), ?_, pc, status, ?_⟩
      · simp [head, middle, traceSplit, hgood, bytes, rest, sameLength, events, bare]
      · have hmin : 2 ≤ p.extent - 2 := by omega
        have hmax : p.extent - 2 ≤ 65533 := by omega
        simpa [startMem, bytes, wireOffers, rest, hmin, hmax, sameLength, flag] using mem
    · rw [if_neg sameLength] at route
      obtain ⟨rows, t, run, ri, events, pc, status, mem⟩ := rejectRun p u route uOut uRet (um ▸ ret)
      refine ⟨head ++ (middle ++ rows), t, appendPlan hPlan (appendPlan mPlan run),
        (entryIndices p).append ((validationIndices p).append ri), ?_, pc, status, ?_⟩
      · simp [head, middle, traceSplit, hgood, bytes, rest, sameLength, events]
      · simpa [um, bytes, wireOffers, rest, sameLength] using mem
  · rw [if_neg hgood] at vp
    obtain ⟨rows, t, run, ri, events, pc, status, mem⟩ := rejectRun p v vp vOut vRet (vm ▸ ret)
    refine ⟨head ++ rows, t, appendPlan hPlan run, (entryIndices p).append ri, ?_, pc, status, ?_⟩
    · simp [head, traceSplit, hgood, events]
    · simpa [vm, wireOnGuardsFalse p len hgood] using mem

end Quic.AlpnLibp2p.X86_64
