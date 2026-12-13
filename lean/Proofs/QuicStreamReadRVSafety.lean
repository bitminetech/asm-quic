import Proofs.QuicStreamReadRVPublic
import Lean.Elab.Tactic

noncomputable section
namespace Quic.StreamRead.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def GoodAccess (l : Load .linuxRV) (s : Guest) (e : Access) : Prop :=
  Safe .linuxRV (key l s) e ∧ machine.ordinary l.actualEntry e

def SafeTrace (l : Load .linuxRV) (s : Guest) (es : List Access) : Prop :=
  ∀ e ∈ es, GoodAccess l s e

theorem safeNil (l : Load .linuxRV) (s : Guest) : SafeTrace l s [] := by
  intro _ e
  simp at e

theorem safeCons {l : Load .linuxRV} {s : Guest} {e : Access} {es : List Access}
    (head : GoodAccess l s e) (tail : SafeTrace l s es) : SafeTrace l s (e::es) := by
  intro a hit
  rcases List.mem_cons.mp hit with rfl | inside
  · exact head
  · exact tail a inside

theorem safeAppend {l : Load .linuxRV} {s : Guest} {es fs : List Access}
    (first : SafeTrace l s es) (second : SafeTrace l s fs) : SafeTrace l s (es++fs) := by
  intro e hit
  exact (List.mem_append.mp hit).elim (first e) (second e)

theorem siteCode {l : Load .linuxRV} {s : Guest} (h : Loaded l s) {i n : Nat}
    (inside : i + fetchWidth i n ≤ 194) (positive : 0 < fetchWidth i n) :
    Within (codeRegion .linuxRV (key l s)) (address l.actualEntry i) (fetchWidth i n) := by
  have valid := h.geometry.validReads (codeRegion .linuxRV (key l s)) (by simp [readLoans])
  exact address_within _ valid _ _ positive inside

theorem siteOrdinary {l : Load .linuxRV} {s : Guest} (h : Loaded l s) {i n : Nat} {e : Access}
    (site : i ∈ offsets) (pc : e.pc = address l.actualEntry i) (width : e.width = fetchWidth i n)
    (which : n = if !isRVC (halfword i) then 4 else 2) :
    machine.ordinary l.actualEntry e := by
  refine ⟨i, site, pc, ?_⟩
  rw [pc, pc_mod4 h, width]
  unfold fetchWidth
  by_cases aligned : i % 4 = 0
  · simp [aligned]
  · simp [aligned, which]

theorem plainSafe {l : Load .linuxRV} {s : Guest} (h : Loaded l s) (i n : Nat)
    (site : i ∈ offsets) (inside : i + fetchWidth i n ≤ 194) (pos : 0 < fetchWidth i n)
    (which : n = if !isRVC (halfword i) then 4 else 2) :
    GoodAccess l s (plain l.actualEntry i n) :=
  ⟨⟨pos, siteCode h inside pos, by simp [plain], by simp [plain]⟩, siteOrdinary h site rfl rfl which⟩

theorem readSafe {l : Load .linuxRV} {s : Guest} (h : Loaded l s) (i n : Nat)
    (site : i ∈ offsets) (inside : i + fetchWidth i n ≤ 194) (pos : 0 < fetchWidth i n)
    (which : n = if !isRVC (halfword i) then 4 else 2)
    {a : Word} {w : Nat} (width : 0 < w)
    (loan : ∃ r ∈ dataLoans .linuxRV (key l s), Within r a w) :
    GoodAccess l s (readAt l.actualEntry i n a w) := by
  refine ⟨⟨pos, siteCode h inside pos, ?_, by simp [readAt]⟩, siteOrdinary h site rfl rfl which⟩
  intro p size eq
  change some (a,w) = some (p,size) at eq
  cases eq
  exact ⟨width,loan⟩

theorem writeSafe {l : Load .linuxRV} {s : Guest} (h : Loaded l s) (i n : Nat)
    (site : i ∈ offsets) (inside : i + fetchWidth i n ≤ 194) (pos : 0 < fetchWidth i n)
    (which : n = if !isRVC (halfword i) then 4 else 2)
    {a : Word} (loan : Within (destination (key l s)) a 1) :
    GoodAccess l s (writeAt l.actualEntry i n a) := by
  refine ⟨⟨pos, siteCode h inside pos, by simp [writeAt], ?_⟩, siteOrdinary h site rfl rfl which⟩
  intro p size eq
  change some (a,1) = some (p,size) at eq
  cases eq
  exact ⟨rfl,loan⟩

theorem readLoan {l : Load .linuxRV} {s : Guest} (h : Loaded l s)
    (r : Region) (loan : r ∈ dataLoans .linuxRV (key l s)) (off w : Nat)
    (positive : 0 < w) (fit : off+w ≤ r.size) :
    ∃ t ∈ dataLoans .linuxRV (key l s), Within t (address r.base off) w :=
  ⟨r, loan, address_within r (h.geometry.validReads r (List.mem_cons_of_mem _ loan)) off w positive fit⟩

open Lean Elab Tactic in
elab "safe_step" loaded:term : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let es := t.getAppArgs.back!
  if t.getAppFn.isConstOf ``GoodAccess && es.getAppFn.isConstOf ``plain then
    evalTactic (← `(tactic| apply plainSafe $loaded <;> decide))
  else if t.getAppFn.isConstOf ``SafeTrace then
    let head := es.getAppFn
    if head.isConstOf ``List.nil then
      evalTactic (← `(tactic| exact safeNil _ _))
    else if head.isConstOf ``List.cons then
      evalTactic (← `(tactic| apply safeCons))
    else if head.isConstOf ``HAppend.hAppend || head.isConstOf ``List.append then
      evalTactic (← `(tactic| apply safeAppend))
    else if head.isConstOf ``ite then
      evalTactic (← `(tactic| split))
    else
      throwError "expected a list constructor or a conditional"
  else
    throwError "expected a plain access"

macro "safe_structure" loaded:term : tactic => `(tactic| repeat' safe_step $loaded)

theorem retSafe {l : Load .linuxRV} {s : Guest} (h : Loaded l s) (i : Nat)
    (which : i = 180 ∨ i = 184 ∨ i = 188) : SafeTrace l s (retTrace l.actualEntry i) := by
  rcases which with rfl | rfl | rfl <;> unfold retTrace <;> safe_structure h

theorem capacitySafe {l : Load .linuxRV} {s : Guest} (h : Loaded l s) :
    SafeTrace l s (capacityTrace l s) := by
  unfold capacityTrace
  dsimp only [keyOf]
  safe_structure h
  all_goals apply readSafe h _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  all_goals first
    | exact readLoan h (extentsRegion (key l s)) (by simp [dataLoans]) 16 8 (by decide) (by change 24 ≤ 24; decide)
    | exact readLoan h (extentsRegion (key l s)) (by simp [dataLoans]) 8 8 (by decide) (by change 16 ≤ 24; decide)
    | exact readLoan h (requestRegion (key l s)) (by simp [dataLoans]) 8 8 (by decide) (by change 16 ≤ 16; decide)

theorem setupSafe {l : Load .linuxRV} {s : Guest} (h : Loaded l s) :
    SafeTrace l s (setupTrace l s) := by
  unfold setupTrace
  dsimp only [keyOf]
  safe_structure h
  all_goals apply readSafe h _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  all_goals first
    | exact readLoan h (extentsRegion (key l s)) (by simp [dataLoans]) 0 8 (by decide) (by change 8 ≤ 24; decide)
    | exact readLoan h (requestRegion (key l s)) (by simp [dataLoans]) 0 8 (by decide) (by change 8 ≤ 16; decide)
    | exact readLoan h (streamRegion (key l s)) (by simp [dataLoans]) 96 8 (by decide) (by change 104 ≤ 352; decide)
    | exact readLoan h (streamRegion (key l s)) (by simp [dataLoans]) 88 8 (by decide) (by change 96 ≤ 352; decide)
    | exact readLoan h (streamRegion (key l s)) (by simp [dataLoans]) 72 8 (by decide) (by change 80 ≤ 352; decide)

theorem headerSafe {l : Load .linuxRV} {s : Guest} (h : Loaded l s) (bound remaining link : Word)
    (extent : (key l s).values.arenaExtent = bound.toNat + 16) :
    SafeTrace l s (headerTrace l s bound remaining link) := by
  unfold headerTrace
  dsimp only [keyOf]
  safe_structure h
  all_goals apply readSafe h _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  all_goals
    apply readLoan h (arenaRegion (key l s)) (by simp [dataLoans]) _ _ (by decide)
    change _ ≤ (key l s).values.arenaExtent
    rw [extent]
    have le : link.toNat ≤ bound.toNat := by
      apply BitVec.not_lt.mp
      assumption
    omega

theorem selectSafe {l : Load .linuxRV} {s : Guest} (h : Loaded l s) (skip count len : Word) :
    SafeTrace l s (selectTrace l.actualEntry skip count len) := by
  unfold selectTrace
  safe_structure h

theorem byteSafe {l : Load .linuxRV} {s : Guest} (h : Loaded l s) (src dst count : Word)
    (read : ∃ r ∈ dataLoans .linuxRV (key l s), Within r src 1)
    (write : Within (destination (key l s)) dst 1) :
    SafeTrace l s (byteTrace l.actualEntry src dst count) := by
  unfold byteTrace
  safe_structure h
  · exact readSafe h 148 4 (by decide) (by decide) (by decide) (by decide) (by decide) read
  · exact writeSafe h 152 4 (by decide) (by decide) (by decide) (by decide) write

theorem copySafe {l : Load .linuxRV} {s : Guest} (h : Loaded l s) (src dst count : Word) (n : Nat)
    (read : ∀ i < n, ∃ r ∈ dataLoans .linuxRV (key l s), Within r (address src i) 1)
    (write : ∀ i < n, Within (destination (key l s)) (address dst i) 1) :
    SafeTrace l s (copyTrace l.actualEntry src dst count n) := by
  induction n generalizing src dst count with
  | zero => exact safeNil _ _
  | succ n ih =>
    apply safeAppend
    · exact byteSafe h src dst count
        (by simpa only [address_zero] using read 0 (by omega))
        (by simpa only [address_zero] using write 0 (by omega))
    · apply ih
      · intro i hi
        have addr : address (src + 1) i = address src (i+1) := by
          simpa [address, Nat.add_comm 1] using address_add src 1 i
        rw [addr]
        exact read _ (by omega)
      · intro i hi
        have addr : address (dst + 1) i = address dst (i+1) := by
          simpa [address, Nat.add_comm 1] using address_add dst 1 i
        rw [addr]
        exact write _ (by omega)

theorem checkedSafe {l : Load .linuxRV} {s : Guest} (h : Loaded l s) (link dst skip count len : Word)
    (written : Nat) (fit : destinationFits (key l s).values)
    (output : dst = address (destination (key l s)).base written)
    (counter : written + count.toNat = (key l s).values.count)
    (inside : link.toNat + 16 + len.toNat ≤ (key l s).values.arenaExtent) :
    SafeTrace l s (checkedTrace l.actualEntry ((key l s).arena + link) dst skip count len
      (min count.toNat (len.toNat-skip.toNat))) := by
  let n := min count.toNat (len.toNat-skip.toNat)
  unfold checkedTrace
  apply safeAppend (selectSafe h skip count len)
  split
  · exact safeNil _ _
  rename_i copies
  apply safeAppend
  · apply copySafe h
    · intro i hi
      have src : (key l s).arena + link + 16 + skip =
          address (key l s).arena (link.toNat + 16 + skip.toNat) := by
        unfold address
        simp only [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]
        rfl
      rw [src, address_add]
      have subset : skip.toNat ≤ len.toNat := by
        exact BitVec.le_of_lt (BitVec.not_le.mp (fun z => copies (Or.inl z)))
      have enough : n ≤ len.toNat-skip.toNat := Nat.min_le_right _ _
      change i < n at hi
      exact readLoan h (arenaRegion (key l s)) (by simp [dataLoans]) _ 1 (by decide)
        (by change link.toNat + 16 + skip.toNat + i + 1 ≤ (key l s).values.arenaExtent; omega)
    · intro i hi
      rw [output, address_add]
      have enough : n ≤ count.toNat := Nat.min_le_left _ _
      change i < n at hi
      exact fits_output_address h.geometry fit (show written + i < (key l s).values.count by omega)
  · safe_structure h

theorem loopSafety {l : Load .linuxRV} {s : Guest} (h : Loaded l s)
    (fit : destinationFits (key l s).values) (bound : Word)
    (extent : (key l s).values.arenaExtent = bound.toNat + 16) :
    ∀ nleft written (remaining link dst skip count : Word), remaining.toNat = nleft →
      dst = address (destination (key l s)).base written →
      written + count.toNat = (key l s).values.count →
      SafeTrace l s (loopTrace l s bound remaining link dst skip count) := by
  intro nleft
  induction nleft using Nat.strongRecOn with
  | ind nleft ih =>
    intro written remaining link dst skip count remains output counter
    rw [loopTrace]
    apply safeAppend (headerSafe h bound remaining link extent)
    dsimp only [keyOf]
    split
    · apply safeAppend
      · safe_structure h
      · split
        · exact retSafe h 188 (Or.inr (Or.inr rfl))
        · exact retSafe h 180 (Or.inl rfl)
    split
    · split
      rename_i chk
      · let len := read64 s (address (key l s).arena (link.toNat+8))
        let n := min count.toNat (len.toNat-skip.toNat)
        apply safeAppend
        · exact checkedSafe h link dst skip count len written fit output counter chk.2.2
        · have size : 0 < len.toNat := chk.1
          have le : len.toNat ≤ remaining.toNat := chk.2.1
          have rem := natSub remaining len le
          have dec : (remaining-len).toNat < nleft := by omega
          have output' : address dst n = address (destination (key l s)).base (written+n) := by
            rw [output, address_add]
          have bound : n ≤ count.toNat := Nat.min_le_left _ _
          have nNat : (BitVec.ofNat 64 n).toNat = n :=
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bound count.isLt)
          have count' : (count-BitVec.ofNat 64 n).toNat = count.toNat - n := by
            rw [natSub, nNat]
            rwa [nNat]
          have counter' : written + n + (count-BitVec.ofNat 64 n).toNat = (key l s).values.count := by omega
          exact ih _ dec _ _ _ _ _ _ rfl output' counter'
      · exact retSafe h 180 (Or.inl rfl)
    · exact retSafe h 180 (Or.inl rfl)

theorem invocationSafety {l : Load .linuxRV} {s : Guest} (h : Loaded l s) :
    SafeTrace l s (invocationTrace l s) := by
  unfold invocationTrace
  apply safeAppend (capacitySafe h)
  dsimp only [keyOf]
  split
  · exact retSafe h 184 (Or.inr (Or.inl rfl))
  rename_i fit
  split
  · exact retSafe h 188 (Or.inr (Or.inr rfl))
  apply safeAppend (setupSafe h)
  split
  · rename_i valid
    apply loopSafety h (Classical.not_not.mp fit) _ (setupBound l s valid) _ 0 _ _ _ _ _ rfl
    · rw [address_zero]
      exact dstStart l s (Classical.not_not.mp fit)
    · exact Nat.zero_add _
  · exact retSafe h 180 (Or.inl rfl)

end Quic.StreamRead.RISCV64
