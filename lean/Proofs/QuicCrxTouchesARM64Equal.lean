import Proofs.QuicCrxTouchesARM64Bytes
import Proofs.QuicCrxTouchesBaseline

namespace Quic.CrxTouches.ARM64

open Arm64 Quic.Baseline
open Registered hiding permitted
open Quic.Put24.Contract (Load Profile Event)
open Quic.Reference.CrxTouches (Interval)

private theorem offsetAdd (p : Word) (i j : Nat) :
    p + BitVec.ofNat 64 i + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (i+j) := by
  simp only [BitVec.ofNat_add, BitVec.add_assoc]

private theorem offsetEq (base : Word) {i j : Nat} (hi : i < words.length) (hj : j < words.length)
    (eq : atSite base i = atSite base j) : i = j := by
  have fits : words.length = 14 := rfl
  have same : BitVec.ofNat 64 (4 * i) = BitVec.ofNat 64 (4 * j) := by
    unfold atSite at eq
    bv_omega
  have h := congrArg BitVec.toNat same
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

private theorem externNone (base pc : Word) : (program base).externAt? pc = none := rfl

private theorem stepDet {base : Word} {s t u : State}
    (a : Step (program base) s t) (b : Step (program base) s u) : t = u := by
  cases a with
  | exec live fetched =>
    cases b with
    | exec _ fetched' =>
      rw [fetched] at fetched'
      cases Option.some.inj fetched'
      rfl
    | halt_unmapped _ fetched' _ => rw [fetched] at fetched'; contradiction
    | extern _ ext _ _ => rw [externNone] at ext; contradiction
    | extern_fault _ ext _ => rw [externNone] at ext; contradiction
  | halt_unmapped live fetched ext =>
    cases b with
    | exec _ fetched' => rw [fetched] at fetched'; contradiction
    | halt_unmapped => rfl
    | extern _ ext _ _ => rw [externNone] at ext; contradiction
    | extern_fault _ ext _ => rw [externNone] at ext; contradiction
  | extern _ ext _ _ => rw [externNone] at ext; contradiction
  | extern_fault _ ext _ => rw [externNone] at ext; contradiction

private theorem transitionDet (base : Word) : Deterministic (transition base) := by
  intro s a b t u left right
  obtain ⟨i, ai, ea, _, sa⟩ := left
  obtain ⟨j, aj, eb, _, sb⟩ := right
  have eq := offsetEq base i.isLt j.isLt (ai.symm.trans aj)
  exact ⟨ea.trans (eq ▸ eb.symm), stepDet sa sb⟩

private theorem continuationStop (os : OS) (load : Load os.profile) (s t : State)
    (entry : Entered (registered os) load s)
    (done : ((registered os).complete load s t)) (o : Obs) (u : State) :
    ¬ (registered os).step load s t o u := by
  rintro ⟨site, pc, _, _, _⟩
  apply entry.2.1.continuation
  change (Region.mk load.actualEntry (textSize os.profile)).Contains (returnPC load)
  change t.pc = returnPC load at done
  rw [← done, pc]
  have size : textSize os.profile = 56 := by cases os <;> rfl
  have sites : words.length = 14 := rfl
  have fits := addInRegion ⟨load.actualEntry, textSize os.profile⟩ (4 * site.val) 4
    entry.2.1.code (by change 4 * site.val + 4 ≤ textSize os.profile; rw [size]; have h := site.isLt; omega) (by decide)
  change load.actualEntry.toNat ≤ (atSite load.actualEntry site).toNat ∧
    (atSite load.actualEntry site).toNat + 4 ≤ load.actualEntry.toNat + textSize os.profile at fits
  exact ⟨fits.1, by change _ < load.actualEntry.toNat + textSize os.profile; omega⟩

private theorem readSubset (mem : Memory) (base : Word) (total offset width : Nat)
    (fits : offset + width ≤ total) (allowed : mem.canRead base total = true) :
    mem.canRead (base + BitVec.ofNat 64 offset) width = true := by
  have split (p : Word) (i j : Nat) :
      mem.canRead p (i+j) = (mem.canRead p i && mem.canRead (p + BitVec.ofNat 64 i) j) := by
    induction i generalizing p with
    | zero => simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree]
    | succ i ih =>
      rw [show i+1+j = (i+j)+1 by omega]
      have next (n : Nat) : mem.canRead p (n+1) =
          (((mem.perm p).r && !mem.isLazyFree p) && mem.canRead (p+1) n) := by
        simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Bool.and_assoc,
          Bool.and_left_comm, Bool.and_comm]
      rw [next, next, ih]
      erw [offsetAdd p 1 i, Nat.add_comm 1 i]
      simp only [Bool.and_assoc]
  have totalEq : total = offset + (width + (total-(offset+width))) := by omega
  rw [totalEq, split, split] at allowed
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).2).1

private theorem codeFit (os : OS) (k : Public) (loan : Loans os.profile k) (site : Nat)
    (h : site < 14) : safe os.profile k (event k.entry site).fetch := by
  have size : textSize os.profile = 56 := by cases os <;> rfl
  refine ⟨by change 0 < 4; decide, ?_⟩
  exact addInRegion (k.code os.profile) (4 * site) 4 loan.code (by
    change 4 * site+4 ≤ textSize os.profile
    omega) (by decide)

private theorem safeFetch (os : OS) (k : Public) (loan : Loans os.profile k) (site : Nat)
    (hi : site < 14) (data : List Event)
    (valid : ∀ e ∈ data, safe os.profile k e) :
    safe os.profile k (event k.entry site data).fetch ∧
      ∀ e ∈ (event k.entry site data).data, safe os.profile k e :=
  ⟨codeFit os k loan site hi, valid⟩

private theorem noData (os : OS) (k : Public) (loan : Loans os.profile k) (site : Nat)
    (h : site < 14) : safe os.profile k (event k.entry site).fetch ∧
      ∀ e ∈ (event k.entry site).data, safe os.profile k e :=
  safeFetch os k loan site h [] (by simp)

private theorem readCountSafe (os : OS) (k : Public) (loan : Loans os.profile k) :
    safe os.profile k ⟨.read, k.received, 8⟩ :=
  ⟨by change 0 < 8; decide, .inl (by simpa using addInRegion k.receivedLoan 0 8 loan.received (by change 0+8 ≤ 72; decide) (by decide))⟩

private theorem readQuerySafe (os : OS) (k : Public) (loan : Loans os.profile k) :
    safe os.profile k ⟨.read, k.query, 16⟩ :=
  ⟨by change 0 < 16; decide, .inr (.inl (by simpa using addInRegion k.queryLoan 0 16 loan.query (by change 0+16 ≤ 16; decide) (by decide)))⟩

private theorem writeSafe (os : OS) (k : Public) :
    safe os.profile k ⟨.write, k.output, 8⟩ := by
  simp [safe, Fits, Public.outputLoan]

private abbrev SafeObs (p : Profile) (k : Public) (o : Obs) : Prop :=
  safe p k o.fetch ∧ ∀ e ∈ o.data, safe p k e

private theorem iterationSafe (os : OS) (k : Public) (loan : Loans os.profile k)
    (offset : Nat) (h : offset+16 ≤ 72) :
    ∀ o ∈ iterationTrace k.entry (k.received + BitVec.ofNat 64 offset), SafeObs os.profile k o := by
  intro o mem
  simp only [iterationTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact noData os k loan _ (by decide)
  · apply safeFetch os k loan 4 (by decide)
    intro e inData
    simp only [List.mem_singleton] at inData
    subst e
    exact ⟨by change 0 < 16; decide, .inl (addInRegion k.receivedLoan offset 16 loan.received h (by decide))⟩
  · exact noData os k loan _ (by decide)
  · exact noData os k loan _ (by decide)

private theorem scanSafe (os : OS) (k : Public) (loan : Loans os.profile k)
    (q : Interval) (pairs : List Interval) (offset : Nat) (bound : offset + 16 * pairs.length ≤ 72) :
    ∀ o ∈ scanTrace k.entry (k.received + BitVec.ofNat 64 offset) (scan q pairs).1,
      SafeObs os.profile k o := by
  induction pairs generalizing offset with
  | nil =>
    intro o mem
    simp only [scan, scanTrace, List.mem_singleton] at mem
    subst o
    exact noData os k loan _ (by decide)
  | cons pair rest ih =>
    simp only [List.length_cons] at bound
    have advance : k.received + BitVec.ofNat 64 offset + 16 =
        k.received + BitVec.ofNat 64 (offset+16) := offsetAdd k.received offset 16
    have current := iterationSafe os k loan offset (by omega)
    have following := ih (offset+16) (by omega)
    by_cases left : q.stop < pair.start
    · simp only [scan, if_pos left, scanTrace, advance, List.mem_append, List.mem_singleton]
      intro o mem
      rcases mem with (h | rfl) | h
      · exact current o h
      · exact noData os k loan _ (by decide)
      · exact following o h
    · by_cases right : pair.stop < q.start
      · simp only [scan, if_neg left, if_pos right, scanTrace, advance, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false]
        intro o mem
        rcases mem with (h | rfl | rfl | rfl) | h
        · exact current o h
        · exact noData os k loan _ (by decide)
        · exact noData os k loan _ (by decide)
        · exact noData os k loan _ (by decide)
        · exact following o h
      · simp only [scan, if_neg left, if_neg right, scanTrace, List.append_nil,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        intro o mem
        rcases mem with h | rfl | rfl | rfl | rfl
        · exact current o h
        · exact noData os k loan _ (by decide)
        · exact noData os k loan _ (by decide)
        · exact noData os k loan _ (by decide)
        · exact noData os k loan _ (by decide)

private def planFor (k : Public) (mem : Registered.Bytes) : List Obs :=
  headTrace k.entry k.received k.query ++
  scanTrace k.entry (k.received+8)
    (scan (Registered.interval mem k.query) (Registered.received mem k.received)).1 ++
  tailTrace k.entry k.output

private def plan (os : OS) (load : Load os.profile) (s : State) : List Obs :=
  planFor (key load s) s.mem.read8

private theorem witnessSafe (os : OS) (load : Load os.profile) (s : State)
    (entry : Entered (registered os) load s) :
    ∀ o ∈ plan os load s, SafeObs os.profile (key load s) o := by
  let k := key load s
  have loan : Loans os.profile k := entry.2.1
  have limit : (Registered.read64 s.mem.read8 k.received).toNat ≤ 4 := entry.2.2
  have length : (Registered.received s.mem.read8 k.received).length =
      (Registered.read64 s.mem.read8 k.received).toNat := by simp [Registered.received]
  intro o mem
  change o ∈ planFor k s.mem.read8 at mem
  simp only [planFor, List.mem_append] at mem
  rcases mem with (head | middle) | tail
  · simp only [headTrace, List.mem_cons, List.not_mem_nil, or_false] at head
    rcases head with rfl | rfl | rfl
    · exact safeFetch os k loan 0 (by decide) _ (by simpa using readCountSafe os k loan)
    · exact safeFetch os k loan 1 (by decide) _ (by simpa using readQuerySafe os k loan)
    · exact noData os k loan _ (by decide)
  · exact scanSafe os k loan _ _ 8 (by omega) o middle
  · simp only [tailTrace, List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with rfl | rfl | rfl
    · exact safeFetch os k loan 11 (by decide) _ (by simpa using writeSafe os k)
    · exact noData os k loan _ (by decide)
    · exact noData os k loan _ (by decide)

private theorem internalScan (base cursor : Word) (xs : List Quic.CrxTouches.Inspection) :
    (scanTrace base cursor xs).flatMap Obs.effects = [] := by
  induction xs generalizing cursor with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [scanTrace, iterationTrace, event, ih]

private theorem witness (os : OS) (load : Load os.profile) (s : State)
    (entry : Entered (registered os) load s) :
    ∃ t, Certificate (registered os) load s (plan os load s) t := by
  have a : Admitted os load s := entry.1
  have p : countAtEntry s ≤ 4 := by
    have h : (Registered.read64 s.mem.read8 (reg s 0)).toNat ≤ 4 := entry.2.2
    simpa only [← wordRead] using h
  have allowCount := readSubset s.mem (reg s 0) 72 0 8 (by decide) a.recv
  have allowStart := readSubset s.mem (reg s 1) 16 0 8 (by decide) a.params
  have allowEnd := readSubset s.mem (reg s 1) 16 8 8 (by decide) a.params
  have pairs : readPairs s.mem (reg s 0+8) (countAtEntry s) := by
    intro i hi
    dsimp only
    erw [offsetAdd (reg s 0) 8 (16 * i), offsetAdd (reg s 0) (8+16 * i) 8]
    exact ⟨readSubset _ _ 72 _ _ (by omega) a.recv, readSubset _ _ 72 _ _ (by omega) a.recv⟩
  obtain ⟨t, steps, live, pc, mem, sp, status, regs, bound⟩ :=
    fetchedByteExecution load.actualEntry s a.pc a.live a.image
      (by simpa using allowCount) (by simpa using allowStart) allowEnd p pairs a.output
  rw [(layout s).1, (layout s).2] at steps bound
  have ret := pc.trans a.continuation
  refine ⟨t, ⟨steps, ret, mem, status, ⟨ret, sp, live, regs⟩,
    witnessSafe os load s entry, ?_, ?_⟩⟩
  · simp [plan, planFor, List.flatMap_append, headTrace, tailTrace, internalScan, event]
  · change (plan os load s).length ≤ 46
    change (plan os load s).length ≤ _ at bound
    omega

private theorem publicPlan (os : OS) (load other : Load os.profile) (s t : State)
    (same : Agreement (registered os) load other s t) : plan os load s = plan os other t := by
  obtain ⟨k, bytes⟩ := same
  change key load s = key other t at k
  change Registered.PublicInputs s.mem.read8 t.mem.read8 (key load s).args at bytes
  unfold plan
  rw [← k]
  have shared := scan_public (key load s).args _ _ bytes
  change scan _ _ = scan _ _ at shared
  simp only [planFor, Public.args] at shared ⊢
  rw [shared]

theorem registeredEqual (os : OS) : Equal (requirements (registered os)) :=
  equalOfPlans _ (plan os) (fun load _ _ => transitionDet load.actualEntry)
    (continuationStop os) (witness os) (fun load other s t _ _ => publicPlan os load other s t)

theorem linux_equal : LinuxExpected := registeredEqual .linux
theorem windows_equal : WindowsExpected := registeredEqual .windows
theorem macos_equal : MacosExpected := registeredEqual .macos

end Quic.CrxTouches.ARM64
