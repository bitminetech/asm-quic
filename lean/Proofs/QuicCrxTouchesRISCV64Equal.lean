import Proofs.QuicCrxTouchesRISCV64Bytes
import Proofs.QuicCrxTouchesBaseline

noncomputable section
namespace Quic.CrxTouches.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Equal Region)
open Quic.Put24.Contract (Load Profile Event)
open Registered (Chain Certificate Deterministic Entered Loans Obs Public Agreement safe
  returnPC addressIndexEq addressInRegion addInRegion withinLoan withinQuery writeOutput)
open Quic.Reference.CrxTouches (Interval)

private theorem offsetAdd (p : Address) (i j : Nat) :
    p + BitVec.ofNat 64 i + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (i+j) := by
  simp only [BitVec.ofNat_add, BitVec.add_assoc]

private theorem siteRange {site : Nat} (mem : site ∈ sites) :
    site < 40 ∧ 0 < (expandedAt site).get!.1 ∧ (expandedAt site).get!.1 ≤ 4 ∧
      (site ≠ 38 → site ≤ 36) := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transitionDet (base : Address) : Deterministic (transition base) := by
  intro s a b t u left right
  obtain ⟨i, hi, w, ins, ai, fa, ea, sa⟩ := left
  obtain ⟨j, hj, v, instr, aj, fb, eb, sb⟩ := right
  have ib := (siteRange hi).1
  have jb := (siteRange hj).1
  have eq := addressIndexEq base (by omega) (by omega) (Option.some.inj (ai.symm.trans aj))
  subst j
  rw [fa] at fb
  cases fb
  rw [sa] at sb
  cases sb
  exact ⟨ea.trans eb.symm, rfl⟩

private theorem continuationStop (load : Load .linuxRV) (c : Invocation) (t : RAMMachine)
    (entry : Entered registered load c) (done : registered.complete load c t)
    (o : Obs) (u : RAMMachine) : ¬ registered.step load c t o u := by
  rintro ⟨site, hs, _, _, pc, _, _, _⟩
  apply entry.2.1.continuation
  change (Region.mk load.actualEntry 40).Contains (returnPC load)
  change t.regs.get? .PC = some (returnPC load) at done
  have eq := Option.some.inj (done.symm.trans pc)
  rw [eq]
  exact addressInRegion _ _ (siteRange hs).1 entry.2.1.code

private abbrev SafeObs (k : Public) (o : Obs) : Prop :=
  safe .linuxRV k o.fetch ∧ ∀ e ∈ o.data, safe .linuxRV k e

private theorem codeFit (k : Public) (loan : Loans .linuxRV k) (align : k.entry.toNat % 4 = 0)
    (site : Nat) (mem : site ∈ sites) :
    safe .linuxRV k (event k.entry site).fetch := by
  obtain ⟨validSite, widthPositive, widthLimit, others⟩ := siteRange mem
  let width := if (sitePC k.entry site).toNat % 4 = 0 then 4 else (expandedAt site).get!.1
  change 0 < width ∧ Registered.Fits (k.code .linuxRV) ⟨.fetch, sitePC k.entry site, width⟩
  have positive : 0 < width := by unfold width; split <;> omega
  refine ⟨positive, ?_⟩
  apply addInRegion (k.code .linuxRV) site width loan.code _ positive
  change site + width ≤ 40
  by_cases last : site = 38
  · subst site
    have code : k.entry.toNat + 40 ≤ 2^64 := loan.code
    have addr : (sitePC k.entry 38).toNat = k.entry.toNat + 38 := by
      unfold sitePC
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show 38 % 2^64 = 38 by decide, Nat.mod_eq_of_lt (by omega)]
    have noWide : (sitePC k.entry 38).toNat % 4 ≠ 0 := by rw [addr]; omega
    unfold width
    rw [if_neg noWide]
    decide +kernel
  · have bound := others last
    unfold width
    split <;> omega

private theorem safeEvent (k : Public) (loan : Loans .linuxRV k) (align : k.entry.toNat % 4 = 0)
    (site : Nat) (h : site ∈ sites) (data : List Event)
    (valid : ∀ e ∈ data, safe .linuxRV k e) :
    SafeObs k (event k.entry site data) :=
  ⟨codeFit k loan align site h, valid⟩

private theorem noData (k : Public) (loan : Loans .linuxRV k) (align : k.entry.toNat % 4 = 0)
    (site : Nat) (h : site ∈ sites := by decide) : SafeObs k (event k.entry site) :=
  safeEvent k loan align site h [] (by simp)

private theorem iterationSafe (k : Public) (loan : Loans .linuxRV k) (align : k.entry.toNat % 4 = 0)
    (offset : Nat) (h : offset+16 ≤ 72) :
    ∀ o ∈ iterationTrace k.entry (k.received + BitVec.ofNat 64 offset), SafeObs k o := by
  intro o mem
  simp only [iterationTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact noData k loan align 10
  · exact safeEvent k loan align 12 (by decide) _ (by simpa using withinLoan k loan offset 8 (by omega) (by decide))
  · apply safeEvent k loan align 16 (by decide)
    intro e member
    simp only [List.mem_singleton] at member
    subst e
    erw [offsetAdd k.received offset 8]
    exact withinLoan k loan (offset+8) 8 (by omega) (by decide)
  · exact noData k loan align 20
  · exact noData k loan align 22

private theorem scanSafe (k : Public) (loan : Loans .linuxRV k) (align : k.entry.toNat % 4 = 0)
    (q : Interval) (pairs : List Interval) (offset : Nat) (bound : offset + 16 * pairs.length ≤ 72) :
    ∀ o ∈ scanTrace k.entry (k.received + BitVec.ofNat 64 offset) (scan q pairs).1,
      SafeObs k o := by
  induction pairs generalizing offset with
  | nil =>
    intro o mem
    simp only [scan, scanTrace, List.mem_singleton] at mem
    subst o
    exact noData k loan align _ (by decide)
  | cons pair rest ih =>
    simp only [List.length_cons] at bound
    have advance : k.received + BitVec.ofNat 64 offset + 16 =
        k.received + BitVec.ofNat 64 (offset+16) := offsetAdd k.received offset 16
    have current := iterationSafe k loan align offset (by omega)
    have following := ih (offset+16) (by omega)
    by_cases left : q.stop < pair.start
    · simp only [scan, if_pos left, scanTrace, advance, List.mem_append, List.mem_singleton]
      intro o mem
      rcases mem with (h | rfl) | h
      · exact current o h
      · exact noData k loan align _ (by decide)
      · exact following o h
    · by_cases right : pair.stop < q.start
      · simp only [scan, if_neg left, if_pos right, scanTrace, advance, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false]
        intro o mem
        rcases mem with (h | rfl | rfl) | h
        · exact current o h
        · exact noData k loan align _ (by decide)
        · exact noData k loan align _ (by decide)
        · exact following o h
      · simp only [scan, if_neg left, if_neg right, scanTrace, List.append_nil,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        intro o mem
        rcases mem with h | rfl | rfl | rfl
        · exact current o h
        · exact noData k loan align _ (by decide)
        · exact noData k loan align _ (by decide)
        · exact noData k loan align _ (by decide)

private def planFor (k : Public) (mem : Registered.Bytes) : List Obs :=
  headTrace k.entry k.received k.query ++
  scanTrace k.entry (k.received+8)
    (scan (Registered.interval mem k.query) (Registered.received mem k.received)).1 ++
  tailTrace k.entry k.output

private def plan (load : Load .linuxRV) (c : Invocation) : List Obs :=
  planFor (key load c) c.mapping.byteAt

private theorem witnessSafe (load : Load .linuxRV) (c : Invocation)
    (entry : Entered registered load c) :
    ∀ o ∈ plan load c, SafeObs (key load c) o := by
  let k := key load c
  have loan : Loans .linuxRV k := entry.2.1
  have align : k.entry.toNat % 4 = 0 := entry.1.alignedEntry
  have limit : (Registered.read64 c.mapping.byteAt k.received).toNat ≤ 4 := entry.2.2
  have length : (Registered.received c.mapping.byteAt k.received).length =
      (Registered.read64 c.mapping.byteAt k.received).toNat := by simp [Registered.received]
  intro o mem
  change o ∈ planFor k c.mapping.byteAt at mem
  simp only [planFor, List.mem_append] at mem
  rcases mem with (head | middle) | tail
  · simp only [headTrace, List.mem_cons, List.not_mem_nil, or_false] at head
    rcases head with rfl | rfl | rfl | rfl | rfl
    · exact safeEvent k loan align 0 (by decide) _ (by simpa using withinLoan k loan 0 8 (by decide) (by decide))
    · exact safeEvent k loan align 2 (by decide) _ (by simpa using withinQuery k loan 0 8 (by decide) (by decide))
    · exact safeEvent k loan align 4 (by decide) _ (by simpa using withinQuery k loan 8 8 (by decide) (by decide))
    · exact noData k loan align 6
    · exact noData k loan align 8
  · exact scanSafe k loan align _ _ 8 (by omega) o middle
  · simp only [tailTrace, List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with rfl | rfl | rfl
    · exact safeEvent k loan align 34 (by decide) _ (by simpa using writeOutput .linuxRV k)
    · exact noData k loan align 36
    · exact noData k loan align 38

private theorem internalScan (base cursor : Address) (xs : List Quic.CrxTouches.Inspection) :
    (scanTrace base cursor xs).flatMap Obs.effects = [] := by
  induction xs generalizing cursor with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [scanTrace, iterationTrace, event, ih]

private theorem windowShorter (mapping : LinuxMapping) (s : RAMMachine) (a : Address)
    (i n : Nat) (le : i ≤ n) (grant : ReadWindow mapping s a n) :
    ReadWindow mapping s a i := by
  induction i generalizing n a with
  | zero => trivial
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      exact ⟨grant.1, ih _ _ (by omega) grant.2⟩

private theorem witness (load : Load .linuxRV) (c : Invocation) (entry : Entered registered load c) :
    ∃ t, Certificate registered load c (plan load c) t := by
  have a : Admitted load c := entry.1
  have p : (word c.mapping c.ranges).toNat ≤ 4 := by
    have h : (Registered.read64 c.mapping.byteAt c.ranges).toNat ≤ 4 := entry.2.2
    simpa only [← wordRead] using h
  obtain ⟨t, steps, mem, ret, status, regs, bound⟩ :=
    fetchedByteExecution c.mapping load.actualEntry c.state a.runtime c.ranges c.query c.output c.physical
      (returnPC load) a.inputs a.pc a.continuation a.returnAligned a.readCount a.readQuery p
      (windowShorter _ _ _ _ _ p a.readReceived) a.writable c.projection
  have zero : (t.regs.get? .x10).getD 0 = 0 := by
    change t.regs.get? .x10 = some 0 at status
    rw [status]; rfl
  refine ⟨t, ⟨steps, ret, mem, zero, ⟨ret, regs⟩, witnessSafe load c entry, ?_, ?_⟩⟩
  · simp [plan, planFor, List.flatMap_append, headTrace, tailTrace, internalScan, event]
  · change (plan load c).length ≤ 48
    change (plan load c).length ≤ _ at bound
    omega

private theorem publicPlan (load other : Load .linuxRV) (a b : Invocation)
    (same : Agreement registered load other a b) : plan load a = plan other b := by
  obtain ⟨k, bytes⟩ := same
  change key load a = key other b at k
  change Registered.PublicInputs a.mapping.byteAt b.mapping.byteAt (key load a).args at bytes
  unfold plan
  rw [← k]
  have shared := scan_public (key load a).args _ _ bytes
  simp only [planFor, Public.args] at shared ⊢
  rw [shared]

theorem linux_equal : LinuxExpected :=
  Registered.equalOfPlans registered plan (fun load _ _ => transitionDet load.actualEntry)
    continuationStop witness (fun load other a b _ _ => publicPlan load other a b)

end Quic.CrxTouches.RISCV64
