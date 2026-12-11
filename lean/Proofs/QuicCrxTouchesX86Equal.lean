import Proofs.QuicCrxTouchesX86Bytes
import Proofs.QuicCrxTouchesBaseline

namespace Quic.CrxTouches.X86_64

open X86 Quic.Baseline
open Registered hiding permitted
open Quic.Put24.Contract (Load Profile Event)
open Quic.Reference.CrxTouches (Interval)

private theorem textSizeEq (os : OS) : textSize os.profile = 48 := by cases os <;> rfl
private theorem stackSizeEq (os : OS) : os.profile.stack = 8 := by cases os <;> rfl

private theorem siteFits {site : Nat} (mem : site ∈ sites) :
    0 < (instAt site).len ∧ site + (instAt site).len ≤ 48 := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transitionDet (base : Val) : Deterministic (transition base) := by
  intro s a b t u left right
  obtain ⟨i, hi, x, ai, ea, _, fx, sa⟩ := left
  obtain ⟨j, hj, y, aj, eb, _, fy, sb⟩ := right
  have ib := siteFits hi
  have jb := siteFits hj
  have eq := addressIndexEq base (by omega) (by omega) (ai.symm.trans aj)
  subst j
  rw [fx] at fy
  cases Option.some.inj fy
  exact ⟨ea.trans eb.symm, sa.trans sb.symm⟩

private theorem continuationStop (os : OS) (load : Load os.profile) (s t : Cpu)
    (entry : Entered (registered os) load s)
    (done : ((registered os).complete load s t)) (o : Obs) (u : Cpu) :
    ¬ (registered os).step load s t o u := by
  rintro ⟨site, hs, _, pc, _, _, _, _⟩
  apply entry.2.1.continuation
  change (Region.mk load.actualEntry (textSize os.profile)).Contains (returnPC load)
  change t.rip = returnPC load at done
  rw [← done, pc]
  have fit := siteFits hs
  exact addressInRegion _ _ (by change site < textSize os.profile; rw [textSizeEq]; omega) entry.2.1.code

private abbrev SafeObs (p : Profile) (k : Public) (o : Obs) : Prop :=
  safe p k o.fetch ∧ ∀ e ∈ o.data, safe p k e

private theorem safeEvent (os : OS) (k : Public) (loan : Loans os.profile k) (site : Nat)
    (hi : site ∈ sites) (data : List Event)
    (valid : ∀ e ∈ data, safe os.profile k e) :
    SafeObs os.profile k (event k.entry site data) := by
  obtain ⟨pos, fit⟩ := siteFits hi
  refine ⟨⟨pos, ?_⟩, valid⟩
  exact addInRegion (k.code os.profile) site (instAt site).len loan.code (by
    change site + (instAt site).len ≤ textSize os.profile
    rwa [textSizeEq]) pos

private theorem noData (os : OS) (k : Public) (loan : Loans os.profile k) (site : Nat)
    (h : site ∈ sites := by decide) : SafeObs os.profile k (event k.entry site) :=
  safeEvent os k loan site h [] (by simp)

private theorem firstSafe (os : OS) (k : Public) (loan : Loans os.profile k)
    (offset : Nat) (h : offset+16 ≤ 72) :
    ∀ o ∈ firstTrace k.entry (k.received + BitVec.ofNat 64 offset), SafeObs os.profile k o := by
  intro o mem
  simp only [firstTrace, checkTrace, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact noData os k loan 16
  · exact noData os k loan 19
  · exact noData os k loan 21
  · exact noData os k loan 25
  · exact safeEvent os k loan 28 (by decide) _ (by simpa using withinLoan k loan offset 8 (by omega) (by decide))

private theorem plusOffset (base : Val) (i j : Nat) :
    base + BitVec.ofNat 64 i + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (i+j) := by
  simp only [BitVec.ofNat_add, BitVec.add_assoc]

private theorem secondSafe (os : OS) (k : Public) (loan : Loans os.profile k)
    (offset : Nat) (h : offset+16 ≤ 72) :
    ∀ o ∈ secondTrace k.entry (k.received + BitVec.ofNat 64 offset), SafeObs os.profile k o := by
  intro o mem
  simp only [secondTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with first | rfl | rfl
  · exact firstSafe os k loan offset h o first
  · exact noData os k loan 32
  · apply safeEvent os k loan 34 (by decide)
    intro e member
    simp only [List.mem_singleton] at member
    subst e
    erw [plusOffset k.received offset 8]
    exact withinLoan k loan (offset+8) 8 (by omega) (by decide)

private theorem scanSafe (os : OS) (k : Public) (loan : Loans os.profile k)
    (q : Interval) (pairs : List Interval) (offset : Nat) (bound : offset + 16 * pairs.length ≤ 72) :
    ∀ o ∈ scanTrace k.entry (k.received + BitVec.ofNat 64 offset) (scan q pairs).1,
      SafeObs os.profile k o := by
  induction pairs generalizing offset with
  | nil =>
    intro o mem
    simp only [scan, scanTrace, checkTrace, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact noData os k loan 16
    · exact noData os k loan 19
  | cons pair rest ih =>
    simp only [List.length_cons] at bound
    have advance : k.received + BitVec.ofNat 64 offset + 16 =
        k.received + BitVec.ofNat 64 (offset+16) := plusOffset k.received offset 16
    have first := firstSafe os k loan offset (by omega)
    have second := secondSafe os k loan offset (by omega)
    have following := ih (offset+16) (by omega)
    by_cases left : q.stop < pair.start
    · simp only [scan, if_pos left, scanTrace, advance, List.mem_append, List.mem_singleton]
      intro o mem
      rcases mem with (h | rfl) | h
      · exact first o h
      · exact noData os k loan 32
      · exact following o h
    · by_cases right : pair.stop < q.start
      · simp only [scan, if_neg left, if_pos right, scanTrace, advance, List.mem_append, List.mem_singleton]
        intro o mem
        rcases mem with (h | rfl) | h
        · exact second o h
        · exact noData os k loan 38
        · exact following o h
      · simp only [scan, if_neg left, if_neg right, scanTrace, List.append_nil, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false]
        intro o mem
        rcases mem with h | rfl | rfl
        · exact second o h
        · exact noData os k loan 38
        · exact noData os k loan 40

private def planFor (k : Public) (mem : Registered.Bytes) : List Obs :=
  headTrace k.entry k.received k.query ++
  scanTrace k.entry (k.received+8)
    (scan (Registered.interval mem k.query) (Registered.received mem k.received)).1 ++
  tailTrace k.entry k.output k.stack

private def plan (os : OS) (load : Load os.profile) (s : Cpu) : List Obs :=
  planFor (key load s) s.mem.read

private theorem stackSafe (os : OS) (k : Public) :
    safe os.profile k ⟨.read, k.stack, 8⟩ := by
  refine ⟨by change 0 < 8; decide, Or.inr (Or.inr ⟨stackSizeEq os, ?_⟩)⟩
  simp [Fits, Public.stackLoan, stackSizeEq]

private theorem witnessSafe (os : OS) (load : Load os.profile) (s : Cpu)
    (entry : Entered (registered os) load s) :
    ∀ o ∈ plan os load s, SafeObs os.profile (key load s) o := by
  let k := key load s
  have loan : Loans os.profile k := entry.2.1
  have limit : (Registered.read64 s.mem.read k.received).toNat ≤ 4 := entry.2.2
  have length : (Registered.received s.mem.read k.received).length =
      (Registered.read64 s.mem.read k.received).toNat := by simp [Registered.received]
  intro o mem
  change o ∈ planFor k s.mem.read at mem
  simp only [planFor, List.mem_append] at mem
  rcases mem with (head | middle) | tail
  · simp only [headTrace, List.mem_cons, List.not_mem_nil, or_false] at head
    rcases head with rfl | rfl | rfl | rfl | rfl
    · exact safeEvent os k loan 0 (by decide) _ (by simpa using withinLoan k loan 0 8 (by decide) (by decide))
    · exact safeEvent os k loan 3 (by decide) _ (by simpa using withinQuery k loan 0 8 (by decide) (by decide))
    · exact safeEvent os k loan 6 (by decide) _ (by simpa using withinQuery k loan 8 8 (by decide) (by decide))
    · exact noData os k loan 10
    · exact noData os k loan 14
  · exact scanSafe os k loan _ _ 8 (by omega) o middle
  · simp only [tailTrace, List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with rfl | rfl | rfl
    · exact safeEvent os k loan 42 (by decide) _ (by simpa using writeOutput os.profile k)
    · exact noData os k loan 45
    · exact safeEvent os k loan 47 (by decide) _ (by simpa using stackSafe os k)

private theorem internalScan (base cursor : Val) (xs : List Quic.CrxTouches.Inspection) :
    (scanTrace base cursor xs).flatMap Obs.effects = [] := by
  induction xs generalizing cursor with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [scanTrace, checkTrace, firstTrace, secondTrace, event, ih]

private theorem witness (os : OS) (load : Load os.profile) (s : Cpu)
    (entry : Entered (registered os) load s) :
    ∃ t, Certificate (registered os) load s (plan os load s) t := by
  have a : Admitted os load s := entry.1
  have p : countAtEntry s ≤ 4 := by
    have h : (Registered.read64 s.mem.read s.regs.rdi).toNat ≤ 4 := entry.2.2
    simpa only [← wordRead] using h
  let k := key load s
  have loan : Loans os.profile k := entry.2.1
  have code (i : Nat) (hi : i < image.length) (j : Nat) (hj : j < 8) :
      addr load.actualEntry i ≠ s.regs.rdx + BitVec.ofNat 64 j := by
    intro eq
    have out := addressInRegion k.outputLoan j hj loan.output
    have text := addressInRegion (k.code os.profile) i
      (by change i < textSize os.profile; rw [textSizeEq]; exact hi) loan.code
    apply loan.outputCode _ out
    change addr load.actualEntry i = _ at eq
    change (k.code os.profile).Contains (s.regs.rdx + BitVec.ofNat 64 j)
    rwa [← eq]
  have stack (i : Nat) (hi : i < 8) (j : Nat) (hj : j < 8) :
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j := by
    intro eq
    have out := addressInRegion k.outputLoan j hj loan.output
    have ret := addressInRegion (k.stackLoan os.profile) i
      (by change i < os.profile.stack; rwa [stackSizeEq]) loan.stack
    apply loan.outputStack _ out
    change (k.stackLoan os.profile).Contains (s.regs.rdx + BitVec.ofNat 64 j)
    rwa [← eq]
  obtain ⟨t, steps, live, pc, mem, status, sp, bx, bp, r12, r13, r14, r15, bound⟩ :=
    fetchedByteExecution load.actualEntry s a.pc a.live a.image p a.canonicalLoop a.canonicalExit
      (by unfold retAddr; rw [a.continuation]; exact a.canonicalReturn) code stack
  rw [(layout s).1, (layout s).2] at steps bound
  have ret := pc.trans a.continuation
  refine ⟨t, ⟨steps, ret, mem, status, ⟨ret, live, sp, bx, bp, r12, r13, r14, r15⟩,
    witnessSafe os load s entry, ?_, ?_⟩⟩
  · simp [plan, planFor, List.flatMap_append, headTrace, tailTrace, internalScan, event]
  · change (plan os load s).length ≤ 53
    change (plan os load s).length ≤ _ at bound
    omega

private theorem publicPlan (os : OS) (load other : Load os.profile) (s t : Cpu)
    (same : Agreement (registered os) load other s t) : plan os load s = plan os other t := by
  obtain ⟨k, bytes⟩ := same
  change key load s = key other t at k
  change Registered.PublicInputs s.mem.read t.mem.read (key load s).args at bytes
  unfold plan
  rw [← k]
  have shared := scan_public (key load s).args _ _ bytes
  simp only [planFor, Public.args] at shared ⊢
  rw [shared]

theorem registeredEqual (os : OS) : Equal (requirements (registered os)) :=
  equalOfPlans _ (plan os) (fun load _ _ => transitionDet load.actualEntry)
    (continuationStop os) (witness os) (fun load other s t _ _ => publicPlan os load other s t)

theorem linux_equal : LinuxExpected := registeredEqual .linux
theorem windows_equal : WindowsExpected := registeredEqual .windows
theorem macos_equal : MacosExpected := registeredEqual .macos

end Quic.CrxTouches.X86_64
