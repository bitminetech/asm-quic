import Proofs.QuicAppPendingX86_64Baseline
import Proofs.QuicAppPendingX86_64Scope
import Proofs.QuicAppPendingX86_64PairedSites

namespace Quic.AppPending.X86_64

open X86 Quic.Baseline
open Quic.Expected.AppPending.Baseline hiding address
open Quic.Expected.AppPending.X86_64 (OS Entry Executes registered key observe)
open Quic.Put24.Contract (Load)
open Quic.AppPending.Baseline (datum publicReads)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private theorem pairedPC {base stop : Val} {s t : Cpu} (pair : PairLocation base stop s t) :
    s.rip = t.rip := by
  rcases pair with ⟨left, right⟩ | ⟨_, _, left, right, _⟩ <;> exact left.trans right.symm

private theorem livePath {base : Val} {n : Nat} {s t : Cpu}
    (path : ExactSteps base n s t) (live : t.ms = none) : s.ms = none := by
  cases path with
  | done => exact live
  | next running _ _ _ _ _ _ => exact running

private structure Context (p : Public) (m : Mem) : Prop where
  connection : p.connectionOffset = Quic.Expected.AppPending.read64 m.read p.args.offset
  table : p.streamOffset = Quic.Expected.AppPending.read64 m.read (p.args.state + 928)
  head : p.head = Quic.Expected.AppPending.read64 m.read (p.connectionAddress + 2184)
  chain : Quic.Expected.AppPending.Slots m.read p.tableAddress p.head p.indices

private theorem scopeAt {p : Public} {m : Mem} {s : Cpu} {off : Nat}
    (scope : AtScope p m s) (pc : s.rip = address p.entry off) (bound : off < image.length)
    (inside : s.rip ≠ p.returnPC) : off ∈ sites ∧ Registers p m off s := by
  rcases scope with returned | ⟨k, mem, pcK, regs⟩
  · exact (inside returned).elim
  have eq := uniqueSite (siteBound mem) bound (pcK.symm.trans pc)
  subst k
  exact ⟨mem, regs⟩

private theorem postWriteRead {i : Nat} {inst : Instr} {s : Cpu} {loc : Val × Nat}
    (site : i ∈ sites) (dec : decode (image.drop i) = some inst)
    (after : ¬(i ≤ 266 ∨ i = 276)) (read : (observe inst s).read = some loc) :
    inst.op = .ret := by
  have finite : sites.all (fun j =>
      if j ≤ 266 ∨ j = 276 then true else decide (j ∈ [273,275,283,285])) = true := by decide +kernel
  have h := List.all_eq_true.mp finite i site
  rw [if_neg after] at h
  have n : i ∈ [273,275,283,285] := of_decide_eq_true h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at n
  rcases n with rfl | rfl | rfl | rfl
  · have known : decode (image.drop 273) = some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := by decide +kernel
    cases Option.some.inj (known.symm.trans dec)
    contradiction
  · have known : decode (image.drop 275) = some ⟨.ret, 1⟩ := by decide +kernel
    cases Option.some.inj (known.symm.trans dec)
    rfl
  · have known : decode (image.drop 283) = some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := by decide +kernel
    cases Option.some.inj (known.symm.trans dec)
    contradiction
  · have known : decode (image.drop 285) = some ⟨.ret, 1⟩ := by decide +kernel
    cases Option.some.inj (known.symm.trans dec)
    rfl

private theorem pairedPaths {os : OS} {p : Public} {ml mr : Mem}
    {s t f g : Cpu} {xs ys : Nat}
    (left : ExactSteps p.entry xs s f) (right : ExactSteps p.entry ys t g)
    (finishL : f.rip = p.returnPC) (finishR : g.rip = p.returnPC)
    (liveL : f.ms = none) (liveR : g.ms = none)
    (scopeL : AtScope p ml s) (scopeR : AtScope p mr t)
    (paired : PairLocation p.entry p.returnPC s t)
    (sourceL : Context p ml) (sourceR : Context p mr)
    (sameRead : ∀ loc ∈ readPlan os.profile p, datum ml.read loc = datum mr.read loc)
    (apart : ∀ j < 8, ∀ k < 8, p.stack + BitVec.ofNat 64 j ≠ p.args.output + BitVec.ofNat 64 k)
    (canonicalCode : ∀ i ∈ sites, canonical (address p.entry i) = true)
    (canonicalReturn : canonical p.returnPC = true)
    (outside : ∀ off < image.length, address p.entry off ≠ p.returnPC) :
    ∃ es, Executes p.entry p.returnPC es s f ∧ Executes p.entry p.returnPC es t g := by
  induction left generalizing ys t g with
  | done =>
    cases right with
    | done => exact ⟨[], .done _ finishL, .done _ finishR⟩
    | next _ loaded pc fit dec _ _ =>
      have bound := (fetchExact loaded pc fit dec).1
      exact (outside _ bound (pc.symm.trans ((pairedPC paired).symm.trans finishL))).elim
  | @next s f xs i inst running loaded pc fits dec _ tail ih =>
    obtain ⟨boundL, fetchL⟩ := fetchExact loaded pc fits dec
    have inL : s.rip ≠ p.returnPC := pc ▸ outside i boundL
    cases right with
    | done => exact (inL ((pairedPC paired).trans finishR)).elim
    | @next t g ys j other running' loaded' pc' fits' dec' _ tail' =>
      obtain ⟨boundR, fetchR⟩ := fetchExact loaded' pc' fits' dec'
      have inR : t.rip ≠ p.returnPC := pc' ▸ outside j boundR
      have idx := uniqueSite boundL boundR (pc.symm.trans ((pairedPC paired).trans pc'))
      subst j
      have instEq := Option.some.inj (dec.symm.trans dec')
      subst other
      obtain ⟨site, keepL⟩ := scopeAt scopeL pc boundL inL
      obtain ⟨_, keepR⟩ := scopeAt scopeR pc' boundR inR
      have retL := keepL.2.2.1
      have retR := keepR.2.2.1
      obtain ⟨safeL, laterL⟩ := linkedScope site os p ml s inst dec pc keepL
        sourceL.connection sourceL.table sourceL.head sourceL.chain apart canonicalCode (livePath tail liveL)
      obtain ⟨_, laterR⟩ := linkedScope site os p mr t inst dec pc' keepR
        sourceR.connection sourceR.table sourceR.head sourceR.chain apart canonicalCode (livePath tail' liveR)
      have data : ∀ loc, (observe inst s).read = some loc →
          datum s.mem.read loc = datum t.mem.read loc := by
        intro loc seen
        by_cases early : i ≤ 266 ∨ i = 276
        · rw [keepL.2.2.2.2.1 early, keepR.2.2.2.2.1 early]
          exact sameRead loc (safeL.1 loc seen)
        · have ret := postWriteRead site dec early seen
          have eq : loc = (s.regs.rsp, 8) := Option.some.inj (by simpa [observe, ret] using seen.symm)
          rw [eq]
          have sp := keepL.2.1.trans keepR.2.1.symm
          change Quic.Expected.AppPending.read64 s.mem.read s.regs.rsp =
            Quic.Expected.AppPending.read64 t.mem.read s.regs.rsp
          rw [← read64_bytes, ← read64_bytes, retL, sp, retR]
      have keep : SameRegisters i s t := by
        rcases paired with ret | ⟨k, atK, pcK, _, registers⟩
        · exact (inL ret.1).elim
        have eq := uniqueSite (siteBound atK) boundL (pcK.symm.trans pc)
        subst k
        exact registers
      obtain ⟨event, next⟩ := linkedPair site p.entry p.returnPC s t inst dec pc pc'
        keep running running' retL retR data canonicalCode canonicalReturn
      obtain ⟨es, runL, runR⟩ := ih tail' finishL finishR liveL liveR laterL laterR next
      refine ⟨observe inst s :: es, .next running inL fetchL runL, ?_⟩
      rw [event]
      exact .next running' inR fetchR runR

theorem registered_trace (os : OS) : TracePublic (registered os) := by
  intro l args slots s es f l' args' slots' t es' g e e' runL runR same
  have sameArgs : args = args' := congrArg Public.args same
  have sameSlots : slots = slots' := congrArg Public.indices same
  subst args' slots'
  change key os l args slots s = key os l' args slots t at same
  change Executes l.actualEntry (returnPC l) es s f at runL
  change Executes l'.actualEntry (returnPC l') es' t g at runR
  let p := key os l args slots s
  have sameEntry : l.actualEntry = l'.actualEntry := congrArg Public.entry same
  have sameReturn : returnPC l = returnPC l' := congrArg Public.returnPC same
  have sameStack : s.regs.rsp = t.regs.rsp := congrArg Public.stack same
  obtain ⟨_, _, lastL, pathL, _, _, abiL, _⟩ := registered_execution e
  obtain ⟨_, _, lastR, pathR, _, _, abiR, _⟩ := registered_execution e'
  have finalL : lastL.rip = p.returnPC := abiL.1
  have finalR : lastR.rip = p.returnPC := abiR.1.trans sameReturn.symm
  have scopeR := entryScope e'
  have ownR := e'.ownership.chain
  rw [← same] at scopeR ownR
  have connectionR : p.connectionOffset = Quic.Expected.AppPending.read64 t.mem.read args.offset :=
    congrArg Public.connectionOffset same
  have tableR : p.streamOffset = Quic.Expected.AppPending.read64 t.mem.read (args.state + 928) :=
    congrArg Public.streamOffset same
  have headR := congrArg Public.head same
  change p.head = Quic.Expected.AppPending.read64 t.mem.read
    ((key os l' args slots t).connectionAddress + 2184) at headR
  rw [← same] at headR
  have reading : ∀ loc ∈ readPlan os.profile p, datum s.mem.read loc = datum t.mem.read loc := by
    intro loc mem
    simp only [readPlan, stackSize, if_true, List.mem_append, List.mem_singleton] at mem
    rcases mem with owned | rfl
    · exact publicReads same loc (List.mem_append.mpr owned)
    · change Quic.Expected.AppPending.read64 s.mem.read s.regs.rsp =
        Quic.Expected.AppPending.read64 t.mem.read s.regs.rsp
      rw [← read64_bytes, ← read64_bytes, e.returnWord, sameStack, e'.returnWord, sameReturn]
  have atEntry : PairLocation p.entry p.returnPC s t := by
    refine .inr ⟨0, by decide +kernel, ?_, ?_, ?_⟩
    · simpa [address, p, key, publicInputs] using e.pc
    · simpa [address, p, key, publicInputs, sameEntry] using e'.pc
    · simp (config := {decide := true}) only [SameRegisters, List.mem_cons, List.not_mem_nil,
        and_true, true_and, true_implies, false_implies, false_or, or_false, and_false, false_and]
      exact ⟨e.arguments.2.2.2.trans e'.arguments.2.2.2.symm, e.arguments.1.trans e'.arguments.1.symm,
        e.arguments.2.2.1.trans e'.arguments.2.2.1.symm, e.arguments.2.1.trans e'.arguments.2.1.symm, sameStack⟩
  rw [← sameEntry, ← sameReturn] at runR
  rw [← sameEntry] at pathR
  obtain ⟨_, leftRun, rightRun⟩ := pairedPaths pathL pathR finalL finalR abiL.2.1 abiR.2.1
    (entryScope e) scopeR atEntry ⟨rfl, rfl, rfl, e.ownership.chain⟩
    ⟨connectionR, tableR, headR, ownR⟩ reading (entryStackApart e)
    (entryCanonical e) e.returnCanonical (entryOutside e)
  exact (uniqueExecution runL leftRun).1.trans (uniqueExecution runR rightRun).1.symm

end Quic.AppPending.X86_64
