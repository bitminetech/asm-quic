import Expected.QuicAppPendingARM64Baseline
import Proofs.QuicAppPendingARM64Run
import Proofs.QuicAppPendingBaseline

namespace Quic.AppPending.ARM64

open Arm64
open Quic.Baseline
open Quic.Expected.AppPending.Baseline


set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

open Quic.AppPending.Baseline (address_contains byteFrame readOwnOutput portableOutput)

private theorem liftPath {base stop : Word} {s t : State} {pcs : List Word}
    (p : Path base stop pcs s t) (ret : t.pc = stop) :
    ∃ es, Quic.Expected.AppPending.ARM64.Executes base stop es s t ∧ es.length = pcs.length := by
  induction p with
  | done => exact ⟨[], .done _ ret, rfl⟩
  | step _ _ inside _ live fetched effect _ ih =>
    obtain ⟨es, tail, count⟩ := ih ret
    exact ⟨_, .step live inside fetched (effect.symm ▸ tail), congrArg Nat.succ count⟩

private def quiet : Instr → Bool
  | .ldr .. | .str .. | .addSubImm .. | .addSubShift .. | .logicalImm .. | .logicalShift ..
  | .moveWide .. | .dataProc3 .. | .b .. | .bCond .. | .cbz .. | .tbz .. | .ret .. => true
  | _ => false

private theorem quietImage : (words.map decode).all (fun op => (op.map quiet).getD false) = true := by
  decide +kernel

private theorem quietEval (base : Word) (s : State) (i : Instr) (h : quiet i = true) :
    ((program base).evalInst i s).trace = s.trace := by
  cases i <;> simp only [quiet, Bool.false_eq_true] at h
  all_goals
    simp only [Program.evalInst, execInstWithSvc, execLdr, execStr, execAddSubImm,
      execAddSubShift, execLogicalImm, execLogicalShift, execMoveWide, execDataProc3]
    repeat' (first | rfl | split)

private theorem quietPath {base stop : Word} {s t : State} {pcs : List Word}
    (path : Path base stop pcs s t) : t.trace = s.trace := by
  induction path with
  | done => rfl
  | step index _ _ decoded _ _ effect _ ih =>
    have quietOp := List.all_eq_true.mp quietImage (decode words[index.val])
      (List.mem_map.mpr ⟨words[index.val], List.getElem_mem index.isLt, rfl⟩)
    rw [decoded] at quietOp
    exact ih.trans (effect ▸ quietEval base _ _ quietOp)

theorem uniqueExecution {base stop : Word} {s t : State} {es : List Access}
    (p : Quic.Expected.AppPending.ARM64.Executes base stop es s t) {u fs}
    (q : Quic.Expected.AppPending.ARM64.Executes base stop fs s u) : es = fs ∧ t = u := by
  induction p generalizing u fs with
  | done s ret =>
    cases q with
    | done => exact ⟨rfl, rfl⟩
    | step _ inside => exact (inside ret).elim
  | step _ inside fetched _ ih =>
    cases q with
    | done _ ret => exact (inside ret).elim
    | step _ _ fetched' tail =>
      rw [fetched] at fetched'
      cases Option.some.inj fetched'
      obtain ⟨rfl, rfl⟩ := ih tail
      exact ⟨rfl, rfl⟩

private theorem readableChain (m : Memory) (table : Word) {head : Word} {slots : List Word}
    (chain : Quic.Expected.AppPending.Slots m.read8 table head slots)
    (perms : ∀ i ∈ slots, SlotReadable m (slotAddress table i)) :
    ReadableSlots m table head slots := by
  induction chain with
  | «end» => exact .end
  | @next slot rest valid next ih =>
    refine .next valid (perms slot (by simp)) ?_
    rw [read64_bytes]
    exact ih (fun i hi => perms i (by simp [hi]))

open Quic.Put24.Contract (Load)

private theorem nativeInputs {os : Quic.Expected.AppPending.ARM64.OS} {load : Load os.profile}
    {args : Arguments} {slots : List Word} {s : State}
    (e : Quic.Expected.AppPending.ARM64.Entry os load args slots s) :
    EntryReadable s ∧ ReadableSlots s.mem (streamTable s) (firstSlot s) slots := by
  let p := Quic.Expected.AppPending.ARM64.key os load args slots s
  have stateEq : s.readReg64 (.gpr 0) = args.state := e.arguments.1
  have offsetEq : s.readReg64 (.gpr 1) = args.offset := e.arguments.2.1
  have modeEq : s.readReg64 (.gpr 2) = args.selector := e.arguments.2.2.1
  have ca : connectionAddress s = p.connectionAddress := by
    change s.readReg64 (.gpr 0) + s.mem.read64 (s.readReg64 (.gpr 1)) = _
    rw [stateEq, offsetEq, read64_bytes]
    rfl
  have ta : streamTable s = p.tableAddress := by
    change s.readReg64 (.gpr 0) + s.mem.read64 (s.readReg64 (.gpr 0) + 928) = _
    rw [stateEq, read64_bytes]
    rfl
  have head : firstSlot s = p.head := by
    unfold firstSlot
    rw [ca, read64_bytes]
    rfl
  have offsetPerm : s.mem.canRead args.offset 8 = true :=
    e.readable (args.offset, 8) (by simp [readPlan, Quic.Expected.AppPending.ARM64.key, publicInputs])
  have modePerm : s.mem.canRead args.selector 8 = true :=
    e.readable (args.selector, 8) (by simp [readPlan, Quic.Expected.AppPending.ARM64.key, publicInputs])
  have statePerm (loc : Address × Nat) (h : loc ∈ stateReadPlan p) :
      s.mem.canRead loc.1 loc.2 = true :=
    e.readable loc (by
      change loc ∈ readPlan os.profile p
      simp [readPlan, h])
  have connPerm (i : Nat) (hi : i ∈ [8, 72, 224, 1336, 2112, 2120, 2184]) :
      s.mem.canRead (address p.connectionAddress i) 8 = true :=
    statePerm _ (by
      simp only [stateReadPlan, List.mem_cons, List.mem_append]
      exact Or.inl (Or.inr (List.mem_map.mpr ⟨i, hi, rfl⟩)))
  have tablePerm : s.mem.canRead (args.state + 928) 8 = true :=
    statePerm _ (List.mem_cons_self)
  have o : s.mem.canRead (s.readReg64 (.gpr 1)) 8 = true := offsetEq ▸ offsetPerm
  have m : s.mem.canRead (s.readReg64 (.gpr 2)) 8 = true := modeEq ▸ modePerm
  have st : s.mem.canRead (s.readReg64 (.gpr 0) + 928) 8 = true := stateEq ▸ tablePerm
  refine ⟨⟨o, m, ?_, ?_, ?_, ?_, st, ?_, ⟨?_, ?_⟩⟩, ?_⟩
  all_goals try rw [ca]
  · exact connPerm 8 (by decide)
  · exact connPerm 1336 (by decide)
  · exact connPerm 72 (by decide)
  · exact connPerm 224 (by decide)
  · exact connPerm 2184 (by decide)
  · exact connPerm 2120 (by decide)
  · exact connPerm 2112 (by decide)
  · rw [ta, head]
    apply readableChain s.mem p.tableAddress e.ownership.chain
    intro i hi
    have slotPerm (loc : Address × Nat) (h : loc ∈ slotReadPlan (slotAddress p.tableAddress i)) :
        s.mem.canRead loc.1 loc.2 = true :=
      statePerm loc (by
        simp only [stateReadPlan, List.mem_cons, List.mem_append]
        exact Or.inr (List.mem_flatMap.mpr ⟨i, hi, h⟩))
    have word (j : Nat) (hj : j ∈ [24, 32, 48, 96, 104, 120]) :
        s.mem.canRead (address (slotAddress p.tableAddress i) j) 8 = true :=
      slotPerm _ (by
        simp only [slotReadPlan, List.mem_append]
        exact Or.inl (List.mem_map.mpr ⟨j, hj, rfl⟩))
    exact ⟨word 24 (by decide), word 32 (by decide), word 48 (by decide),
      slotPerm (slotAddress p.tableAddress i + 128, 1) (by simp [slotReadPlan]), word 104 (by decide),
      word 96 (by decide), word 120 (by decide)⟩

private theorem imageSize (os : Quic.Expected.AppPending.ARM64.OS) :
    imageExtent os.profile = 4 * words.length := by
  cases os <;> decide +kernel

private theorem returnSize (os : Quic.Expected.AppPending.ARM64.OS) :
    returnWidth os.profile = 4 := by
  cases os <;> decide

open Quic.Expected.AppPending.ARM64 (OS Entry Executes registered key)

theorem registered_with_patch {os : OS} {load : Load os.profile}
    {args : Arguments} {slots : List Word} {s : State}
    (e : Entry os load args slots s) :
    ∃ pcs es t, Path load.actualEntry (returnPC load) pcs s t ∧
      Executes load.actualEntry (returnPC load) es s t ∧
      es.length ≤ stepBound os.profile slots.length ∧
      (registered os).abi load s t ∧
      OutcomeAgrees (registered os) args slots s t ∧
      (registered os).permissions s t ∧ (registered os).effects s t ∧
      t.mem = s.mem.write64 args.output
        (Quic.Expected.AppPending.expected s.mem.read8 args.state args.offset args.selector slots) := by
  let p := key os load args slots s
  have inCode (i : Nat) (hi : i < 4 * words.length) :
      (codeRegion os.profile p).Contains (address load.actualEntry i) :=
    address_contains _ e.geometry.codeValid (by simpa [codeRegion, imageSize] using hi)
  have outside (i : Nat) (hi : i < words.length) :
      site load.actualEntry i ≠ s.readReg64 .lr := by
    intro same
    have hit := inCode (4 * i) (by omega)
    change (codeRegion os.profile p).Contains (site load.actualEntry i) at hit
    rw [same, e.link] at hit
    have ret := address_contains _ e.geometry.continuationValid
      (show 0 < returnWidth os.profile by rw [returnSize]; decide)
    exact e.geometry.returnOutside _ hit (by simpa [address] using ret)
  have output : s.readReg64 (.gpr 3) = args.output := e.arguments.2.2.2
  have separate (i j : Nat) (hi : i < 4 * words.length) (hj : j < 8) :
      load.actualEntry + BitVec.ofNat 64 i ≠ s.readReg64 (.gpr 3) + BitVec.ofNat 64 j := by
    rw [output]
    intro eq
    have hit := inCode i hi
    change (codeRegion os.profile p).Contains (load.actualEntry + BitVec.ofNat 64 i) at hit
    rw [eq] at hit
    exact e.geometry.outputSeparate _ (by
      change codeRegion os.profile p ∈ [p.args.stateRegion, p.args.offsetRegion, p.args.selectorRegion,
        codeRegion os.profile p, stackRegion os.profile p, continuationRegion os.profile p]
      simp) _ (address_contains _ e.geometry.outputValid hj) hit
  obtain ⟨perms, chain⟩ := nativeInputs e
  have pc : s.pc = site load.actualEntry 0 := by simpa [site] using e.pc
  obtain ⟨pcs, t, path, bound, live, ret, sp, zero, kept, vec, mem⟩ :=
    fetched_invocation load.actualEntry s slots outside e.image e.running pc perms chain
      (show s.mem.canWrite (s.readReg64 (.gpr 3)) 8 = true by rw [output]; exact e.writable) separate
  obtain ⟨es, fetch, count⟩ := liftPath path ret
  rw [e.link] at path fetch ret
  refine ⟨pcs, es, t, path, fetch, ?_, ⟨ret, live, sp, kept, vec⟩, ?_, ?_, quietPath path, ?_⟩
  · rw [count]
    cases os <;> exact bound
  · change Quic.Expected.AppPending.Outcome s.mem.read8 t.mem.read8 args.state args.offset
      args.selector args.output (t.readReg64 .x0) slots
    have stateEq : s.readReg64 (.gpr 0) = args.state := e.arguments.1
    have offsetEq : s.readReg64 (.gpr 1) = args.offset := e.arguments.2.1
    have modeEq : s.readReg64 (.gpr 2) = args.selector := e.arguments.2.2.1
    rw [← stateEq, ← offsetEq, ← modeEq, ← output, mem, write64_bytes, entryPending_agrees]
    exact ⟨zero, rfl⟩
  · intro a
    rw [mem, samePerm64]
  · have stateEq : s.readReg64 (.gpr 0) = args.state := e.arguments.1
    have offsetEq : s.readReg64 (.gpr 1) = args.offset := e.arguments.2.1
    have modeEq : s.readReg64 (.gpr 2) = args.selector := e.arguments.2.2.1
    have outputEq : s.readReg64 (.gpr 3) = args.output := e.arguments.2.2.2
    rw [← stateEq,← offsetEq,← modeEq,← outputEq,mem,entryPending_agrees]
    rfl

theorem registered_execution {os : OS} {load : Load os.profile}
    {args : Arguments} {slots : List Word} {s : State}
    (e : Entry os load args slots s) :
    ∃ pcs es t, Path load.actualEntry (returnPC load) pcs s t ∧
      Executes load.actualEntry (returnPC load) es s t ∧
      es.length ≤ stepBound os.profile slots.length ∧
      (registered os).abi load s t ∧
      OutcomeAgrees (registered os) args slots s t ∧
      (registered os).permissions s t ∧ (registered os).effects s t := by
  obtain ⟨pcs, es, t, path, run, bound, abi, outcome, perms, effects, _⟩ := registered_with_patch e
  exact ⟨pcs, es, t, path, run, bound, abi, outcome, perms, effects⟩

theorem registered_physical {os : OS} {load : Load os.profile}
    {args : Arguments} {slots : List Word} {s t : State} {es : List Access}
    (e : Entry os load args slots s) (run : Executes load.actualEntry (returnPC load) es s t) :
    t.mem = s.mem.write64 args.output
        (Quic.Expected.AppPending.expected s.mem.read8 args.state args.offset args.selector slots) := by
  obtain ⟨_, _, _, _, actual, _, _, _, _, _, memory⟩ := registered_with_patch e
  rw [(uniqueExecution run actual).2]
  exact memory

theorem registered_outcome {os : OS} {load : Load os.profile}
    {args : Arguments} {slots : List Word} {s t : State} {es : List Access}
    (e : Entry os load args slots s) (exec : Executes load.actualEntry (returnPC load) es s t) :
    es.length ≤ stepBound os.profile slots.length ∧
      (registered os).abi load s t ∧ OutcomeAgrees (registered os) args slots s t ∧
      Frame (registered os) args s t ∧ (registered os).effects s t := by
  obtain ⟨_, trace, after, _, run, bound, abi, outcome, perm, trace⟩ := registered_execution e
  obtain ⟨rfl, rfl⟩ := uniqueExecution exec run
  refine ⟨bound, abi, outcome, ⟨perm, ?_⟩, trace⟩
  intro addr away
  change t.mem.read8 addr = s.mem.read8 addr
  have memory := outcome.2
  change t.mem.read8 = _ at memory
  rw [memory]
  exact byteFrame s.mem.read8 args _ e.geometry.outputValid addr away

theorem registered_independence (os : OS) : PriorIndependent (registered os) := by
  intro l args slots s es t l' args' slots' s' es' t' e e' exec exec' same
  have outcome := (registered_outcome e exec).2.2.1
  have outcome' := (registered_outcome e' exec').2.2.1
  change Quic.Expected.AppPending.read64 t.mem.read8 args.output =
    Quic.Expected.AppPending.read64 t'.mem.read8 args'.output
  have left := outcome.2
  have right := outcome'.2
  change t.mem.read8 = _ at left
  change t'.mem.read8 = _ at right
  rw [left, right, readOwnOutput, readOwnOutput]
  simp only [registered]
  rw [portableOutput s.mem.read8 l.actualEntry (returnPC l) s.sp,
    portableOutput s'.mem.read8 l'.actualEntry (returnPC l') s'.sp]
  exact congrArg Public.expected same

end Quic.AppPending.ARM64
