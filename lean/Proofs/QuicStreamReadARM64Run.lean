import Proofs.QuicStreamReadARM64Loop
import Proofs.QuicStreamReadARM64EntryTrace

namespace Quic.StreamRead.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem snapshot_zero (r : Address → Byte) (a : Address) : snapshot r a 0 = [] := rfl

theorem earlyOutput {os : OS} {l : Load os.profile} {s t : State}
    (early : ¬ destinationFits (key l s).values ∨ (key l s).values.count = 0) :
    OutputAgrees (machine os) (key l s) s t := by
  intro bytes copied
  let k := key l s
  change reference k.values k.queue _ _ = .copied bytes at copied
  by_cases fit : destinationFits k.values
  · have zero : k.values.count = 0 := early.resolve_left (fun bad => bad fit)
    unfold destinationFits at fit
    unfold reference at copied
    rw [if_neg (Nat.not_lt.mpr fit), if_pos zero] at copied
    cases copied
    change snapshot (machine os |>.byte t) (destination k).base k.values.count = []
    rw [zero, snapshot_zero]
  · unfold destinationFits at fit
    unfold reference at copied
    rw [if_pos (Nat.lt_of_not_ge fit)] at copied
    cases copied

theorem setupErrorReference (k : Public) (fit : destinationFits k.values) (positive : 0 < k.values.count)
    (failed : ¬ (queueFits k.values k.queue ∧ 16 ≤ k.values.arenaExtent))
    (md : Nat → Chunk) (payload : Nat → UInt8) :
    reference k.values k.queue md payload = .invalidArgument := by
  by_cases valid : queueFits k.values k.queue
  · rw [reference_from_traversal _ _ _ _ fit positive valid]
    have tiny : k.values.arenaExtent < 16 := Nat.lt_of_not_ge (fun enough => failed ⟨valid, enough⟩)
    have live : k.queue.written - k.queue.base ≠ 0 := by
      unfold queueFits at valid
      omega
    unfold traverse
    by_cases empty : k.queue.head = 0
    · rw [if_pos empty]
      simp [live]
    · rw [if_neg empty]
      have bad : ¬ headerFits k.values.arenaExtent k.queue.head := by
        unfold headerFits chunkHeaderSize
        omega
      rw [if_neg bad]
      rfl
  · unfold queueFits at valid
    have bad : k.queue.base > k.values.offset ∨
      k.values.offset + k.values.count > k.queue.written ∨
      k.queue.written ≥ streamLimit ∨ k.queue.written - k.queue.base > k.values.arenaExtent := by
      omega
    unfold destinationFits at fit
    unfold reference
    rw [if_neg (Nat.not_lt.mpr fit), if_neg (Nat.ne_of_gt positive), if_pos bad]

theorem Loaded.runFunctional {os : OS} {l : Load os.profile} {s : State} (h : Loaded os l s) :
    ∃ es t, (machine os).run l s es t ∧
      (∀ a w, s.cpu.mem.canRead a w = true → t.cpu.mem.canRead a w = true) ∧
      (machine os).abi l s t ∧
      Disclosure (machine os) (key l s) s t ∧ Events os (key l s) es ∧
      es.length ≤ workBound (key l s) ∧
      (∀ e ∈ es, (machine os).ordinary l.actualEntry e) ∧
      es = invocationEventsOf (key l s) (metadata s.cpu.mem.read64 (key l s).arena) := by
  let k := key l s
  let base := l.actualEntry
  let resume := continuation l
  have ⟨capEvents, capBound⟩ := capacityEvents h.geometry (s := s.cpu) rfl rfl
  change (capacityTrace l.actualEntry s.cpu).length ≤ 8 at capBound
  by_cases early : ¬ destinationFits k.values ∨ k.values.count = 0
  · obtain ⟨es, t, run, abi, status, same, events⟩ := h.runCapacityExit early
    let tail := if destinationFits k.values then [idle base 64, idle base 65]
      else [idle base 62, idle base 63]
    have tailSafe : Events os k tail := by
      unfold tail
      split
      · exact safeIdleTrace h.geometry (is := [64,65]) (by simp)
      · exact safeIdleTrace h.geometry (is := [62,63]) (by simp)
    have bound : tail.length = 2 := by unfold tail; split <;> rfl
    refine ⟨es,t,run,(by rw [same]; exact fun _ _ r => r),abi,⟨status,earlyOutput early,fun a _ =>
      congrArg (fun m : Memory => m.read8 a) same⟩, ?_, ?_, ?_, ?_⟩
    · exact events ▸ capEvents.append tailSafe
    · change es = capacityTrace base s.cpu ++ tail at events
      rw [events, List.length_append, bound]
      change (capacityTrace l.actualEntry s.cpu).length + 2 ≤ workBound k
      unfold workBound
      omega
    · intro e mem
      rw [events] at mem
      rcases List.mem_append.mp mem with pre | post
      · obtain ⟨a,b,c⟩ := h.capacityRead
        exact (capacityWalk h.ready (show s.cpu.pc = site base 0 by simpa [site] using h.pc)
          a b c).ordinary e pre
      · by_cases fit : destinationFits k.values
        · rw [if_pos fit] at post
          rcases List.mem_cons.mp post with rfl | post
          · exact ⟨rfl, 64, by decide, rfl⟩
          · rcases List.mem_cons.mp post with rfl | impossible
            · exact ⟨rfl, 65, by decide, rfl⟩
            · exact (List.not_mem_nil impossible).elim
        · rw [if_neg fit] at post
          rcases List.mem_cons.mp post with rfl | post
          · exact ⟨rfl, 62, by decide, rfl⟩
          · rcases List.mem_cons.mp post with rfl | impossible
            · exact ⟨rfl, 63, by decide, rfl⟩
            · exact (List.not_mem_nil impossible).elim
    · rw [events, capacityEventsMatch, invocationEventsOf]
      by_cases fit : destinationFits k.values
      · have zero := early.resolve_left (fun bad => bad fit)
        rw [if_pos fit, if_neg (not_not_intro fit), if_pos zero]
        rfl
      · rw [if_neg fit, if_pos fit]
        rfl
  have fit : destinationFits k.values := Classical.not_not.mp (fun bad => early (Or.inl bad))
  have positive : 0 < k.values.count := Nat.pos_of_ne_zero (fun h => early (Or.inr h))
  let checkedCapacity := afterCapacity base s.cpu
  let checkedSetup := afterSetup base checkedCapacity
  have cap := capacityReadOnly base s.cpu
  have setup := setupReadOnly base checkedCapacity
  have readonly : ReadOnly s.cpu checkedSetup := cap.trans setup
  obtain ⟨order, room⟩ := (fits_capacity s.cpu k.values rfl rfl rfl).mp fit
  have nonempty : requested s.cpu ≠ 0#64 := by
    intro zero
    have count : k.values.count = 0 := congrArg BitVec.toNat zero
    omega
  obtain ⟨capacityPC, keep0,keep1,keep2,keep3,keep4,start,count⟩ :=
    capacityContinue base s.cpu order room nonempty
  obtain ⟨readStart,readExtent,readCount⟩ := h.capacityRead
  have capWalk := capacityWalk h.ready (show s.cpu.pc = site base 0 by simpa [site] using h.pc)
    readStart readExtent readCount
  have setupWalked := setupWalk (cap.ready h.ready) capacityPC (h.setupRead cap.memory keep0 keep2 keep3)
  have begin := capWalk.append setupWalked
  have ⟨setupSafe, setupBound⟩ := setupEvents h.geometry keep3 keep2 keep0
  change (setupTrace l.actualEntry (afterCapacity base s.cpu)).length ≤ 20 at setupBound
  have writtenValue : k.queue.written = (queueEnd checkedCapacity).toNat := by
    unfold queueEnd
    rw [cap.memory, keep0]
    rfl
  have baseValue : k.queue.base = (queueStart checkedCapacity).toNat := by
    unfold queueStart
    rw [cap.memory, keep0]
    rfl
  have offValue : k.values.offset = (inputOffset checkedCapacity).toNat := by
    unfold inputOffset
    rw [cap.memory, keep2]
    rfl
  have countValue : k.values.count = (reg checkedCapacity 6).toNat := by rw [count]; rfl
  have extentValue : k.values.arenaExtent = (outerExtent checkedCapacity).toNat := by
    unfold outerExtent
    rw [cap.memory, keep3]
    rfl
  have headValue : k.queue.head = (queueLink checkedCapacity).toNat := by
    unfold queueLink
    rw [cap.memory, keep0]
    rfl
  have setupTraceEq : setupTrace l.actualEntry checkedCapacity = setupEventsOf k :=
    setupEventsMatch k checkedCapacity keep0 keep2 keep3 writtenValue baseValue offValue countValue extentValue
  have checked := setupMatchesQueue checkedCapacity k.queue k.values
    writtenValue baseValue offValue countValue extentValue
  have finish {es : List Access} {out : CPU} (walk : Walk base resume es s.cpu out)
      (pc : out.pc = resume) (live : out.status = .Running) (core : CoreFrame s.cpu out)
      (perms : out.mem.perm = s.cpu.mem.perm) :
      let t := {s with cpu := out}
      (machine os).run l s es t ∧ (machine os).abi l s t :=
    ⟨⟨walk.execute pc live,rfl⟩, pc, live, congrArg (·.sp) core.2, core.1, core.2, perms, rfl⟩
  by_cases good : SetupChecks checkedCapacity
  · obtain ⟨pc,rem,arena,extent,dst,skip,amount,head⟩ := setupContinue base checkedCapacity good
    have remain : (reg checkedSetup 0).toNat = k.queue.written - k.queue.base := by
      rw [rem, queueArithmetic _ good.2.1 good.2.2.2.1, writtenValue, baseValue]
    have extentWord : (16 : Word) ≤ outerExtent checkedCapacity := good.2.2.2.2.2
    have skipWord : queueStart checkedCapacity ≤ inputOffset checkedCapacity := good.2.2.2.1
    have cursor : Cursor base k 0 checkedSetup := by
      refine ⟨pc, arena.trans keep1, ?_, ?_, ?_⟩
      · rw [extent, BitVec.toNat_sub_of_le extentWord, extentValue]
        change 16 ≤ (outerExtent checkedCapacity).toNat at extentWord
        change _ = _ - 16 + 16
        omega
      · have region : destination k = ⟨address k.dst k.values.destinationStart,k.values.count⟩ :=
          if_pos fit
        rw [dst, keep4, start, address_zero, region]
        change reg s.cpu 4 + dstStart s.cpu = reg s.cpu 4 + BitVec.ofNat 64 (dstStart s.cpu).toNat
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · rw [amount, ← countValue, Nat.zero_add]
    have loans : LoopLoans os.profile k s.cpu := ⟨h.read, h.write⟩
    have same : ArenaStable k s.cpu.mem checkedSetup.mem := fun i _ =>
      congrArg (fun m : Memory => m.read8 (address k.arena i)) readonly.memory
    have skipEmpty (empty : reg checkedSetup 6 = 0#64) : reg checkedSetup 5 = 0#64 := by
      have zero : k.values.count = 0 := countValue.trans (congrArg BitVec.toNat (amount.symm.trans empty))
      omega
    obtain ⟨es, out, tail, outcome, tailSafe, tailBound, tailTrace⟩ := runTraversal h.geometry fit rfl _ _ _ remain cursor
      (loans.readOnly readonly) (readonly.ready h.ready) (readonly.core.link.trans h.link) same skipEmpty
    let work := traverse k.values.arenaExtent (metadata s.cpu.mem.read64 k.arena)
      k.queue.head (k.queue.written - k.queue.base) (k.values.offset - k.queue.base) k.values.count
    have workEq : traverse k.values.arenaExtent (metadata s.cpu.mem.read64 k.arena)
        (reg checkedSetup 7).toNat (k.queue.written - k.queue.base)
        (reg checkedSetup 5).toNat (reg checkedSetup 6).toNat = work := by
      unfold work
      rw [head, skip, amount, headValue, countValue, offValue, baseValue]
      rw [skipBytes, BitVec.toNat_sub_of_le skipWord]
    change CursorRun k resume 0 checkedSetup out s.cpu.mem _ at outcome
    rw [workEq] at outcome
    let t := {s with cpu := out}
    obtain ⟨run,abi⟩ := finish (begin.append tail) outcome.pc outcome.live
      (readonly.core.trans outcome.core) (outcome.perms.trans (congrArg (·.perm) readonly.memory))
    have ref := reference_from_traversal k.values k.queue (metadata s.cpu.mem.read64 k.arena)
      (fun i => UInt8.ofBitVec (s.cpu.mem.read8 (address k.arena i))) fit positive (checked.mp good).1
    have resultEq : result (machine os) k s = if work.valid then
        .copied (work.sourceOffsets.map fun i => UInt8.ofBitVec (s.cpu.mem.read8 (address k.arena i)))
        else .invalidArgument := ref
    refine ⟨_,t,run,(fun a w r => outcome.readable a w (by rw [readonly.memory]; exact r)),
      abi,⟨?_,?_,?_⟩,(capEvents.append setupSafe).append tailSafe, ?_,
      (begin.append tail).ordinary, ?_⟩
    · change reg out 0 = (result (machine os) k s).status.toBitVec
      rw [outcome.status, resultEq]
      cases work.valid <;> rfl
    · intro bytes ok
      change result (machine os) k s = .copied bytes at ok
      rw [resultEq] at ok
      cases valid : work.valid with
      | false => rw [valid] at ok; cases ok
      | true =>
        rw [valid] at ok
        cases ok
        change snapshot out.mem.read8 (destination k).base k.values.count = _
        have size : work.sourceOffsets.length = k.values.count := by
          rw [valid] at resultEq
          have eq : reference k.values k.queue (metadata s.cpu.mem.read64 k.arena)
              (fun i => UInt8.ofBitVec (s.cpu.mem.read8 (address k.arena i))) = _ := resultEq
          simpa using copied_length k.values k.queue (metadata s.cpu.mem.read64 k.arena)
            (fun i => UInt8.ofBitVec (s.cpu.mem.read8 (address k.arena i))) eq
        apply List.ext_getElem
        · simp [snapshot, size]
        · intro i hi hj
          simp only [snapshot, List.getElem_map, List.getElem_range]
          have index : i < work.sourceOffsets.length := by simpa only [List.length_map] using hj
          exact congrArg UInt8.ofBitVec (by simpa only [Nat.zero_add] using (outcome.copied i index))
    · intro a outOfBounds
      change out.mem.read8 a = s.cpu.mem.read8 a
      rw [outcome.untouched _ (fun i hi => ?_), readonly.memory]
      simp only [Nat.zero_add]
      intro eq
      have w := traversal_write_bound k.values.arenaExtent (metadata s.cpu.mem.read64 k.arena)
        k.queue.head (k.queue.written - k.queue.base) (k.values.offset - k.queue.base) k.values.count
      change work.sourceOffsets.length ≤ k.values.count at w
      exact outOfBounds (eq.symm ▸ (fits_output_address h.geometry fit (show i < k.values.count by omega)).contains
        (by decide))
    · simp only [List.length_append]
      rw [amount, ← countValue] at tailBound
      change es.length ≤ 16 + 24 * (k.queue.written - k.queue.base) + 8 * k.values.count at tailBound
      have queuedBound : k.queue.written - k.queue.base ≤ (key l s).values.arenaExtent :=
        (checked.mp good).1.2.2.2
      change _ ≤ workBound k
      change _ ≤ k.values.arenaExtent at queuedBound
      unfold workBound
      omega
    · change (capacityTrace l.actualEntry s.cpu ++ setupTrace l.actualEntry checkedCapacity) ++ es =
        invocationEventsOf k _
      rw [invocationEventsOf, if_neg (not_not_intro fit), if_neg (Nat.ne_of_gt positive),
        if_pos (checked.mp good), capacityEventsMatch, setupTraceEq, List.append_assoc, tailTrace,
        head, skip, amount, ← headValue, ← countValue, skipBytes, BitVec.toNat_sub_of_le skipWord,
        ← offValue, ← baseValue]
  · let out := statusTail resume 60 checkedSetup
    let t := {s with cpu := out}
    have tail := returnAt (Or.inl rfl) (readonly.ready h.ready) (setupReject _ _ good)
      (readonly.core.link.trans h.link)
    have preserved := readonly.trans (statusTailReadOnly resume 60 checkedSetup)
    obtain ⟨run, abi⟩ := finish (begin.append tail) rfl (preserved.ready h.ready).live preserved.core
      (congrArg (·.perm) preserved.memory)
    have bad : result (machine os) k s = .invalidArgument := setupErrorReference k fit positive
      (fun valid => good (checked.mpr valid)) _ _
    have exitEvents : Events os k [idle base 60, idle base 61] :=
      safeIdleTrace h.geometry (is := [60,61]) (by simp)
    refine ⟨_, t, run, (by dsimp only [t]; rw [preserved.memory]; exact fun _ _ r => r),
      abi, ⟨?_, ?_, fun a _ => congrArg (fun m : Memory => m.read8 a) preserved.memory⟩,
      (capEvents.append setupSafe).append exitEvents, ?_, (begin.append tail).ordinary, ?_⟩
    · change reg (statusTail resume 60 checkedSetup) 0 = (result (machine os) k s).status.toBitVec
      rw [statusTailResult, bad]
      rfl
    · intro bytes eq
      change result (machine os) k s = .copied bytes at eq
      rw [bad] at eq
      cases eq
    · simp only [List.length_append, List.length_cons, List.length_nil]
      change _ ≤ workBound k
      unfold workBound
      omega
    · change (capacityTrace l.actualEntry s.cpu ++ setupTrace l.actualEntry checkedCapacity) ++
          [idle base 60, idle base 61] = invocationEventsOf k _
      rw [invocationEventsOf, if_neg (not_not_intro fit), if_neg (Nat.ne_of_gt positive),
        if_neg (fun checks => good (checked.mpr checks)), capacityEventsMatch, setupTraceEq, List.append_assoc]
      rfl

theorem runDeterministic {os : OS} {l : Load os.profile} {s t t' : State} {es es' : List Access}
    (run : (machine os).run l s es t) (run' : (machine os).run l s es' t') :
    es = es' ∧ t = t' := by
  obtain ⟨traces, cpus⟩ := run.1.deterministic run'.1
  refine ⟨traces, ?_⟩
  have guests := run.2.trans run'.2.symm
  have restore := congrArg (fun u : State => {u with cpu := t.cpu}) guests
  calc
    t = {t with cpu := t.cpu} := by cases t; rfl
    _ = {t' with cpu := t.cpu} := restore
    _ = {t' with cpu := t'.cpu} := congrArg (fun cpu => {t' with cpu := cpu}) cpus
    _ = t' := by cases t'; rfl

theorem Loaded.readable {os : OS} {l : Load os.profile} {s t : State} {es : List Access}
    (h : Loaded os l s) (run : (machine os).run l s es t) :
    ∀ a w, s.cpu.mem.canRead a w = true → t.cpu.mem.canRead a w = true := by
  obtain ⟨_, _, known, keeps, _⟩ := h.runFunctional
  obtain ⟨rfl, rfl⟩ := runDeterministic run known
  exact keeps

theorem Loaded.certified {os : OS} {l : Load os.profile} {s t : State} {es : List Access}
    (h : Loaded os l s) (run : (machine os).run l s es t) :
    (machine os).abi l s t ∧ Disclosure (machine os) (key l s) s t ∧ Events os (key l s) es ∧
    es.length ≤ workBound (key l s) ∧
    (∀ e ∈ es, (machine os).ordinary l.actualEntry e) ∧
    es = invocationEventsOf (key l s) (metadata s.cpu.mem.read64 (key l s).arena) := by
  obtain ⟨es', t', known, _, facts⟩ := h.runFunctional
  obtain ⟨rfl, rfl⟩ := runDeterministic run known
  exact facts

theorem traceAgree {os : OS} : Pair (machine os) Eq := by
  intro l s es t l' s' es' t' loaded loaded' run run' agreement
  have left := (loaded.certified run).2.2.2.2.2
  have right := (loaded'.certified run').2.2.2.2.2
  change key l s = key l' s' ∧
    (∀ link, s.publicHeader link → metadata s.cpu.mem.read64 (key l s).arena link =
      metadata s'.cpu.mem.read64 (key l s).arena link) at agreement
  rw [left, right, ← agreement.1]
  apply invocationEventsPublic
  intro fit positive queue link remaining visit header
  exact agreement.2 link (loaded.provenance.metadataPublic fit positive queue link remaining visit header)

end Quic.StreamRead.ARM64
