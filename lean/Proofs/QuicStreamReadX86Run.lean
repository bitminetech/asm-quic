import Proofs.QuicStreamReadX86Entry

namespace Quic.StreamRead.X86_64

open X86 Quic.Baseline Quic.Put24.Contract
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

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

theorem Walk.ordinary {os : OS} {base stop : Address} {s t : State} {es : List Access}
    (walk : Walk base stop es s t) : ∀ e ∈ es, (machine os).ordinary base e := by
  have obs (i : Instr) (s : Cpu) : (observe i s).pc = s.rip ∧ (observe i s).width = i.len := by
    unfold observe
    split <;> exact ⟨rfl,rfl⟩
  induction walk with
  | nil => exact fun _ h => (List.not_mem_nil h).elim
  | @cons s _ _ i fs pc _ _ _ _ _ ih =>
    intro e h
    rcases List.mem_cons.mp h with rfl | h
    · obtain ⟨a, b⟩ := obs (encodings[i.val]'(by exact i.isLt)).2 s.cpu
      have hw : ∀ j : Fin offsets.length,
          width (offsets[j.val]'(by exact j.isLt)) = (encodings[j.val]'(by exact j.isLt)).2.len := by decide +kernel
      exact ⟨offsets[i.val], List.getElem_mem i.isLt, a.trans pc, b.trans (hw i).symm⟩
    · exact ih e h

theorem Loaded.runFunctional {os : OS} {l : Load os.profile} {s : State} (h : Loaded os l s) :
    let events := invocationEvents (key l s) (metadata (s.cpu.mem.readSize .q) (key l s).arena)
    ∃ t, (machine os).run l s events t ∧ (machine os).abi l s t ∧
      Disclosure (machine os) (key l s) s t ∧ (∀ e ∈ events, (machine os).ordinary l.actualEntry e) := by
  let k := key l s
  let b := l.actualEntry
  let stop := continuation l
  let md := metadata (s.cpu.mem.readSize .q) k.arena
  let mid := {s with cpu := afterCapacity b s.cpu}
  let next := {mid with cpu := afterSetup b mid.cpu}
  have begin : Walk b stop (capacityTrace b s.cpu) s mid :=
    capacityWalk h.ready (by change s.cpu.rip = address b 0; rw [address_zero]; exact h.pc)
  obtain ⟨fr, mem, live, sp, dest, arena, stream, request, extents⟩ := capacityStable b s
  have readyMid : Ready b stop mid := h.ready.replaceCpu _ mem (live.trans h.live)
  have midSp : mid.cpu.regs.rsp = k.sp := sp
  have slot : mid.cpu.mem.readSize .q mid.cpu.regs.rsp = stop := by rw [mem, sp, h.link]
  have capSafe : CapacityChecks s.cpu ↔ destinationFits k.values := (capacityChecks l s).symm
  have closed {t : State} {es : List Access} (walk : Walk b stop es s t)
      (pc : t.cpu.rip = stop) (running : t.cpu.ms = none)
      (stack : t.cpu.regs.rsp = address s.cpu.regs.rsp 8) (frame : frame s t) :
      (machine os).run l s es t ∧ (machine os).abi l s t ∧
        (∀ e ∈ es, (machine os).ordinary b e) :=
    ⟨walk.execute pc running, ⟨pc, running, stack, frame⟩, walk.ordinary⟩
  by_cases fit : destinationFits k.values
  · obtain ⟨midPC, start, count⟩ := capacityOk b s.cpu (capSafe.mpr fit)
    by_cases zero : k.values.count = 0
    · have zeroWord : requested s.cpu = 0#64 := BitVec.eq_of_toNat_eq zero
      have tail := okReturn readyMid (by simpa only [if_pos zeroWord] using midPC) slot h.returnCanonical
      let t := {mid with cpu := popped stop (xorZero b 70 mid.cpu .rax)}
      have walk : Walk b stop (invocationEvents k md) s t := by
        unfold invocationEvents
        rw [if_neg (not_not_intro fit), if_pos zero, ← capacityEventsMatch l s]
        exact begin.append (by simpa only [okEvents, midSp] using tail)
      obtain ⟨run, abi, ord⟩ := closed walk rfl (live.trans h.live)
        (congrArg (fun a => address a 8) sp) (frameTrans fr (show frame mid t from ⟨rfl,rfl,rfl⟩))
      refine ⟨t, run, abi, ⟨?_, earlyOutput (Or.inr zero), ?_⟩, ord⟩
      · have room := fit
        unfold destinationFits at room
        change 0#64 = (result (machine os) k s).status.toBitVec
        have ordered : ¬ k.values.destinationExtent < k.values.destinationStart := by omega
        simp [result, reference, ordered, zero, Result.status]
      · intro a _
        exact congrArg (fun m : Mem => m.read a) mem
    have nonempty : requested s.cpu ≠ 0#64 := fun z => zero (congrArg BitVec.toNat z)
    have positive := Nat.pos_of_ne_zero zero
    have setupWalked : Walk b stop (setupTrace b mid.cpu) mid next :=
      setupWalk readyMid (by simpa only [if_neg nonempty] using midPC)
    obtain ⟨nextFrame, nextMem, nextLive, nextSP⟩ := setupStable b mid
    have noWrite : next.cpu.mem = s.cpu.mem := nextMem.trans mem
    have stackEq : next.cpu.regs.rsp = s.cpu.regs.rsp := nextSP.trans sp
    have readyNext : Ready b stop next := readyMid.replaceCpu _ nextMem (nextLive.trans readyMid.live)
    have slotNext : next.cpu.mem.readSize .q next.cpu.regs.rsp = stop := by rw [noWrite, stackEq, h.link]
    have prefixFrame : frame s next := frameTrans fr nextFrame
    have beginAll := begin.append setupWalked
    have written : k.queue.written = (queueEnd mid.cpu).toNat := by rw [queueEnd, mem, stream]; rfl
    have base : k.queue.base = (queueStart mid.cpu).toNat := by rw [queueStart, mem, stream]; rfl
    have off : k.values.offset = (inputOffset mid.cpu).toNat := by rw [inputOffset, mem, request]; rfl
    have amount : k.values.count = mid.cpu.regs.r9.toNat := by rw [count]; rfl
    have extent : k.values.arenaExtent = (outerExtent mid.cpu).toNat := by rw [outerExtent, mem, extents]; rfl
    have firstLink : k.queue.head = (queueLink mid.cpu).toNat := by rw [queueLink, mem, stream]; rfl
    have setupEq := setupEventsMatch k mid.cpu stream request extents written base off amount extent
    have checked := setupMatchesQueue mid.cpu k.queue k.values written base off amount extent
    by_cases good : SetupChecks mid.cpu
    · obtain ⟨pc, remain, a, ex, d, skip, cnt, link⟩ := setupAccept b mid good
      have rem : next.cpu.regs.rdi.toNat = k.queue.written - k.queue.base := by
        rw [remain, queueArithmetic _ good.2.1 good.2.2.2.1, written, base]
      have range : (16 : Val) ≤ outerExtent mid.cpu := good.2.2.2.2.2
      have skipOK : queueStart mid.cpu ≤ inputOffset mid.cpu := good.2.2.2.1
      have route : Cursor b k 0 next := by
        refine ⟨pc, a.trans arena, ?_, ?_, ?_⟩
        · rw [ex, BitVec.toNat_sub_of_le range, extent]
          change 16 ≤ (outerExtent mid.cpu).toNat at range
          change _ = _ - 16 + 16
          omega
        · have region : destination k = ⟨address k.dst k.values.destinationStart, k.values.count⟩ := if_pos fit
          rw [d, dest, start, address_zero, region]
          change s.cpu.regs.r8 + destinationStart s.cpu =
            s.cpu.regs.r8 + BitVec.ofNat 64 (destinationStart s.cpu).toNat
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        · rw [cnt, ← amount, Nat.zero_add]
      have same : ArenaStable k s.cpu.mem next.cpu.mem :=
        fun i _ => congrArg (fun m : Mem => m.read (address k.arena i)) noWrite
      have skipEmpty (empty : next.cpu.regs.r9 = 0#64) : next.cpu.regs.r10 = 0#64 :=
        (zero (amount.trans (congrArg BitVec.toNat (cnt.symm.trans empty)))).elim
      obtain ⟨t, tail, outcome⟩ :=
        runTraversal h.geometry fit h.returnCanonical _ _ _ rem route readyNext stackEq slotNext same skipEmpty
      let work := traverse k.values.arenaExtent md k.queue.head (k.queue.written - k.queue.base)
        (k.values.offset - k.queue.base) k.values.count
      have linkValue : next.cpu.regs.r11.toNat = k.queue.head := by rw [link, ← firstLink]
      have skipValue : next.cpu.regs.r10.toNat = k.values.offset - k.queue.base := by
        rw [off, base, skip, skipBytes, BitVec.toNat_sub_of_le skipOK]
      have countValue : next.cpu.regs.r9.toNat = k.values.count := by rw [cnt, ← amount]
      change CursorRun k stop 0 next t s.cpu.mem
        (traverse k.values.arenaExtent md next.cpu.regs.r11.toNat _ next.cpu.regs.r10.toNat next.cpu.regs.r9.toNat)
        at outcome
      rw [linkValue, skipValue, countValue] at outcome
      change Walk b stop (loopEvents k md next.cpu.regs.r11.toNat _ next.cpu.regs.r10.toNat next.cpu.regs.r9.toNat 0)
        next t at tail
      rw [linkValue, skipValue, countValue] at tail
      have walk : Walk b stop (invocationEvents k md) s t := by
        rw [invocationEvents, if_neg (not_not_intro fit), if_neg zero, if_pos (checked.mp good),
          ← setupEq, ← capacityEventsMatch l s]
        exact begin.append (setupWalked.append tail)
      obtain ⟨run, abi, ord⟩ := closed walk outcome.pc outcome.live
        (outcome.stack.trans (congrArg (fun a => address a 8) stackEq)) (frameTrans prefixFrame outcome.frame)
      have ref : result (machine os) k s = if work.valid then
          .copied (work.sourceOffsets.map fun i => UInt8.ofBitVec (s.cpu.mem.read (address k.arena i)))
          else .invalidArgument :=
        reference_from_traversal k.values k.queue md (fun i => UInt8.ofBitVec (s.cpu.mem.read (address k.arena i)))
          fit positive (checked.mp good).1
      refine ⟨t, run, abi, ⟨?_,?_,?_⟩, ord⟩
      · change t.cpu.regs.rax = (result (machine os) k s).status.toBitVec
        rw [outcome.status, ref]
        cases work.valid <;> rfl
      · intro bytes ok
        change result (machine os) k s = .copied bytes at ok
        rw [ref] at ok
        cases valid : work.valid with
        | false => rw [valid] at ok; cases ok
        | true =>
          rw [valid] at ok
          cases ok
          change snapshot t.cpu.mem.read (destination k).base k.values.count = _
          have size : work.sourceOffsets.length = k.values.count := by
            rw [valid] at ref
            have eq : reference k.values k.queue md
                (fun i => UInt8.ofBitVec (s.cpu.mem.read (address k.arena i))) = _ := ref
            simpa using copied_length k.values k.queue md
              (fun i => UInt8.ofBitVec (s.cpu.mem.read (address k.arena i))) eq
          apply List.ext_getElem
          · simp [snapshot, size]
          · intro i hi hj
            simp only [snapshot, List.getElem_map, List.getElem_range]
            have index : i < work.sourceOffsets.length := by simpa only [List.length_map] using hj
            exact congrArg UInt8.ofBitVec (by simpa only [Nat.zero_add] using outcome.copied i index)
      · intro a outside
        change t.cpu.mem.read a = s.cpu.mem.read a
        rw [outcome.untouched _ (fun i hi => ?_), noWrite]
        simp only [Nat.zero_add]
        intro eq
        have w := traversal_write_bound k.values.arenaExtent md k.queue.head
          (k.queue.written - k.queue.base) (k.values.offset - k.queue.base) k.values.count
        change i < work.sourceOffsets.length at hi
        change work.sourceOffsets.length ≤ k.values.count at w
        exact outside (eq.symm ▸ (fits_output_address h.geometry fit (show i < k.values.count by omega)).contains
          (by decide))
    · have bad := fun pass => good (checked.mpr pass)
      have tail := invalidReturn readyNext (setupReject b mid.cpu good) slotNext h.returnCanonical
      let t := {next with cpu := popped stop (put b 66 next.cpu .rax 2)}
      have walk : Walk b stop (invocationEvents k md) s t := by
        rw [invocationEvents, if_neg (not_not_intro fit), if_neg zero, if_neg bad, ← setupEq, ← capacityEventsMatch l s]
        exact begin.append (setupWalked.append (by simpa only [invalidEvents, stackEq] using tail))
      obtain ⟨run, abi, ord⟩ := closed walk rfl readyNext.live
        (congrArg (fun a => address a 8) stackEq) (frameTrans prefixFrame (show frame next t from ⟨rfl,rfl,rfl⟩))
      have spec : result (machine os) k s = .invalidArgument := setupErrorReference k fit positive bad md _
      refine ⟨t, run, abi, ⟨?_,?_,?_⟩, ord⟩
      · change 2#64 = (result (machine os) k s).status.toBitVec
        rw [spec]
        rfl
      · intro bytes ok
        change result (machine os) k s = .copied bytes at ok
        rw [spec] at ok
        cases ok
      · intro a _
        exact congrArg (fun m : Mem => m.read a) noWrite
  · have tail := capacityReturn readyMid (capacityReject b s.cpu (fun x => fit (capSafe.mp x))) slot h.returnCanonical
    let t := {mid with cpu := popped stop (put b 68 mid.cpu .rax 1)}
    have walk : Walk b stop (invocationEvents k md) s t := by
      rw [invocationEvents, if_pos fit, ← capacityEventsMatch l s]
      exact begin.append (by simpa only [capacityFailEvents, midSp] using tail)
    obtain ⟨run, abi, ord⟩ := closed walk rfl (live.trans h.live)
      (congrArg (fun a => address a 8) sp) (frameTrans fr (show frame mid t from ⟨rfl,rfl,rfl⟩))
    refine ⟨t, run, abi, ⟨?_, earlyOutput (Or.inl fit), ?_⟩, ord⟩
    · have room := fit
      unfold destinationFits at room
      change 1#64 = (result (machine os) k s).status.toBitVec
      simp [result, reference, Nat.lt_of_not_ge room, Result.status]
    · intro a _
      exact congrArg (fun m : Mem => m.read a) mem

theorem Loaded.certified {os : OS} {l : Load os.profile} {s t : State} {es : List Access}
    (h : Loaded os l s) (run : (machine os).run l s es t) :
    (machine os).abi l s t ∧ Disclosure (machine os) (key l s) s t ∧
      (∀ e ∈ es, (machine os).ordinary l.actualEntry e) ∧
      es = invocationEvents (key l s) (metadata (s.cpu.mem.readSize .q) (key l s).arena) := by
  obtain ⟨t', known, abi, disclosure, ord⟩ := h.runFunctional
  obtain ⟨rfl, rfl⟩ := Steps.deterministic run known
  exact ⟨abi, disclosure, ord, rfl⟩

theorem traceAgree {os : OS} : Pair (machine os) Eq := by
  intro l s es t l' s' es' t' loaded loaded' run run' agreement
  have left := (loaded.certified run).2.2.2
  have right := (loaded'.certified run').2.2.2
  change key l s = key l' s' ∧
    (∀ link, s.publicHeader link → metadata (s.cpu.mem.readSize .q) (key l s).arena link =
      metadata (s'.cpu.mem.readSize .q) (key l s).arena link) at agreement
  rw [left, right, ← agreement.1]
  apply invocationEventsPublic
  intro fit positive queue link remaining visit header
  exact agreement.2 link (loaded.provenance.metadataPublic fit positive queue link remaining visit header)

end Quic.StreamRead.X86_64
