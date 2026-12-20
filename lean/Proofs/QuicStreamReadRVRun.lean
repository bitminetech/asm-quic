import Proofs.QuicStreamReadRVEntry

noncomputable section
namespace Quic.StreamRead.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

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

theorem Loaded.runFunctional {l : Load .linuxRV} {s : Guest} (h : Loaded l s) :
    ∃ t, machine.run l s (invocationTrace l s) t ∧ RetainsRAM s.machine t.machine ∧
      (t.machine.regs.get? .x10).isSome ∧
      machine.abi l s t ∧ Disclosure machine (key l s) s t := by
  let k := key l s
  let b := l.actualEntry
  let md := metadata (read64 s) k.arena
  let payload := fun i => UInt8.ofBitVec (liveByte s s.machine (address k.arena i))
  have close {m : RAMMachine} (w : Executes b (invocationTrace l s) s.machine m)
      (info : Stable s m) (pc : m.regs.get? .PC = some (continuation l))
      (disclosed : Disclosure machine k s {s with machine := m}) :
      ∃ t, machine.run l s (invocationTrace l s) t ∧ RetainsRAM s.machine t.machine ∧
      (t.machine.regs.get? .x10).isSome ∧
      machine.abi l s t ∧ Disclosure machine k s t :=
    ⟨{s with machine := m}, ⟨w.finish h pc, rfl⟩, info.resident,
      info.present (h.registers _ (by simp)), ⟨pc, info.framed, info.model, rfl⟩, disclosed⟩
  have early {m : RAMMachine} {es : List Access} (w : Executes b es s.machine m)
      (info : Stable s m) (mem : m.mem = s.machine.mem)
      (site : Nat) (pc : At b m site) (which : site = 180 ∨ site = 184 ∨ site = 188)
      (trace : invocationTrace l s = es ++ retTrace b site)
      (spec : (if site = 180 then 2#64 else if site = 184 then 1#64 else 0#64) =
        (result machine k s).status.toBitVec)
      (out : ∀ bytes, result machine k s = .copied bytes → k.values.count = 0 ∧ bytes = []) :
      ∃ t, machine.run l s (invocationTrace l s) t ∧ RetainsRAM s.machine t.machine ∧
      (t.machine.regs.get? .x10).isSome ∧
      machine.abi l s t ∧ Disclosure machine k s t := by
    obtain ⟨t, ret, stable, same, returned, status⟩ := statusRet h info site pc which
    have walk : Executes b (invocationTrace l s) s.machine t := trace ▸ append w ret
    apply close walk stable returned
    refine ⟨status.trans spec, ?_, ?_⟩
    · intro bytes copied
      obtain ⟨n, rfl⟩ := out bytes copied
      change snapshot (liveByte s t) (destination k).base k.values.count = []
      rw [n]
      rfl
    · intro a _
      change liveByte s t a = liveByte s s.machine a
      unfold liveByte
      rw [same, mem]
  have invocation : invocationTrace l s = capacityTrace l s ++
      (if ¬ destinationFits k.values then retTrace b 184
       else if k.values.count = 0 then retTrace b 188
       else setupTrace l s ++
         if setupValid l s then
           loopTrace l s (initialBound l s) (initialRemaining l s) (headWord l s)
             (initialDst l s) (initialSkip l s) (capacityCount l s)
         else retTrace b 180) := rfl
  obtain ⟨mid, cap, ck⟩ := capacityWalk h
  have capPC : At b mid (if ¬ destinationFits k.values then 184 else if k.values.count = 0 then 188 else 26) := ck.pc
  by_cases fit : destinationFits k.values
  · by_cases zero : k.values.count = 0
    · have pc : At b mid 188 := by simpa only [if_neg (not_not_intro fit), if_pos zero] using capPC
      have trace : invocationTrace l s = capacityTrace l s ++ retTrace b 188 := by
        rw [invocation, if_neg (not_not_intro fit), if_pos zero]
      have spec : result machine k s = .copied [] := by
        have room : k.values.destinationStart + k.values.count ≤ k.values.destinationExtent := fit
        change reference k.values k.queue md payload = _
        rw [reference, if_neg (Nat.not_lt.mpr room), if_pos zero]
      refine early cap ck.info ck.mem 188 pc (Or.inr (Or.inr rfl)) trace ?_ ?_
      · rw [spec]
        rfl
      · intro bytes copied
        rw [spec] at copied
        cases copied
        exact ⟨zero, rfl⟩
    obtain ⟨setupState, setupWalked, setup⟩ := setupWalk h ck fit zero
    by_cases valid : setupValid l s
    · have route := setupCursor setup valid
      have output : initialDst l s = address (destination k).base 0 := by
        rw [address_zero]
        exact dstStart l s fit
      have initialCounter : 0 + (capacityCount l s).toNat = k.values.count := Nat.zero_add _
      have noSkip : capacityCount l s = 0 → initialSkip l s = 0 :=
        fun empty => (zero ((wordZero _).mp empty)).elim
      obtain ⟨t, tail, outcome⟩ :=
        runTraversal h fit _ 0 setupState _ _ _ _ _ _ rfl route output initialCounter noSkip
      let work := traverse k.values.arenaExtent md k.queue.head (k.queue.written - k.queue.base)
        (k.values.offset - k.queue.base) k.values.count
      have got : LoopResult l s setupState t 0 work := by
        unfold work
        rw [← setupRemaining l s valid, ← setupSkip l s valid]
        exact outcome
      have walk : Executes b (invocationTrace l s) s.machine t := by
        rw [invocation, if_neg (not_not_intro fit), if_neg zero, if_pos valid]
        exact append cap (append setupWalked tail)
      have spec : result machine k s =
          if work.valid then .copied (work.sourceOffsets.map payload) else .invalidArgument :=
        reference_from_traversal k.values k.queue md payload fit (Nat.pos_of_ne_zero zero)
          ((setupFit l s).mp valid).1
      apply close walk got.info got.pc
      refine ⟨?_, ?_, ?_⟩
      · change reg t .x10 = (result machine k s).status.toBitVec
        rw [got.status, spec]
        cases work.valid <;> rfl
      · intro bytes ok
        change result machine k s = .copied bytes at ok
        rw [spec] at ok
        cases outcomeValid : work.valid with
        | false => rw [outcomeValid] at ok; cases ok
        | true =>
          rw [outcomeValid] at ok
          cases ok
          change snapshot (liveByte s t) (destination k).base k.values.count = _
          have size : work.sourceOffsets.length = k.values.count := by
            rw [outcomeValid] at spec
            have eq : reference k.values k.queue md payload = _ := spec
            simpa using copied_length k.values k.queue md payload eq
          apply List.ext_getElem
          · simp [snapshot, size]
          · intro i hi hj
            simp only [snapshot, List.getElem_map, List.getElem_range]
            have index : i < work.sourceOffsets.length := by simpa only [List.length_map] using hj
            exact congrArg UInt8.ofBitVec (by simpa only [Nat.zero_add] using got.bytes i index)
      · intro a outside
        change liveByte s t a = liveByte s s.machine a
        rw [got.untouched _ (fun i hi => ?_)]
        · unfold liveByte
          rw [setup.mem]
        · simp only [Nat.zero_add]
          intro eq
          have w := traversal_write_bound k.values.arenaExtent md k.queue.head
            (k.queue.written - k.queue.base) (k.values.offset - k.queue.base) k.values.count
          change work.sourceOffsets.length ≤ k.values.count at w
          exact outside (eq.symm ▸ (fits_output_address h.geometry fit (show i < k.values.count by omega)).contains (by decide))
    · have pc : At b setupState 180 := by simpa only [if_neg valid] using setup.pc
      have trace : invocationTrace l s = (capacityTrace l s ++ setupTrace l s) ++ retTrace b 180 := by
        rw [invocation, if_neg (not_not_intro fit), if_neg zero, if_neg valid, List.append_assoc]
      have spec : result machine k s = .invalidArgument :=
        setupErrorReference k fit (Nat.pos_of_ne_zero zero) (fun pass => valid ((setupFit l s).mpr pass)) md payload
      refine early (append cap setupWalked) setup.info setup.mem 180 pc (Or.inl rfl) trace ?_ ?_
      · rw [spec]
        rfl
      · intro bytes copied
        rw [spec] at copied
        cases copied
  · have pc : At b mid 184 := by simpa only [if_pos fit] using capPC
    have trace : invocationTrace l s = capacityTrace l s ++ retTrace b 184 := by
      rw [invocation, if_pos fit]
    have room : ¬ k.values.destinationStart + k.values.count ≤ k.values.destinationExtent := fit
    have spec : result machine k s = .bufferTooSmall := by
      change reference k.values k.queue md payload = _
      rw [reference, if_pos (Nat.lt_of_not_ge room)]
    refine early cap ck.info ck.mem 184 pc (Or.inr (Or.inl rfl)) trace ?_ ?_
    · rw [spec]
      rfl
    · intro bytes copied
      rw [spec] at copied
      cases copied

theorem Loaded.statusPresent {l : Load .linuxRV} {s t : Guest} {es : List Access}
    (h : Loaded l s) (run : machine.run l s es t) : (t.machine.regs.get? .x10).isSome := by
  obtain ⟨u, known, _, keeps, _⟩ := h.runFunctional
  rw [(Steps.deterministic run.1 known.1).2]
  exact keeps

theorem Loaded.resident {l : Load .linuxRV} {s t : Guest} {es : List Access}
    (h : Loaded l s) (run : machine.run l s es t) : RetainsRAM s.machine t.machine := by
  obtain ⟨u, known, keeps, _⟩ := h.runFunctional
  rw [(Steps.deterministic run.1 known.1).2]
  exact keeps

theorem Loaded.certified {l : Load .linuxRV} {s t : Guest} {es : List Access}
    (h : Loaded l s) (run : machine.run l s es t) :
    machine.abi l s t ∧ Disclosure machine (key l s) s t ∧ es = invocationTrace l s := by
  obtain ⟨u, known, _, _, abi, spec⟩ := h.runFunctional
  obtain ⟨trace, same⟩ := Steps.deterministic run.1 known.1
  have guest : t = u := by
    have eq := run.2.trans known.2.symm
    cases t
    cases u
    cases eq
    cases same
    rfl
  exact ⟨guest ▸ abi, guest ▸ spec, trace⟩

end Quic.StreamRead.RISCV64
