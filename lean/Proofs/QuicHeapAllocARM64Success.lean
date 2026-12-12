import Proofs.QuicHeapAllocARM64Take
import Proofs.QuicHeapAllocARM64Exhausted
import Proofs.QuicHeapAllocARM64SplitLoop
import Proofs.QuicHeapAllocARM64Finish

namespace Quic.HeapAlloc.ARM64
open Arm64 Registered Quic.Baseline
open Quic.Put24.Contract (Load Profile)

def successTrace (p : Buffers) (start want k offset next : Nat) : List Event :=
  regularPrefix p want ++ scanTo p want k ++ takeTrace p start k offset next ++
    allSplitEvents p start offset want k ++ allocationTail p (p.state + BitVec.ofNat 64 (start + offset))

private theorem splits_length (p : Buffers) (start offset : Nat) (ks : List Nat) :
    (ks.flatMap (splitEvents p start offset)).length = 13 * ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.flatMap_cons, List.length_append, ih, splitEvents, List.length_cons, List.length_nil]
    omega

theorem success_trace_length {p : Buffers} {start want k offset next : Nat}
    (lo : want ≤ k) (hi : k < 64) : (successTrace p start want k offset next).length ≤ 1400 := by
  simp only [successTrace, regularPrefix, List.length_append, order_trace_length, scan_to_length,
    entryTrace, takeTrace, unlinkPrefix, allSplitEvents, allocationTail, splits_length, splitList,
    List.length_reverse, List.length_map, List.length_range, List.length_cons, List.length_nil]
  split <;> simp only [List.length_cons, List.length_nil] <;> omega

private theorem early_writes_above_used {mem : Bytes} {extent : Nat}
    (heap : Heap mem extent) (order offset next want : Nat) :
    ∀ w ∈ takeWrites heap.start order next ++ allSplitWrites heap.start offset want order,
      960 + 8 ≤ w.offset := by
  have bound := heap.containsHeap.1
  unfold fixedBytes at bound
  intro w memW
  rw [List.mem_append] at memW
  rcases memW with h | h
  · unfold takeWrites at h
    simp only [List.mem_cons] at h
    rcases h with rfl | tail
    · change 968 ≤ 968 + order * 8
      omega
    · split at tail
      · exact False.elim (List.not_mem_nil tail)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
        subst w
        change 968 ≤ heap.start + next + 16
        omega
  · unfold allSplitWrites at h
    obtain ⟨k, _, has⟩ := List.mem_flatMap.mp h
    simp only [splitWrites, List.mem_cons, List.not_mem_nil, or_false] at has
    rcases has with rfl | rfl | rfl | rfl | rfl <;> dsimp only [headField] <;> omega

private theorem transport_heap {p : Buffers} {m m' : Memory} (eq : m' = m)
    (heap : Heap (stateBytes (bytes m) p) p.extent) :
    ∃ h' : Heap (stateBytes (bytes m') p) p.extent, h'.start = heap.start ∧ h'.top = heap.top := by
  subst m'
  exact ⟨heap, rfl, rfl⟩

set_option maxHeartbeats 3000000 in
theorem success_execution {profile : Profile} {load : Load profile} {a : Invocation}
    (e : LoadedEntry load a) :
    let p := buffers load.actualEntry a
    let m := stateBytes (bytes a.initial.mem) p
    ∀ (h : Heap m p.extent) (want k offset : Nat),
    select m (blockBytes h.top) (requestWord (bytes a.initial.mem) p) = some (want, k, offset) →
    let events := successTrace p h.start want k offset (readLE m (h.start + offset + 8) 8)
    ∃ t, Steps p.entry events a.initial t ∧ t.pc = returnPC load ∧ reg t 0 = 0 ∧
      bytes t.mem = outputBytes (bytes a.initial.mem) p ∧
      (∀ event ∈ events, permitted p image.length 0 event) ∧ events.length ≤ 1400 ∧
      t.status = a.initial.status ∧ t.sp = a.initial.sp ∧ t.vregs = a.initial.vregs ∧
      ∀ r : BitVec 5, 18 ≤ r.toNat → t.regs.read r = a.initial.regs.read r := by
  dsimp only
  intro h want k offset choice
  let p := buffers load.actualEntry a
  let m := stateBytes (bytes a.initial.mem) p
  let n := requestWord (bytes a.initial.mem) p
  let next := readLE m (h.start + offset + 8) 8
  obtain ⟨wanted, lo, hi, kBound, atHead, hasHead⟩ := selection_bounds choice
  obtain ⟨minimum, _, enough, _⟩ := request_some wanted
  have fits : n + 16 ≤ blockBytes h.top := Nat.le_trans enough (block_le_block.mpr (Nat.le_trans lo hi))
  have extent : fixedBytes ≤ p.extent := by
    change fixedBytes ≤ (buffers load.actualEntry a).extent
    have room := h.containsHeap
    omega
  obtain ⟨w, wTop, request, s, orderRun, head, target, state, output, link, sp, vectors, saved, raw⟩ :=
    entry_request_regular e h fits
  have same : w = want := Option.some.inj (request.symm.trans wanted)
  subst w
  have readable : ∀ v w, inside p.stateRegion v w → a.initial.mem.canRead v w = true :=
    fun v w loc => e.readable v w (Or.inl loc)
  obtain ⟨q, scan, at24, scanned, q9, q10, q14⟩ :=
    @find_head p a.initial.mem s h n want wanted wTop head e.leases readable (some (want, k, offset)) choice
  have qMem : q.mem = a.initial.mem := scanned.1.trans head.bytes
  obtain ⟨qHeap, sameStart, sameTop⟩ := @transport_heap p a.initial.mem q.mem qMem h
  have qPick : select (stateBytes (bytes q.mem) p) (blockBytes qHeap.top) n = some (want, k, offset) := by
    rw [sameTop, qMem]
    exact choice
  have qW (v : Word) (w : Nat) (loc : inside p.stateRegion v w) : q.mem.canWrite v w = true := by
    rw [qMem]
    exact e.writable v w (Or.inl loc)
  have qR (v : Word) (w : Nat) (loc : inside p.stateRegion v w) : q.mem.canRead v w = true := by
    rw [qMem]
    exact readable v w loc
  have qKeep (r : BitVec 5) (ne9 : r ≠ 9) (ne10 : r ≠ 10) (ne14 : r ≠ 14) :
      reg q r = reg s r := scanned.2.2.2.2.1 r ne9 ne10 ne14
  have qImg : HasImage p.entry q.mem := by rw [qMem]; exact e.image
  obtain ⟨u, takeRun, uPC, uImg, uBytes, u8, u1, takeFrame, takeWritable, takeReadable, takeSafe⟩ :=
    @unlink_reference p q n want k offset qHeap qPick e.leases qImg
      (scanned.2.1.trans head.live) at24 ((qKeep 0 (by decide) (by decide) (by decide)).trans state) q9
      ((qKeep 12 (by decide) (by decide) (by decide)).trans head.lists)
      ((qKeep 13 (by decide) (by decide) (by decide)).trans head.none) q14 qR qW
  rw [sameStart] at takeRun uBytes u8 u1 takeSafe
  rw [qMem] at takeRun uBytes takeSafe
  have aHead : readLE m (headField k) 8 ≠ noBlock := by exact atHead ▸ hasHead
  obtain ⟨selected, _⟩ := selected_free h kBound aHead
  rw [← atHead] at selected
  have blockBounds := offset_free_bounds h selected
  have blockLow : fixedBytes ≤ h.start + offset := by have l := h.containsHeap.1; omega
  have blockFit : h.start + offset + 16 ≤ p.extent := by change h.start + offset + 16 ≤ (buffers load.actualEntry a).extent; have l := blockBounds.2; omega
  have splitHead : SplitHead p u h.start offset want k :=
    ⟨uPC, takeFrame.live.trans (scanned.2.1.trans head.live), uImg, u8,
     (takeFrame.regs 14 (by decide) (by decide) (by decide)).trans q14,
     (takeFrame.regs 9 (by decide) (by decide) (by decide)).trans q9,
     (takeFrame.regs 10 (by decide) (by decide) (by decide)).trans q10,
     (takeFrame.regs 11 (by decide) (by decide) (by decide)).trans
       ((qKeep 11 (by decide) (by decide) (by decide)).trans target),
     (takeFrame.regs 12 (by decide) (by decide) (by decide)).trans
       ((qKeep 12 (by decide) (by decide) (by decide)).trans head.lists),
     (takeFrame.regs 13 (by decide) (by decide) (by decide)).trans
       ((qKeep 13 (by decide) (by decide) (by decide)).trans head.none)⟩
  obtain ⟨z, divide, zPC, zImg, divided, _, cap, zBytes, splitSafe⟩ :=
    split_reference h selected e.leases splitHead minimum lo (Nat.le_refl _) kBound
      (fun v w loc => (takeWritable v w).trans (qW v w loc))
  let updates := takeWrites h.start k next ++ allSplitWrites h.start offset want k
  have earlyBytes : bytes z.mem =
      (updates.map (relocate p)).foldl (fun m w => w.apply m) (bytes a.initial.mem) := by
    unfold updates
    rw [List.map_append, List.foldl_append, zBytes, uBytes]
  let used := readLE m 960 8
  have usedLive : readLE (stateBytes (bytes z.mem) p) 960 8 = used := by
    rw [earlyBytes, relocate_writes]
    exact read_preserved_below m updates 960 8 (early_writes_above_used h k offset next want)
  have zKeep (r : BitVec 5) (ne9 : r ≠ 9) (ne10 : r ≠ 10) (ne15 : r ≠ 15)
      (ne16 : r ≠ 16) (ne17 : r ≠ 17) (ne1 : r ≠ 1) (ne8 : r ≠ 8) (ne14 : r ≠ 14) :
      reg z r = reg s r :=
    (divided.regs r ne9 ne10 ne15 ne16 ne17).trans
      ((takeFrame.regs r ne1 ne8 ne15).trans (qKeep r ne9 ne10 ne14))
  have zBlock : reg z 1 = p.state + BitVec.ofNat 64 (h.start + offset) :=
    (divided.regs 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans u1
  have zW : ∀ v w, inside p.stateRegion v w ∨ inside p.payloadRegion v w → z.mem.canWrite v w = true := by
    intro v w loc
    rw [divided.writable, takeWritable, qMem]
    exact e.writable v w loc
  have zR : ∀ v w, inside p.stateRegion v w → z.mem.canRead v w = true :=
    fun v w loc => divided.readable v w (takeReadable v w (qR v w loc))
  obtain ⟨t, finish, ret, status, finalBytes, tLive, tSp, tVec, tRaw, tSaved, finishSafe⟩ :=
    @finish_reference p z (h.start+offset) want used e.leases zImg (divided.live.trans splitHead.live)
      zPC ((zKeep 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans state)
      ((zKeep 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans output)
      zBlock cap ((zKeep 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans target)
      blockLow blockFit (by omega) usedLive zR zW
  have run := steps_append (steps_append (steps_append (steps_append orderRun scan) takeRun) divide) finish
  obtain ⟨_, _, _, _, linkedRet, _, _, _, _⟩ := e.linked
  have retAddr : t.pc = returnPC load := ret.trans
    ((zKeep 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (link.trans linkedRet))
  have exactBytes : bytes t.mem = outputBytes (bytes a.initial.mem) p := by
    rw [finalBytes, earlyBytes, ← List.foldl_append, ← List.map_append]
    rw [← relocated_output h]
    have ref : expected (bytes a.initial.mem) p =
        ⟨h.start + offset + 16, updates ++ allocationWrites (h.start+offset) want used⟩ := by
      unfold expected result
      rw [h.size, choice, h.startWord]
      rfl
    rw [ref]
  refine ⟨t, run, retAddr, status, exactBytes, ?_, success_trace_length lo kBound,
    tLive.trans (divided.live.trans (takeFrame.live.trans (scanned.2.1.trans (head.live.trans e.live.symm)))),
    tSp.trans (divided.sp.trans (takeFrame.sp.trans (scanned.2.2.1.trans sp))),
    tVec.trans (divided.vectors.trans (takeFrame.vectors.trans (scanned.2.2.2.1.trans vectors))), ?_⟩
  · intro ev seen
    simp only [successTrace, List.mem_append] at seen
    rcases seen with (((orderStep | scanStep) | takeStep) | splitStep) | finishStep
    · exact regular_trace_permitted e.leases extent want ev orderStep
    · exact scan_to_permitted e.leases kBound extent ev scanStep
    · exact takeSafe ev takeStep
    · exact splitSafe ev splitStep
    · exact finishSafe ev finishStep
  · intro r high
    have n (j : BitVec 5) (low : j.toNat < 18) : r ≠ j := by intro eq; subst r; omega
    by_cases rz : r = 31#5
    · subst r
      exact tRaw.trans (divided.raw.trans (takeFrame.raw.trans (scanned.2.2.2.2.2.trans raw)))
    · have agree := (tSaved r (n 0 (by decide)) (n 1 (by decide)) (n 9 (by decide))).trans
        ((zKeep r (n 9 (by decide)) (n 10 (by decide)) (n 15 (by decide)) (n 16 (by decide))
          (n 17 (by decide)) (n 1 (by decide)) (n 8 (by decide)) (n 14 (by decide))).trans (saved r high))
      simpa [reg, State.readReg64, rz] using agree

end Quic.HeapAlloc.ARM64
