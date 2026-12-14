import Proofs.QuicStreamDropRxX86Scope
import Proofs.QuicStreamDropRxX86Trace
import Proofs.QuicStreamDropRxX86CalleeTrace

namespace Quic.StreamDropRx.X86_64

open X86 Quic.Baseline Quic.StreamDropRx.Registered
open Quic.HeapAlloc (readLE Write Heap Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (offset_in offset_nat)
open Quic.HeapFree.X86_64 (ambient preserved)
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc (Block)
open Quic.HeapFree (allocatedBlock after writes)

def Sites (p : Buffers) (es : List Event) (offsets : List Nat) : Prop :=
  es.map Event.pc = offsets.map (addr p.entry)

theorem sites_away {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {es : List Event} {offsets : List Nat} (sites : Sites p es offsets)
    (fits : ∀ off ∈ offsets, off ∈ x86Sites) :
    ∀ e ∈ es, e.pc ≠ p.heapEntry := by
  intro e mem eq
  have found : e.pc ∈ offsets.map (addr p.entry) := sites ▸ List.mem_map_of_mem mem
  obtain ⟨off,hit,same⟩ := List.mem_map.mp found
  apply apart geo (fits _ hit) (j := 0) (by decide)
  exact (same.trans eq).trans (BitVec.add_zero _).symm

theorem CallSafe.returnPC {os : OS} {a : Invocation os} {s : Cpu}
    (geo : Geometry os.profile (buffers a)) (pc : s.rip = (buffers a).ret) : CallSafe a s := by
  intro eq
  have atRet : (buffers a).ret = addr (buffers a).heapEntry 0 :=
    (pc.symm.trans eq).trans (BitVec.add_zero _).symm
  exact False.elim (geo.returnSeparate ((buffers a).callee os.profile) (by simp)
    (atRet ▸ calleeIn geo (i := 0) (by decide)))

theorem CallSafe.checkedRound {os : OS} {a : Invocation os} {ready t : Cpu} {off next : Nat}
    {old : Cpu} (setup : CallReady a old ready off next)
    (geo : Geometry os.profile (buffers a))
    {m : Bytes} {h : Heap m a.extent} {b : Block} {final : Bytes}
    (round : RoundResult a ready t
      (Quic.HeapFree.X86_64.releaseTrace (traceBuffers (buffers a)) h b ++ continuedTrace (buffers a)) final)
    {nested : HInvocation} (hState : nested.initial = ready) (hExtent : nested.extent = a.extent)
    (hr : nested.readable = a.readable) (hw : nested.writable = a.writable) (hx : nested.executable = a.executable)
    (entry : Quic.HeapFree.X86_64.LoadedEntry a.callee nested) :
    Checked (CallSafe a) (buffers a).entry (buffers a).heapEntry
      (Quic.HeapFree.X86_64.releaseTrace (traceBuffers (buffers a)) h b ++ continuedTrace (buffers a)) ready t := by
  let p := buffers a
  let q := traceBuffers p
  let es := Quic.HeapFree.X86_64.releaseTrace q h b
  let first : Event := ⟨q.entry, 3, [(.read, q.offset, 8)]⟩
  have split : es = first :: es.tail := callee_trace_head q h b
  have reached := round.run
  change Steps p.entry p.heapEntry (es ++ continuedTrace p) ready t at reached
  change Checked (CallSafe a) p.entry p.heapEntry (es ++ continuedTrace p) ready t
  have hPath : Steps p.entry p.heapEntry (first :: (es.tail ++ continuedTrace p)) ready t := by
    have eq : es ++ continuedTrace p = first :: (es.tail ++ continuedTrace p) :=
      congrArg (· ++ continuedTrace p) split
    exact eq ▸ reached
  have readySafe : CallSafe a ready := by
    intro _
    refine ⟨nested, hState, hExtent, hr, hw, hx, setup.arg0, ?_, entry⟩
    rw [setup.arg1]
    change a.initial.regs.rsp - 32 + 24 = a.initial.regs.rsp - 8
    bv_omega
  have tailAway : ∀ e ∈ es.tail, e.pc ≠ p.heapEntry := callee_trace_away q h b
  have endAway := sites_away geo (es := continuedTrace p) (offsets := [66]) rfl
    (fun x mem => by simp only [List.mem_singleton] at mem; subst x; decide)
  have restAway (e : Event) (mem : e ∈ es.tail ++ continuedTrace p) : e.pc ≠ p.heapEntry :=
    (List.mem_append.mp mem).elim (tailAway e) (endAway e)
  have safe := Checked.oneCall hPath restAway readySafe
    (CallSafe.wrapperPC geo (off := 19) (by decide) round.pc)
  have eq : es ++ continuedTrace p = first :: (es.tail ++ continuedTrace p) :=
    congrArg (· ++ continuedTrace p) split
  exact eq.symm ▸ safe

structure LoopResult {os : OS} {a : Invocation os} {m : Bytes} (h : Heap m a.extent)
    (offsets : List Nat) (s r : Cpu) (events : List Event) (effects : List Write) (final : Bytes) : Prop where
  run : Checked (CallSafe a) (buffers a).entry (buffers a).heapEntry events s r
  reference : ReleaseResult h offsets effects final
    (stream := offsetWord (bytes a.initial.mem) (buffers a))
  view : ∀ i < a.extent, stateBytes (bytes r.mem) (buffers a) i = final i
  trace : Canonical (buffers a) (offsetWord (bytes a.initial.mem) (buffers a)) h offsets events
  bound : events.length ≤ 7 + 2411 * offsets.length
  allowedEvents : ∀ e ∈ events, eventAllowed os.profile (buffers a) e
  mem : MemoryFrame (allowed os (buffers a)) a.initial.mem r.mem
  ret : r.rip = (buffers a).ret
  status : r.regs.rax = 0
  sp : r.regs.rsp = a.initial.regs.rsp + 8
  live : r.ms = none
  regs : ∀ j, preserved j → r.regs.get j = a.initial.regs.get j
  env : ambient r = ambient a.initial

private theorem releaseResult_cons {m final : Bytes} {n stream off : Nat} {h : Heap m n}
    (slot : StreamSlot h stream) {rest : List Nat} {b : Block}
    (pick : allocatedBlock (heapAfterDetach h slot rest) off = some b)
    {sub : List Write}
    (cert : ReleaseResult (heapAfterRelease (heapAfterDetach h slot rest) pick) rest sub final
      (stream := stream)) :
    ReleaseResult h (off :: rest) (detach stream rest :: (writes (heapAfterDetach h slot rest) off ++ sub))
      final (stream := stream) := by
  let heap := heapAfterDetach h slot rest
  refine ⟨Releases.cons (off := off) (rest := rest) heap ⟨b, pick⟩ cert.contents, ?_, cert.head, ?_⟩
  · intro w hw
    simp only [List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | released | remainder
    · have bound := (head_bounds slot).2.1
      have extent := h.containsHeap.2
      change StreamDropRx.headField stream + 8 ≤ n
      omega
    · exact Quic.HeapFree.writes_fit heap w released
    · exact cert.capacity w remainder
  · obtain ⟨updated, start, top, transfer⟩ := cert.allocator
    refine ⟨updated, start, top, ?_⟩
    intro p
    rw [transfer, released_allocation heap pick]
    change (p ∉ rest ∧ p ≠ off ∧ ∃ b, allocatedBlock h p = some b) ↔
      p ∉ off :: rest ∧ ∃ b, allocatedBlock h p = some b
    simp only [List.mem_cons, not_or]
    exact ⟨fun ⟨tail, diff, keep⟩ => ⟨⟨diff, tail⟩, keep⟩,
      fun ⟨⟨diff, tail⟩, keep⟩ => ⟨tail, diff, keep⟩⟩

private theorem addresses_small {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {d : Nat} (fit : d + 8 ≤ p.extent) : d < 2^64 := by
  have n := geo.stateValid
  change p.state.toNat + p.extent ≤ 2^64 at n
  omega

set_option maxHeartbeats 2000000 in
private theorem execute_empty {os : OS} {load : Load os.profile} {a : Invocation os}
    (entry : Loaded load a) {s : Cpu} (ctl : Control a s) (pc : s.rip = addr (buffers a).entry 19)
    {m : Bytes} (h : Heap m a.extent)
    (_slot : StreamSlot h (offsetWord (bytes a.initial.mem) (buffers a)))
    (chain : Chain h (offsetWord (bytes a.initial.mem) (buffers a)) [])
    (view : ∀ i < a.extent, stateBytes (bytes s.mem) (buffers a) i = m i) :
    ∃ r events effects final, LoopResult h [] s r events effects final := by
  let p := buffers a
  let stream := offsetWord (bytes a.initial.mem) p
  let mid := testHead p.entry s
  let r := returnZero p.entry mid
  have geo : Geometry os.profile p := entry.geometry
  obtain ⟨step, nextPC, midCtl, sameMem, _, _⟩ := test_head entry ctl pc
  have zero : readLE (stateBytes (bytes s.mem) p) (StreamDropRx.headField stream) 8 = 0 :=
    (view_read view (streamHeadFits a)).trans chain.head
  rw [if_pos zero] at nextPC
  obtain ⟨done, ret, lastMem, status, sp, live, regs, env⟩ := return_zero entry midCtl nextPC
  have eTest : Sites p (testTrace p stream) [19, 24, 31, 34] := rfl
  have eReturn : Sites p (returnTrace p) [68, 70, 74] := rfl
  have checked1 := Checked.noCalls step (sites_away geo eTest (by decide))
    (CallSafe.wrapperPC geo (off := 68) (by decide) nextPC)
  have checked2 := Checked.noCalls done (sites_away geo eReturn (by decide)) (CallSafe.returnPC geo ret)
  have memory : MemoryFrame (allowed os p) a.initial.mem r.mem := lastMem.symm ▸ midCtl.memory
  have finalView : ∀ i < a.extent, stateBytes (bytes r.mem) p i = m i := by
    intro i hi
    rw [show r.mem = s.mem from lastMem.trans sameMem]
    exact view i hi
  refine ⟨r, _, [], m, ⟨checked1.append checked2, ?_, finalView, Canonical.empty (p := p) (stream := stream) h, by change 7 ≤ 7; decide,
    ?_, memory, ret, status, sp, live, regs, env⟩⟩
  · exact ⟨.empty m, by simp, chain.head, ⟨h, rfl, rfl, fun _ => by simp⟩⟩
  · intro e he
    exact (List.mem_append.mp he).elim (test_scope geo stream (streamHeadFits a) _) (return_scope geo _)

set_option maxHeartbeats 2500000 in
private theorem execute_cons {os : OS} {load : Load os.profile} {a : Invocation os}
    (entry : Loaded load a) {s : Cpu} (ctl : Control a s) (pc : s.rip = addr (buffers a).entry 19)
    {m : Bytes} (h : Heap m a.extent)
    (slot : StreamSlot h (offsetWord (bytes a.initial.mem) (buffers a)))
    {off : Nat} {rest : List Nat} (chain : Chain h (offsetWord (bytes a.initial.mem) (buffers a)) (off :: rest))
    (view : ∀ i < a.extent, stateBytes (bytes s.mem) (buffers a) i = m i) :
    let p := buffers a
    let stream := offsetWord (bytes a.initial.mem) p
    let detached := heapAfterDetach h slot rest
    ∃ b, ∃ _pick : allocatedBlock detached off = some b, ∃ u : Cpu,
      Checked (CallSafe a) p.entry p.heapEntry
        (testTrace p stream ++ updateReadTrace p off ++ updateStoreTrace p stream ++
          (Quic.HeapFree.X86_64.releaseTrace (traceBuffers p) detached b ++ continuedTrace p)) s u ∧
      u.rip = addr p.entry 19 ∧ Control a u ∧
      (∀ i < a.extent, stateBytes (bytes u.mem) p i = after detached off i) ∧
      (∀ e ∈ testTrace p stream ++ updateReadTrace p off ++ updateStoreTrace p stream ++
          (Quic.HeapFree.X86_64.releaseTrace (traceBuffers p) detached b ++ continuedTrace p),
            eventAllowed os.profile p e) ∧
      (Quic.HeapFree.X86_64.releaseTrace (traceBuffers p) detached b ++ continuedTrace p).length ≤ 2401 := by
  let p := buffers a
  let stream := offsetWord (bytes a.initial.mem) p
  let detached := heapAfterDetach h slot rest
  let t := testHead p.entry s
  let v := updateRead p.entry t
  let ready := updateStore p.entry v
  have geo : Geometry os.profile p := entry.geometry
  obtain ⟨b, selected⟩ := chain.allocated off List.mem_cons_self
  have pick : allocatedBlock detached off = some b := selected
  have bounds := chain_payload_bounds chain List.mem_cons_self
  have wordBounds := chain_cons_head chain
  obtain ⟨tested, tPC, tCtl, tMem, tStream, tOff⟩ := test_head entry ctl pc
  have atOff : readLE (stateBytes (bytes s.mem) p) (StreamDropRx.headField stream) 8 = off :=
    (view_read view (streamHeadFits a)).trans wordBounds.1
  change t.rip = addr p.entry (if readLE (stateBytes (bytes s.mem) p) (StreamDropRx.headField stream) 8 = 0
    then 68 else 36) at tPC
  rw [atOff, if_neg (Nat.ne_of_gt bounds.1)] at tPC
  change t.regs.rdx = BitVec.ofNat 64 (readLE (stateBytes (bytes s.mem) p) (StreamDropRx.headField stream) 8) at tOff
  rw [atOff] at tOff
  obtain ⟨read, vPC, vCtl, vMem, vCpu, vStream, vOff, vNext⟩ :=
    read_next entry tCtl tPC bounds.2.1 tOff
  have originalNext : readLE (stateBytes (bytes t.mem) p) off 8 = first rest := by
    rw [show t.mem = s.mem from tMem]
    exact (view_read view bounds.2.1).trans wordBounds.2
  change v.regs.rax = BitVec.ofNat 64 (readLE (stateBytes (bytes t.mem) p) off 8) at vNext
  rw [originalNext] at vNext
  have setup := store_next entry vCtl vPC vCpu (vStream.trans tStream)
    (addresses_small geo bounds.2.1) (vOff.trans tOff) vNext
  have afterDetach : ∀ i < a.extent, stateBytes (bytes ready.mem) p i = (detach stream rest).apply m i := by
    intro i fit
    refine (setup.view i fit).trans ?_
    change (detach stream rest).apply (stateBytes (bytes v.mem) p) i = _
    rw [show v.mem = s.mem from vMem.trans tMem]
    exact apply_view view _ i fit
  obtain ⟨nested, hState, hExtent, hr, hw, hx, hEntry, u, round⟩ := release_round entry setup detached afterDetach pick
  have releaseChecked := CallSafe.checkedRound setup geo round hState hExtent hr hw hx hEntry
  have testSites : Sites p (testTrace p stream) [19, 24, 31, 34] := rfl
  have readSites : Sites p (updateReadTrace p off) [36, 40] := rfl
  have storeSites : Sites p (updateStoreTrace p stream) [44, 51, 56, 61] := rfl
  have store := Checked.noCalls setup.steps (sites_away geo storeSites (by decide)) releaseChecked.head
  have readOnly := Checked.noCalls read (sites_away geo readSites (by decide)) store.head
  have checked := Checked.noCalls tested (sites_away geo testSites (by decide)) readOnly.head
  refine ⟨b, pick, u, ((checked.append readOnly).append store).append releaseChecked,
    round.pc, round.control, round.view, ?_, round.bound⟩
  intro e occurs
  rcases List.mem_append.mp occurs with pre | rel
  · rcases List.mem_append.mp pre with pre | stores
    · exact (List.mem_append.mp pre).elim (test_scope geo stream (streamHeadFits a) _)
        (read_next_scope geo off bounds.2.1 _)
    · exact store_next_scope geo stream (streamHeadFits a) _ stores
  · exact round.scopedEvents _ rel

theorem execute_loop {os : OS} {load : Load os.profile} {a : Invocation os}
    (entry : Loaded load a) {s : Cpu} (ctl : Control a s) (pc : s.rip = addr (buffers a).entry 19)
    {m : Bytes} (h : Heap m a.extent)
    (slot : StreamSlot h (offsetWord (bytes a.initial.mem) (buffers a)))
    {offsets : List Nat} (chain : Chain h (offsetWord (bytes a.initial.mem) (buffers a)) offsets)
    (view : ∀ i < a.extent, stateBytes (bytes s.mem) (buffers a) i = m i) :
    ∃ r events effects final, LoopResult h offsets s r events effects final := by
  induction offsets generalizing m s with
  | nil => exact execute_empty entry ctl pc h slot chain view
  | cons off rest ih =>
    let detached := heapAfterDetach h slot rest
    obtain ⟨b, pick, u, run, uPC, uCtl, uView, scope, size⟩ := execute_cons entry ctl pc h slot chain view
    let updated := heapAfterRelease detached pick
    have next := releasedTail h slot chain pick
    have nextSlot := releasedSlot detached (detachedSlot h slot rest) pick
    obtain ⟨r, tail, tailEffects, final, cert⟩ := ih uCtl uPC updated nextSlot next uView
    refine ⟨r, _, _, final,
      ⟨run.append cert.run, releaseResult_cons slot pick cert.reference, cert.view, .cons slot pick cert.trace,
        ?_, ?_, cert.mem, cert.ret, cert.status, cert.sp, cert.live, cert.regs, cert.env⟩⟩
    · simp only [List.length_append, List.length_cons] at size ⊢
      have tailBound := cert.bound
      change 4 + 2 + 4 + _ + tail.length ≤ 7 + 2411 * (rest.length + 1)
      omega
    · intro e mem
      exact (List.mem_append.mp mem).elim (scope e) (cert.allowedEvents e)

end Quic.StreamDropRx.X86_64
