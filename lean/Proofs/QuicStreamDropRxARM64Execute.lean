import Proofs.QuicStreamDropRxARM64Trace
import Proofs.QuicStreamDropRxARM64CalleeTrace
import Proofs.QuicStreamDropRxARM64Release

namespace Quic.StreamDropRx.ARM64

open Arm64 Quic.Baseline Quic.StreamDropRx.Registered
open Quic.HeapAlloc (Heap Bytes Write Block readLE)
open Quic.HeapFree (allocatedBlock after writes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load)

def Sites (p : Buffers) (es : List Event) (offsets : List Nat) : Prop :=
  es.map (fun e => (e.pc, e.width)) = offsets.map (fun off => (pcAt p off, 4))

theorem sites_away {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {es : List Event} {offsets : List Nat} (sites : Sites p es offsets)
    (fits : ∀ off ∈ offsets, off + 4 ≤ 76) :
    ∀ e ∈ es, e.pc ≠ p.heapEntry := by
  intro e mem
  have found : (e.pc, e.width) ∈ offsets.map (fun off => (pcAt p off, 4)) :=
    sites ▸ List.mem_map_of_mem mem
  obtain ⟨off, hit, same⟩ := List.mem_map.mp found
  have ip := wrapperInside geo off (fits off hit)
  have width : e.width = 4 := (congrArg Prod.snd same).symm
  have pc : e.pc = pcAt p off := (congrArg Prod.fst same).symm
  exact wrapper_event_away geo (pc.symm ▸ width.symm ▸ ip) (by rw [width]; decide)

theorem CallSafe.returnPC {os : OS} {a : Invocation os} {s : State}
    (geo : Geometry os.profile (buffers a)) (pc : s.pc = (buffers a).ret) : CallSafe a s := by
  intro eq
  have callInside := callee_site_inside geo (⟨0, by decide⟩ : HFin)
  have at0 : (buffers a).heapEntry + BitVec.ofNat 64 (4 * 0) = (buffers a).heapEntry :=
    BitVec.add_zero _
  change ((buffers a).callee os.profile).Contains ((buffers a).heapEntry + BitVec.ofNat 64 (4 * 0))
    at callInside
  rw [at0] at callInside
  have atRet : ((buffers a).ret) = (buffers a).heapEntry := pc.symm.trans eq
  exact False.elim (geo.returnSeparate ((buffers a).callee os.profile) (by simp) (atRet ▸ callInside))

theorem CallSafe.checkedRound {os : OS} {a : Invocation os} {ready t : State} {off next : Nat}
    {old : State} (setup : CallReady a old ready off next)
    (geo : Geometry os.profile (buffers a))
    {m : Bytes} {h : Heap m a.extent} {b : Block} {final : Bytes}
    (round : RoundResult a ready t
      (Quic.HeapFree.ARM64.releaseTrace (traceBuffers (buffers a)) h b ++ continuedTrace (buffers a)) final)
    {nested : HInvocation} (hState : nested.initial = ready) (hExtent : nested.extent = a.extent)
    (entry : Quic.HeapFree.ARM64.LoadedEntry a.callee nested) :
    Checked (CallSafe a) (buffers a).entry (buffers a).heapEntry
      (Quic.HeapFree.ARM64.releaseTrace (traceBuffers (buffers a)) h b ++ continuedTrace (buffers a)) ready t := by
  let p := buffers a
  let q := traceBuffers p
  let es := Quic.HeapFree.ARM64.releaseTrace q h b
  let first : Event := ⟨q.entry, 4, [(.read, q.offset, 8)]⟩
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
    refine ⟨nested, hState, hExtent, setup.arg0, ?_, entry⟩
    rw [setup.arg1]
    change a.initial.sp - 48 + 32 = a.initial.sp - 16
    bv_omega
  have tailAway : ∀ e ∈ es.tail, e.pc ≠ p.heapEntry := callee_trace_away q h b
  have endAway := sites_away geo (es := continuedTrace p) (offsets := [60]) rfl
    (fun x mem => by simp only [List.mem_singleton] at mem; subst x; decide)
  have restAway (e : Event) (mem : e ∈ es.tail ++ continuedTrace p) : e.pc ≠ p.heapEntry :=
    (List.mem_append.mp mem).elim (tailAway e) (endAway e)
  have safe := Checked.oneCall hPath restAway readySafe
    (CallSafe.wrapperPC geo (off := 20) (by decide) round.pc)
  have eq : es ++ continuedTrace p = first :: (es.tail ++ continuedTrace p) :=
    congrArg (· ++ continuedTrace p) split
  exact eq.symm ▸ safe

structure LoopResult {os : OS} {a : Invocation os} {m : Bytes} (h : Heap m a.extent)
    (offsets : List Nat) (s r : State) (events : List Event) (effects : List Write) (final : Bytes) : Prop where
  run : Checked (CallSafe a) (buffers a).entry (buffers a).heapEntry events s r
  reference : ReleaseResult h offsets effects final
    (stream := offsetWord (bytes a.initial.mem) (buffers a))
  view : ∀ i < a.extent, stateBytes (bytes r.mem) (buffers a) i = final i
  trace : Canonical (buffers a) (offsetWord (bytes a.initial.mem) (buffers a)) h offsets events
  bound : events.length ≤ 6 + 2411 * offsets.length
  allowedEvents : ∀ e ∈ events, eventAllowed os.profile (buffers a) e
  mem : MemoryFrame (allowed os (buffers a)) a.initial.mem r.mem
  ret : r.pc = (buffers a).ret
  status : reg r 0 = 0
  sp : r.sp = a.initial.sp
  live : r.status = .Running
  vec : r.vregs = a.initial.vregs
  regs : ∀ j : BitVec 5, 18 ≤ j.toNat → r.regs.read j = a.initial.regs.read j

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
    (entry : Loaded load a) {s : State} (ctl : Control a s) (pc : s.pc = pcAt (buffers a) 20)
    {m : Bytes} (h : Heap m a.extent)
    (_slot : StreamSlot h (offsetWord (bytes a.initial.mem) (buffers a)))
    (chain : Chain h (offsetWord (bytes a.initial.mem) (buffers a)) [])
    (view : ∀ i < a.extent, stateBytes (bytes s.mem) (buffers a) i = m i) :
    ∃ r events effects final, LoopResult h [] s r events effects final := by
  let p := buffers a
  let stream := offsetWord (bytes a.initial.mem) p
  let mid := testHead s
  let r := returnZero mid
  have geo : Geometry os.profile p := entry.geometry
  obtain ⟨step, nextPC, midCtl, sameMem, _, _⟩ := test_head entry ctl pc
  have zero : readLE (stateBytes (bytes s.mem) p) (StreamDropRx.headField stream) 8 = 0 :=
    (view_read view (streamHeadFits a)).trans chain.head
  rw [if_pos zero] at nextPC
  obtain ⟨done, ret, lastMem, status, sp, live, vec, regs⟩ := return_zero entry midCtl nextPC
  have eTest : Sites p (testTrace p stream) [20, 24, 28] := rfl
  have eReturn : Sites p (returnTrace p) [64, 68, 72] := rfl
  have checked1 := Checked.noCalls step (sites_away geo eTest (by decide))
    (CallSafe.wrapperPC geo (off := 64) (by decide) nextPC)
  have checked2 := Checked.noCalls done (sites_away geo eReturn (by decide)) (CallSafe.returnPC geo ret)
  have memory : MemoryFrame (allowed os p) a.initial.mem r.mem := lastMem.symm ▸ midCtl.memory
  have finalView : ∀ i < a.extent, stateBytes (bytes r.mem) p i = m i := by
    intro i hi
    rw [show r.mem = s.mem from lastMem.trans sameMem]
    exact view i hi
  refine ⟨r, _, [], m, ⟨checked1.append checked2, ?_, finalView, Canonical.empty (p := p) (stream := stream) h, by change 6 ≤ 6; decide,
    ?_, memory, ret, status, sp, live, vec, regs⟩⟩
  · exact ⟨.empty m, by simp, chain.head, ⟨h, rfl, rfl, fun _ => by simp⟩⟩
  · intro e he
    exact (List.mem_append.mp he).elim (test_scope geo stream (streamHeadFits a) _) (return_scope geo _)

set_option maxHeartbeats 2500000 in
private theorem execute_cons {os : OS} {load : Load os.profile} {a : Invocation os}
    (entry : Loaded load a) {s : State} (ctl : Control a s) (pc : s.pc = pcAt (buffers a) 20)
    {m : Bytes} (h : Heap m a.extent)
    (slot : StreamSlot h (offsetWord (bytes a.initial.mem) (buffers a)))
    {off : Nat} {rest : List Nat} (chain : Chain h (offsetWord (bytes a.initial.mem) (buffers a)) (off :: rest))
    (view : ∀ i < a.extent, stateBytes (bytes s.mem) (buffers a) i = m i) :
    let p := buffers a
    let stream := offsetWord (bytes a.initial.mem) p
    let detached := heapAfterDetach h slot rest
    ∃ b, ∃ _pick : allocatedBlock detached off = some b, ∃ u : State,
      Checked (CallSafe a) p.entry p.heapEntry
        (testTrace p stream ++ updateReadTrace p off ++ updateStoreTrace p stream ++
          (Quic.HeapFree.ARM64.releaseTrace (traceBuffers p) detached b ++ continuedTrace p)) s u ∧
      u.pc = pcAt p 20 ∧ Control a u ∧
      (∀ i < a.extent, stateBytes (bytes u.mem) p i = after detached off i) ∧
      (∀ e ∈ testTrace p stream ++ updateReadTrace p off ++ updateStoreTrace p stream ++
          (Quic.HeapFree.ARM64.releaseTrace (traceBuffers p) detached b ++ continuedTrace p),
            eventAllowed os.profile p e) ∧
      (Quic.HeapFree.ARM64.releaseTrace (traceBuffers p) detached b ++ continuedTrace p).length ≤ 2401 := by
  let p := buffers a
  let stream := offsetWord (bytes a.initial.mem) p
  let detached := heapAfterDetach h slot rest
  let t := testHead s
  let v := updateRead t
  let ready := updateStore v
  have geo : Geometry os.profile p := entry.geometry
  obtain ⟨b, selected⟩ := chain.allocated off List.mem_cons_self
  have pick : allocatedBlock detached off = some b := selected
  have bounds := chain_payload_bounds chain List.mem_cons_self
  have wordBounds := chain_cons_head chain
  obtain ⟨tested, tPC, tCtl, tMem, tStream, tOff⟩ := test_head entry ctl pc
  have atOff : readLE (stateBytes (bytes s.mem) p) (StreamDropRx.headField stream) 8 = off :=
    (view_read view (streamHeadFits a)).trans wordBounds.1
  change t.pc = pcAt p (if readLE (stateBytes (bytes s.mem) p) (StreamDropRx.headField stream) 8 = 0
    then 64 else 32) at tPC
  rw [atOff, if_neg (Nat.ne_of_gt bounds.1)] at tPC
  change reg t 10 = BitVec.ofNat 64 (readLE (stateBytes (bytes s.mem) p) (StreamDropRx.headField stream) 8) at tOff
  rw [atOff] at tOff
  obtain ⟨read, vPC, vCtl, vMem, vState, vStream, vOff, vNext⟩ :=
    read_next entry tCtl tPC bounds.2.1 tOff
  have originalNext : readLE (stateBytes (bytes t.mem) p) off 8 = first rest := by
    rw [show t.mem = s.mem from tMem]
    exact (view_read view bounds.2.1).trans wordBounds.2
  change reg v 11 = BitVec.ofNat 64 (readLE (stateBytes (bytes t.mem) p) off 8) at vNext
  rw [originalNext] at vNext
  have nextSmall : first rest < 2^64 := by
    rw [← originalNext]
    exact readLE_bound _ _ 8
  have setup := store_next entry vCtl vPC vState (vStream.trans tStream)
    (addresses_small geo bounds.2.1) nextSmall (vOff.trans tOff) vNext
  have afterDetach : ∀ i < a.extent, stateBytes (bytes ready.mem) p i = (detach stream rest).apply m i := by
    intro i fit
    refine (setup.view i fit).trans ?_
    change (detach stream rest).apply (stateBytes (bytes v.mem) p) i = _
    rw [show v.mem = s.mem from vMem.trans tMem]
    exact apply_view view _ i fit
  obtain ⟨nested, hState, hExtent, hEntry, u, round⟩ := release_round entry setup detached afterDetach pick
  have releaseChecked := CallSafe.checkedRound setup geo round hState hExtent hEntry
  have testSites : Sites p (testTrace p stream) [20, 24, 28] := rfl
  have readSites : Sites p (updateReadTrace p off) [32, 36, 40] := rfl
  have storeSites : Sites p (updateStoreTrace p stream) [44, 48, 52, 56] := rfl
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
    (entry : Loaded load a) {s : State} (ctl : Control a s) (pc : s.pc = pcAt (buffers a) 20)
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
        ?_, ?_, cert.mem, cert.ret, cert.status, cert.sp, cert.live, cert.vec, cert.regs⟩⟩
    · simp only [List.length_append, List.length_cons] at size ⊢
      have tailBound := cert.bound
      change 3 + 3 + 4 + _ + tail.length ≤ 6 + 2411 * (rest.length + 1)
      omega
    · intro e mem
      exact (List.mem_append.mp mem).elim (scope e) (cert.allowedEvents e)

end Quic.StreamDropRx.ARM64
