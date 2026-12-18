import Proofs.QuicStreamDropRxRISCV64Release

noncomputable section
namespace Quic.StreamDropRx.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamDropRx.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {l : Load .linuxRV} {a : Invocation} {p : Buffers} {s t : RAMMachine} {m : Bytes}


open Quic.HeapFree.Registered (Linked Leases)
open Quic.HeapFree.RISCV64 (imageBytes siteWrite siteRead LoadedEntry)
open Quic.HeapFree (allocatedBlock after writes)
structure LoopResult {a : Invocation} {m : Bytes} (h : Heap m a.extent)
    (offsets : List Nat) (s r : RAMMachine) (events : List Event) (effects : List Write) (final : Bytes) : Prop where
  run : Checked (CallSafe a) (buffers a).entry (buffers a).heapEntry events s r
  reference : ReleaseResult h offsets effects final
    (stream := streamOf a)
  view : ∀ i < a.extent, stateBytes (bytes a r) (buffers a) i = final i
  trace : Canonical (buffers a) (streamOf a) h offsets events
  bound : events.length ≤ 7 + 2411 * offsets.length
  allowedEvents : ∀ e ∈ events, eventAllowed .linuxRV (buffers a) e

  mem : MemoryFrame (allowed (buffers a)) (bytes a a.initial) (bytes a r)
  ret : r.regs.get? .PC = some (buffers a).ret
  status : reg r .x10 = 0
  exactStatus : r.regs.get? .x10 = some 0
  abi : ResidentFrame a.footprint a.initial r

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

private theorem addresses_small {p : Buffers} (geo : Geometry .linuxRV p)
    {d : Nat} (fit : d + 8 ≤ p.extent) : d < 2^64 := by
  have n := geo.stateValid
  change p.state.toNat + p.extent ≤ 2^64 at n
  omega

set_option maxHeartbeats 2000000 in
private theorem execute_empty {load : Load .linuxRV} {a : Invocation}
    (entry : Loaded load a) {s : RAMMachine} (ctl : Control a s) (pc : At (a := a) load s 14)
    {m : Bytes} (h : Heap m a.extent)
    (_slot : StreamSlot h (streamOf a))
    (chain : Chain h (streamOf a) [])
    (view : ∀ i < a.extent, stateBytes (bytes a s) (buffers a) i = m i) :
    ∃ r events effects final, LoopResult h [] s r events effects final := by
  let p := buffers a
  let stream := streamOf a

  have geo : Geometry .linuxRV p := entry.geometry
  have zero : readLE (stateBytes (bytes a s) p) (StreamDropRx.headField stream) 8 = 0 :=
    (view_read view (streamHeadFits a)).trans chain.head
  have head : wordAt (bytes a s) (headAddress p stream) = 0 :=
    (stateWord geo _ (streamHeadFits a)).trans (congrArg (BitVec.ofNat 64) zero)
  obtain ⟨mid,step,nextPC,midCtl,sameMem,_,_⟩ := test_head entry ctl pc 0 head
  rw [if_pos rfl] at nextPC
  obtain ⟨r,done,ret,lastMem,status,exactStatus,abi⟩ := return_zero entry midCtl nextPC
  have eTest : Sites p (testTrace p stream) [14,16,20] := rfl
  have eReturn : Sites p (returnTrace p) [48,50,52,54] := rfl
  rw [← buffer_entry entry] at step done
  rw [← buffer_return entry] at ret
  have checked1 := Checked.noCalls step (sites_away geo eTest (by decide))
    (CallSafe.wrapperPC geo (off := 48) (by decide) (by rw [buffer_entry entry]; exact nextPC.pc))
  have checked2 := Checked.noCalls done (sites_away geo eReturn (by decide)) (CallSafe.returnPC geo ret)
  have memory : MemoryFrame (allowed p) (bytes a a.initial) (bytes a r) := by
    rw [lastMem]; exact midCtl.memory
  have finalView : ∀ i < a.extent, stateBytes (bytes a r) p i = m i := by
    rw [lastMem,sameMem]; exact view
  refine ⟨r, _, [], m, ⟨checked1.append checked2, ?_, finalView, Canonical.empty (p := p) (stream := stream) h,
    by change 7 ≤ 7; decide,?_,memory,ret,status,exactStatus,abi⟩⟩
  · exact ⟨.empty m, by simp, chain.head, ⟨h, rfl, rfl, fun _ => by simp⟩⟩
  · intro ev he
    exact (List.mem_append.mp he).elim (test_scope geo stream (streamHeadFits a) _) (return_scope geo _)

private theorem execute_cons {load : Load .linuxRV} {a : Invocation}
    (entry : Loaded load a) {s : RAMMachine} (ctl : Control a s) (pc : At (a := a) load s 14)
    {m : Bytes} (h : Heap m a.extent)
    (slot : StreamSlot h (streamOf a))
    {off : Nat} {rest : List Nat} (chain : Chain h (streamOf a) (off :: rest))
    (view : ∀ i < a.extent, stateBytes (bytes a s) (buffers a) i = m i) :
    let p := buffers a
    let stream := streamOf a
    let detached := heapAfterDetach h slot rest
    ∃ b, ∃ _pick : allocatedBlock detached off = some b, ∃ u : RAMMachine,
      Checked (CallSafe a) p.entry p.heapEntry
        (testTrace p stream ++ detachTrace p stream off ++
          (Quic.HeapFree.RISCV64.releaseTrace (traceBuffers p) detached b ++ continuedTrace p)) s u ∧
      At (a := a) load u 14 ∧ Control a u ∧
      (∀ i < a.extent, stateBytes (bytes a u) p i = after detached off i) ∧
      (∀ e ∈ testTrace p stream ++ detachTrace p stream off ++
          (Quic.HeapFree.RISCV64.releaseTrace (traceBuffers p) detached b ++ continuedTrace p),
            eventAllowed .linuxRV p e) ∧
      (Quic.HeapFree.RISCV64.releaseTrace (traceBuffers p) detached b ++ continuedTrace p).length ≤ 2401 := by
  let p := buffers a
  let stream := streamOf a
  let detached := heapAfterDetach h slot rest

  have geo : Geometry .linuxRV p := entry.geometry
  obtain ⟨b,selected⟩ := chain.allocated off List.mem_cons_self
  have pick : allocatedBlock detached off = some b := selected
  have bounds := chain_payload_bounds chain List.mem_cons_self
  have wordBounds := chain_cons_head chain
  have atOff : readLE (stateBytes (bytes a s) p) (headField stream) 8 = off :=
    (view_read view (streamHeadFits a)).trans wordBounds.1
  have head : wordAt (bytes a s) (headAddress p stream) = BitVec.ofNat 64 off :=
    (stateWord geo _ (streamHeadFits a)).trans (congrArg (BitVec.ofNat 64) atOff)
  obtain ⟨t,tested,tPC,tCtl,tMem,tStream,tOff⟩ := test_head entry ctl pc _ head
  have small := addresses_small geo bounds.2.1
  have nz : BitVec.ofNat 64 off ≠ 0 := by
    intro bad
    have n := congrArg BitVec.toNat bad
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at n
    exact (Nat.ne_of_gt bounds.1) n
  rw [if_neg nz] at tPC
  have next : readLE (stateBytes (bytes a t) p) off 8 = first rest := by
    rw [tMem]
    exact (view_read view bounds.2.1).trans wordBounds.2
  have nextSmall : first rest < 2^64 := by rw [← next]; exact readLE_bound _ _ 8
  obtain ⟨ready,steps,setup,det⟩ := detach_next entry tCtl tPC bounds.2.1 bounds.2.2
    small nextSmall tStream tOff next
  have afterDetach : ∀ i < a.extent, stateBytes (bytes a ready) p i = (detach stream rest).apply m i := by
    intro i hi
    refine (det i hi).trans ?_
    rw [tMem]
    exact apply_view view _ i hi
  obtain ⟨u,checked,uPC,uCtl,uView,scope⟩ := release_round entry setup detached afterDetach pick
  have testSites : Sites p (testTrace p stream) [14,16,20] := rfl
  have detachSites : Sites p (detachTrace p stream off) [24,26,30,34,38,40,42] := rfl
  rw [← buffer_entry entry] at tested steps
  have release := Checked.noCalls steps (sites_away geo detachSites (by decide)) checked.head
  have test := Checked.noCalls tested (sites_away geo testSites (by decide)) release.head
  refine ⟨b,pick,u,(test.append release).append checked,uPC,uCtl,uView,?_,?_⟩
  · intro ev hit
    rcases List.mem_append.mp hit with pre | rel
    · exact (List.mem_append.mp pre).elim (test_scope geo stream (streamHeadFits a) ev)
        (detach_scope geo stream off (streamHeadFits a) bounds.2.1 ev)
    · exact scope ev rel
  · rw [List.length_append]
    exact Nat.add_le_add_right (Quic.HeapFree.RISCV64.release_length _ _ _) 1

theorem execute_loop {load : Load .linuxRV} {a : Invocation}
    (entry : Loaded load a) {s : RAMMachine} (ctl : Control a s) (pc : At (a := a) load s 14)
    {m : Bytes} (h : Heap m a.extent)
    (slot : StreamSlot h (streamOf a))
    {offsets : List Nat} (chain : Chain h (streamOf a) offsets)
    (view : ∀ i < a.extent, stateBytes (bytes a s) (buffers a) i = m i) :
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
        ?_, ?_, cert.mem, cert.ret, cert.status, cert.exactStatus, cert.abi⟩⟩
    · simp only [List.length_append, List.length_cons] at size ⊢
      have tailBound := cert.bound
      change 3 + 7 + _ + tail.length ≤ 7 + 2411 * (rest.length + 1)
      omega
    · intro e mem
      exact (List.mem_append.mp mem).elim (scope e) (cert.allowedEvents e)

end Quic.StreamDropRx.RISCV64
