import Proofs.QuicStreamDropRxARM64Detach

namespace Quic.StreamDropRx.ARM64

open Arm64 Quic.Baseline Quic.StreamDropRx.Registered
open Quic.HeapAlloc (Heap Bytes Block)
open Quic.HeapFree (allocatedBlock after)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.Put24.Contract (Load)

def nestedTraceBuffers (p : Buffers) : Quic.HeapFree.Registered.Buffers :=
  ⟨p.heapEntry, p.state, nestedOffset p, frame p, pcAt p 60, p.extent⟩

def repeatTrace (p : Buffers) : List Event := [⟨pcAt p 60, 4, []⟩]

theorem Saved.callee {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {m t : Memory} {initial : State} {stream : Nat}
    (saved : Saved p initial stream m) (mem : MemoryFrame p.stateRegion.Contains m t) :
    Saved p initial stream t := by
  have same (off : Nat) (fit : off + 8 ≤ 48) :
      t.read64 (frame p + BitVec.ofNat 64 off) = m.read64 (frame p + BitVec.ofNat 64 off) :=
    mem.read64 _ fun i hi bad => geo.stateApart (p.stackRead os.profile) (by simp) _ bad
      (stack_mem geo fit (by decide) i hi)
  have zero := same 0 (by decide)
  rw [show frame p + BitVec.ofNat 64 0 = frame p from BitVec.add_zero _] at zero
  exact ⟨zero.trans saved.fp, (same 8 (by decide)).trans saved.lr,
    (same 16 (by decide)).trans saved.state, (same 24 (by decide)).trans saved.stream⟩

theorem releaseTrace_view {m m' : Bytes} {n : Nat} (p : Quic.HeapFree.Registered.Buffers)
    (h : Heap m n) (view : ∀ i < n, m' i = m i) (b : Block) :
    Quic.HeapFree.ARM64.releaseTrace p (viewHeap h view) b =
      Quic.HeapFree.ARM64.releaseTrace p h b := by
  have pinned : (viewHeap h view).top = h.top := rfl
  unfold Quic.HeapFree.ARM64.releaseTrace
  simp only [pinned, viewCoalesce]
  rfl

structure RoundResult {os : OS} (a : Invocation os) (ready t : State) (events : List Event)
    (final : Bytes) : Prop where
  run : Steps (buffers a).entry (buffers a).heapEntry events ready t
  pc : t.pc = pcAt (buffers a) 20
  control : Control a t
  view : ∀ i < a.extent, stateBytes (bytes t.mem) (buffers a) i = final i
  bound : events.length ≤ 2401
  scopedEvents : ∀ e ∈ events, eventAllowed os.profile (buffers a) e

theorem liftScope {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {e : Event} (safe : Quic.HeapFree.Registered.permitted (nestedTraceBuffers p) 240 0 e) :
    eventAllowed os.profile p e := by
  have calleeFit : inside (p.callee os.profile) e.pc e.width := by
    have len := callee_size os p
    change p.heapEntry.toNat ≤ e.pc.toNat ∧ e.pc.toNat + e.width ≤ p.heapEntry.toNat + (p.callee os.profile).size
    rw [len]
    exact safe.1
  refine ⟨Or.inr calleeFit, ?_⟩
  intro op member
  obtain ⟨kind, addr, n⟩ := op
  have fit := safe.2 _ member
  cases kind with
  | write => exact Or.inl fit
  | read =>
    rcases fit with state | offset | stack
    · exact Or.inl state
    · have off := stack_inside geo (off := 32) (width := 8) (by decide) (by decide)
      exact Or.inr (Or.inr ⟨Nat.le_trans off.1 offset.1, Nat.le_trans offset.2 off.2⟩)
    · have atFrame := stack_inside geo (off := 0) (width := 1) (by decide) (by decide)
      have frameExact : frame p + BitVec.ofNat 64 0 = frame p := BitVec.add_zero _
      rw [frameExact] at atFrame
      have lo := atFrame.1
      have hi := atFrame.2
      change (frame p).toNat ≤ addr.toNat ∧ addr.toNat + n ≤ (frame p).toNat + 0 at stack
      exact Or.inr (Or.inr ⟨Nat.le_trans lo stack.1, Nat.le_trans stack.2 (by omega)⟩)

private theorem callee_exec {os : OS} {load : Load os.profile} {a : HInvocation}
    (entry : Quic.HeapFree.ARM64.LoadedEntry load a) (b : Block)
    (pick : allocatedBlock a.heap (Quic.HeapFree.Registered.offsetWord (bytes a.initial.mem)
      (Quic.HeapFree.ARM64.buffers load.actualEntry a)) = some b) :
    let p := Quic.HeapFree.ARM64.buffers load.actualEntry a
    ∃ t, Quic.HeapFree.ARM64.Steps load.actualEntry
      (Quic.HeapFree.ARM64.releaseTrace p a.heap b) a.initial t ∧
      t.pc = returnPC load ∧ t.sp = a.initial.sp ∧ t.status = .Running ∧
      (∀ j : BitVec 5, 18 ≤ j.toNat → t.regs.read j = a.initial.regs.read j) ∧
      t.vregs = a.initial.vregs ∧
      bytes t.mem = Quic.HeapFree.Registered.outputBytes (bytes a.initial.mem) p a.heap := by
  cases os
  · obtain ⟨t, path, abi, _, result⟩ := Quic.HeapFree.ARM64.release_execution (os := .linux) entry b pick
    exact ⟨t, path.1, path.2, abi.2.1, abi.2.2.1, abi.2.2.2.1, abi.2.2.2.2, result⟩
  · obtain ⟨t, path, abi, _, result⟩ := Quic.HeapFree.ARM64.release_execution (os := .windows) entry b pick
    exact ⟨t, path.1, path.2, abi.2.1, abi.2.2.1, abi.2.2.2.1, abi.2.2.2.2, result⟩
  · obtain ⟨t, path, abi, _, result⟩ := Quic.HeapFree.ARM64.release_execution (os := .macos) entry b pick
    exact ⟨t, path.1, path.2, abi.2.1, abi.2.2.1, abi.2.2.2.1, abi.2.2.2.2, result⟩

private theorem nested_view {os : OS} {a : Invocation os} {ready : State}
    {m : Bytes} (h : Heap m a.extent)
    (agree : ∀ i < a.extent, bytes ready.mem ((reg ready 0).toNat + i) = m i)
    (arg0 : reg ready 0 = (buffers a).state)
    {off : Nat} (word : (ready.mem.read64 (reg ready 1)).toNat = off)
    (rep : (reg ready 1).toNat + 8 ≤ 2^64) {u : Memory}
    (result : bytes u = Quic.HeapFree.Registered.outputBytes (bytes ready.mem)
      (Quic.HeapFree.ARM64.buffers a.callee.actualEntry ⟨ready, a.extent, viewHeap h agree⟩)
      (viewHeap h agree)) :
    ∀ i < a.extent, stateBytes (bytes u) (buffers a) i = after h off i := by
  let q := Quic.HeapFree.ARM64.buffers a.callee.actualEntry ⟨ready, a.extent, viewHeap h agree⟩
  let p := buffers a
  intro i fit
  have qword : Quic.HeapFree.Registered.offsetWord (bytes ready.mem) q = off :=
    (Quic.HeapAlloc.ARM64.le64 _ _ rep).trans word
  have base : q.state = p.state := arg0
  change bytes u (p.state.toNat + i) = _
  rw [result]
  change (if q.state.toNat ≤ p.state.toNat + i ∧ p.state.toNat + i < q.state.toNat + a.extent then
      after (viewHeap h agree) (Quic.HeapFree.Registered.offsetWord (bytes ready.mem) q)
        (p.state.toNat + i - q.state.toNat)
    else bytes ready.mem (p.state.toNat + i)) = _
  rw [qword, base, if_pos ⟨Nat.le_add_right _ _, by omega⟩, Nat.add_sub_cancel_left]
  exact viewAfter h agree off i fit

private theorem repeat_round {os : OS} {load : Load os.profile} {a : Invocation os}
    (entry : Loaded load a) {ready u : State} {events : List Event} {final : Bytes}
    (path : Steps (buffers a).entry (buffers a).heapEntry events ready u)
    (ret : u.pc = pcAt (buffers a) 60) (uCtl : Control a u)
    (view : ∀ i < a.extent, stateBytes (bytes u.mem) (buffers a) i = final i)
    (bound : events.length ≤ 2400)
    (scope : ∀ e ∈ events, eventAllowed os.profile (buffers a) e) :
    ∃ t, RoundResult a ready t (events ++ repeatTrace (buffers a)) final := by
  let p := buffers a
  have geo : Geometry os.profile p := entry.geometry
  let t := scalar u 15
  have back : Steps p.entry p.heapEntry (repeatTrace p) u t :=
    scalarStep (s := u) ⟨15, by decide⟩ (uCtl.image entry) uCtl.live ret trivial (.stop _)
  have again : t.pc = pcAt p 20 := by
    change u.pc - 40 = _
    rw [ret]
    change p.entry + 60 - 40 = p.entry + 20
    bv_omega
  have next := uCtl.keep (t := t) rfl rfl rfl rfl (fun _ _ _ _ => rfl) rfl
  refine ⟨t, ⟨steps_append path back, again, next, view, ?_, ?_⟩⟩
  · rw [List.length_append]
    change events.length + 1 ≤ 2401
    omega
  · intro e member
    rcases List.mem_append.mp member with em | em
    · exact scope _ em
    · change e ∈ [⟨pcAt p 60, 4, []⟩] at em
      rcases List.mem_singleton.mp em with rfl
      refine ⟨Or.inl ?_, by simp⟩
      apply Quic.HeapAlloc.Registered.inside_offset geo.codeValid (d := 60)
      · change 60 + 4 ≤ (p.code os.profile).size
        rw [code_size]
        decide
      · change 0 < 4
        decide

set_option maxHeartbeats 2000000 in
theorem release_round {os : OS} {load : Load os.profile} {a : Invocation os}
    (entry : Loaded load a) {old ready : State} {off next : Nat} (setup : CallReady a old ready off next)
    {mem : Bytes} (h : Heap mem a.extent)
    (view : ∀ i < a.extent, stateBytes (bytes ready.mem) (buffers a) i = mem i)
    {b : Block} (pick : allocatedBlock h off = some b) :
    ∃ nested : HInvocation, nested.initial = ready ∧ nested.extent = a.extent ∧
      Quic.HeapFree.ARM64.LoadedEntry a.callee nested ∧
      ∃ t, RoundResult a ready t
        (Quic.HeapFree.ARM64.releaseTrace (nestedTraceBuffers (buffers a)) h b ++
          repeatTrace (buffers a)) (after h off) := by
  let p := buffers a
  let q := nestedTraceBuffers p
  have geo : Geometry os.profile p := entry.geometry
  have entryIdent : p.entry = load.actualEntry := by change a.caller.actualEntry = _; rw [entry.caller]
  have ctl := setup.control
  have wImg : HasImage load.actualEntry ready.mem := entryIdent ▸ ctl.image entry
  let observed : Bytes := fun i => bytes ready.mem ((reg ready 0).toNat + i)
  have agrees : ∀ i < a.extent, observed i = mem i := by
    intro i fit
    change bytes ready.mem ((reg ready 0).toNat + i) = mem i
    rw [setup.arg0]
    exact view i fit
  let actual := viewHeap h agrees
  let nested : HInvocation := ⟨ready, a.extent, actual⟩
  have livePick : allocatedBlock actual off = some b := pick
  have lr := setup.lr.trans (congrArg (· + (60 : Address)) entryIdent)
  have checked : Quic.HeapFree.ARM64.LoadedEntry a.callee nested :=
    nestedEntry entry setup.pc ctl.live ctl.sp setup.arg0 setup.arg1 lr wImg
      (ctl.calleeImage entry) ctl.memory actual setup.word livePick
  have sameBuffers : Quic.HeapFree.ARM64.buffers a.callee.actualEntry nested = q := by
    change Quic.HeapFree.Registered.Buffers.mk _ (reg ready 0) (reg ready 1) ready.sp (reg ready 30) a.extent = _
    rw [setup.arg0, setup.arg1, ctl.sp, setup.lr]
    rfl
  have rep : (reg ready 1).toNat + 8 ≤ 2^64 :=
    checked.leases.valid _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have pick' : allocatedBlock nested.heap
      (Quic.HeapFree.Registered.offsetWord (bytes nested.initial.mem)
        (Quic.HeapFree.ARM64.buffers a.callee.actualEntry nested)) = some b := by
    have val : Quic.HeapFree.Registered.offsetWord (bytes nested.initial.mem)
        (Quic.HeapFree.ARM64.buffers a.callee.actualEntry nested) = off :=
      (Quic.HeapAlloc.ARM64.le64 _ _ rep).trans setup.word
    rw [val]
    exact livePick
  obtain ⟨u, path, hReturned, hSP, hLive, hRegs, hVec, result⟩ :=
    callee_exec (os := os) checked b pick'
  have ret : u.pc = pcAt p 60 := hReturned.trans ((actual_release entry).2.2.trans
    (by change load.actualEntry + 60 = p.entry + 60; rw [entryIdent]))
  have qLeases : Quic.HeapFree.Registered.Leases q Quic.HeapFree.ARM64.image.length 0 :=
    Eq.mp (congrArg (fun v => Quic.HeapFree.Registered.Leases v
      Quic.HeapFree.ARM64.image.length 0) sameBuffers) checked.leases
  have blockFacts := Quic.HeapFree.allocatedBlock_spec livePick
  have scope' : ∀ e ∈ Quic.HeapFree.ARM64.releaseTrace q actual b,
      Quic.HeapFree.Registered.permitted q 240 0 e :=
    Quic.HeapFree.ARM64.release_scope (p := q) (m := observed) (heap := actual) qLeases
      blockFacts.1 blockFacts.2.1
  have eqTrace := congrArg (fun v : Quic.HeapFree.Registered.Buffers =>
    Quic.HeapFree.ARM64.releaseTrace v actual b) sameBuffers
  have hPath : Quic.HeapFree.ARM64.Steps p.heapEntry (Quic.HeapFree.ARM64.releaseTrace q actual b) ready u := by
    have run := path
    change Quic.HeapFree.ARM64.Steps a.callee.actualEntry
      (Quic.HeapFree.ARM64.releaseTrace (Quic.HeapFree.ARM64.buffers a.callee.actualEntry nested) actual b)
      ready u at run
    change Quic.HeapFree.ARM64.releaseTrace (Quic.HeapFree.ARM64.buffers a.callee.actualEntry nested) actual b =
      Quic.HeapFree.ARM64.releaseTrace q actual b at eqTrace
    rw [eqTrace] at run
    exact run
  have ra : MemoryFrame p.stateRegion.Contains ready.mem u.mem :=
    callee_memory (p := q) hPath checked.image qLeases scope'
  have memory : MemoryFrame (allowed os p) a.initial.mem u.mem :=
    ctl.memory.trans (ra.weaken fun _ v => Or.inl v)
  have sp : u.sp = frame p := hSP.trans ctl.sp
  have uCtl : Control a u := ⟨sp, hLive, hVec.trans ctl.vregs,
    (show reg u 29 = reg ready 29 from hRegs 29 (by decide)).trans ctl.fp,
    fun j hi n29 n30 => (hRegs j hi).trans (ctl.regs j hi n29 n30),
    memory, ctl.saved.callee geo ra⟩
  have whole : Steps p.entry p.heapEntry (Quic.HeapFree.ARM64.releaseTrace q actual b) ready u :=
    embed_callee hPath
  have viewU : ∀ i < a.extent, stateBytes (bytes u.mem) p i = after h off i :=
    nested_view h agrees setup.arg0 setup.word rep result
  obtain ⟨t, resumed⟩ := repeat_round entry whole ret uCtl viewU
    (Quic.HeapFree.ARM64.release_length q actual b) (fun e em => liftScope geo (scope' e em))
  have sameTrace := releaseTrace_view q h agrees b
  rw [sameTrace] at resumed
  exact ⟨nested, rfl, rfl, checked, t, resumed⟩

end Quic.StreamDropRx.ARM64
