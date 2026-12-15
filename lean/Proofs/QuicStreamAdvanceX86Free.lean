import Proofs.QuicStreamAdvanceX86Loan
import Proofs.QuicStreamDropView

namespace Quic.StreamAdvance.X86_64
open Quic.StreamDrop (viewHeap viewAfter viewCoalesce)

open X86 Quic.Baseline Quic.StreamAdvance.Registered
open Quic.HeapAlloc (readLE Write Heap Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (offset_in offset_nat)
open Quic.HeapFree.X86_64 (ambient preserved)
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc (Block)
open Quic.HeapFree (allocatedBlock after)
open Quic.HeapFree.Registered (returnPC)

def nestedTraceBuffers (p : Buffers) : Quic.HeapFree.Registered.Buffers :=
  ⟨p.heapEntry, p.state, nestedOffset p, frame p, addr p.entry 168, p.extent⟩

theorem releaseTrace_view {m m' : Bytes} {n : Nat} (p : Quic.HeapFree.Registered.Buffers)
    (h : Heap m n) (view : ∀ i < n, m' i = m i) (b : Block) :
    Quic.HeapFree.X86_64.releaseTrace p (viewHeap h view) b =
      Quic.HeapFree.X86_64.releaseTrace p h b := by
  have pinned : (viewHeap h view).top = h.top := rfl
  unfold Quic.HeapFree.X86_64.releaseTrace
  simp only [pinned, viewCoalesce]
  rfl

theorem liftScope {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {e : Event} (safe : Quic.HeapFree.Registered.permitted (nestedTraceBuffers p) 208 8 e) :
    eventAllowed os.profile p e := by
  have calleeFit : inside (p.callee os.profile) e.pc e.width := by
    have len := callee_size os p
    change p.heapEntry.toNat ≤ e.pc.toNat ∧ e.pc.toNat + e.width ≤ p.heapEntry.toNat + (p.callee os.profile).size
    rw [len]
    exact safe.1
  refine ⟨Or.inr (Or.inl calleeFit), ?_⟩
  intro op member
  obtain ⟨kind, addr, n⟩ := op
  have fit := safe.2 _ member
  cases kind with
  | write => exact Or.inl fit
  | read =>
    rcases fit with state | offset | stack
    · exact Or.inl state
    · have off := stack_inside geo (off := 24) (width := 8) (by decide) (by decide)
      exact Or.inr (Or.inr ⟨Nat.le_trans off.1 offset.1, Nat.le_trans offset.2 off.2⟩)
    · have atFrame := stack_inside geo (off := 0) (width := 8) (by decide) (by decide)
      rw [show frame p + BitVec.ofNat 64 0 = frame p from BitVec.add_zero _] at atFrame
      exact Or.inr (Or.inr ⟨Nat.le_trans atFrame.1 stack.1, Nat.le_trans stack.2 atFrame.2⟩)

private theorem callee_exec {os : OS} {load : Load os.profile} {a : HInvocation}
    (entry : Quic.HeapFree.X86_64.LoadedEntry load a) (b : Block)
    (pick : allocatedBlock a.heap (Quic.HeapFree.Registered.offsetWord (bytes a.initial.mem)
      (Quic.HeapFree.X86_64.buffers load.actualEntry a)) = some b) :
    let p := Quic.HeapFree.X86_64.buffers load.actualEntry a
    ∃ t, Quic.HeapFree.X86_64.Steps load.actualEntry
      (Quic.HeapFree.X86_64.releaseTrace p a.heap b) a.initial t ∧
      t.rip = returnPC load ∧ t.regs.rsp = a.initial.regs.rsp + 8 ∧ t.ms = none ∧
      (∀ j, preserved j → t.regs.get j = a.initial.regs.get j) ∧
      ambient t = ambient a.initial ∧
      bytes t.mem = Quic.HeapFree.Registered.outputBytes (bytes a.initial.mem) p a.heap := by
  cases os
  · obtain ⟨t, path, abi, _, result⟩ := Quic.HeapFree.X86_64.release_execution (os := .linux) entry b pick
    exact ⟨t, path.1, path.2, abi.2.1, abi.2.2.1, abi.2.2.2.1, abi.2.2.2.2, result⟩
  · obtain ⟨t, path, abi, _, result⟩ := Quic.HeapFree.X86_64.release_execution (os := .windows) entry b pick
    exact ⟨t, path.1, path.2, abi.2.1, abi.2.2.1, abi.2.2.2.1, abi.2.2.2.2, result⟩
  · obtain ⟨t, path, abi, _, result⟩ := Quic.HeapFree.X86_64.release_execution (os := .macos) entry b pick
    exact ⟨t, path.1, path.2, abi.2.1, abi.2.2.1, abi.2.2.2.1, abi.2.2.2.2, result⟩

private theorem nested_view {os : OS} {a : Invocation os} {ready : Cpu}
    {m : Bytes} (h : Heap m a.extent)
    (agree : ∀ i < a.extent, bytes ready.mem ((ready.regs.rdi).toNat + i) = m i)
    (arg0 : ready.regs.rdi = (buffers a).state)
    {off : Nat} (word : (ready.mem.readSize .q (ready.regs.rsi)).toNat = off)
    (rep : (ready.regs.rsi).toNat + 8 ≤ 2^64) {u : Mem}
    (result : bytes u = Quic.HeapFree.Registered.outputBytes (bytes ready.mem)
      (Quic.HeapFree.X86_64.buffers a.callee.actualEntry (nestedInvocation a ready (viewHeap h agree)))
      (viewHeap h agree)) :
    ∀ i < a.extent, stateBytes (bytes u) (buffers a) i = after h off i := by
  let q := Quic.HeapFree.X86_64.buffers a.callee.actualEntry (nestedInvocation a ready (viewHeap h agree))
  let p := buffers a
  intro i fit
  have qword : Quic.HeapFree.Registered.offsetWord (bytes ready.mem) q = off :=
    (Quic.HeapFree.X86_64.le64 _ _ rep).trans word
  have base : q.state = p.state := arg0
  change bytes u (p.state.toNat + i) = _
  rw [result]
  change (if q.state.toNat ≤ p.state.toNat + i ∧ p.state.toNat + i < q.state.toNat + a.extent then
      after (viewHeap h agree) (Quic.HeapFree.Registered.offsetWord (bytes ready.mem) q)
        (p.state.toNat + i - q.state.toNat)
    else bytes ready.mem (p.state.toNat + i)) = _
  rw [qword, base, if_pos ⟨Nat.le_add_right _ _, by omega⟩, Nat.add_sub_cancel_left]
  exact viewAfter h agree off i fit


theorem releaseChunk {os : OS} {d : Load os.profile} {load : Load os.profile} {a : Invocation os}
    (entry : Loaded load a) {ready : Cpu} {off : Nat} (setup : CallReady a ready off)
    {mem : Bytes} (h : Heap mem a.extent)
    (view : ∀ i < a.extent, stateBytes (bytes ready.mem) (buffers a) i = mem i)
    {b : Block} (pick : allocatedBlock h off = some b) :
    ∃ u, Segment a d (Quic.HeapFree.X86_64.releaseTrace (nestedTraceBuffers (buffers a)) h b) ready u ∧
      Located a u 168 ∧ Control a u ∧ View (buffers a) (arena a u) (after h off) := by
  let p := buffers a
  let q := nestedTraceBuffers p
  have geo : Geometry os.profile p := entry.geometry
  have entryIdent : p.entry = load.actualEntry := by change a.caller.actualEntry = _; rw [entry.caller]

  have wImg : readsImage ready.mem.read load.actualEntry x86Image :=
    setup.memory.image entry.wrapperImage (by rw [← entryIdent]; exact wrapper_outside geo)
  have cImg : Quic.HeapFree.X86_64.HasImage a.callee.actualEntry ready.mem :=
    fun i hi => (setup.memory _ (callee_outside geo i hi)).trans (entry.calleeImage i hi)
  let observed : Bytes := fun i => bytes ready.mem ((ready.regs.rdi).toNat + i)
  have agrees : ∀ i < a.extent, observed i = mem i := by
    intro i fit
    change bytes ready.mem ((ready.regs.rdi).toNat + i) = mem i
    rw [setup.arg0]
    exact view i fit
  let actual := viewHeap h agrees
  let nested : HInvocation := nestedInvocation a ready actual
  have livePick : allocatedBlock actual off = some b := pick

  have ret := setup.ret.trans (congrArg (· + (168 : Address)) entryIdent)
  have df : ready.flags.df = false := (congrArg Prod.fst setup.env).trans entry.directionClear
  have checked : Quic.HeapFree.X86_64.LoadedEntry a.callee nested :=
    nestedEntry entry setup.pc setup.live setup.sp setup.arg0 setup.arg1 ret wImg
      cImg df actual setup.word livePick
  have sameBuffers : Quic.HeapFree.X86_64.buffers a.callee.actualEntry nested = q := by
    change Quic.HeapFree.Registered.Buffers.mk _ ready.regs.rdi ready.regs.rsi ready.regs.rsp
      (ready.mem.readSize .q ready.regs.rsp) a.extent = _
    rw [setup.ret, setup.arg0, setup.arg1, setup.sp]
    rfl
  have rep : (ready.regs.rsi).toNat + 8 ≤ 2^64 :=
    checked.leases.valid _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have pick' : allocatedBlock nested.heap
      (Quic.HeapFree.Registered.offsetWord (bytes nested.initial.mem)
        (Quic.HeapFree.X86_64.buffers a.callee.actualEntry nested)) = some b := by
    have val : Quic.HeapFree.Registered.offsetWord (bytes nested.initial.mem)
        (Quic.HeapFree.X86_64.buffers a.callee.actualEntry nested) = off :=
      (Quic.HeapFree.X86_64.le64 _ _ rep).trans setup.word
    rw [val]
    exact livePick
  obtain ⟨u, path, hReturned, hSP, hLive, hRegs, hVec, result⟩ :=
    callee_exec (os := os) checked b pick'

  have back : u.rip = addr p.entry 168 := hReturned.trans ((actual_release entry).2.2.trans
    (by change load.actualEntry + 168 = p.entry + 168; rw [entryIdent]))
  have qLeases : Quic.HeapFree.Registered.Leases q Quic.HeapFree.X86_64.image.length 8 :=
    Eq.mp (congrArg (fun v => Quic.HeapFree.Registered.Leases v
      Quic.HeapFree.X86_64.image.length 8) sameBuffers) checked.leases
  have blockFacts := Quic.HeapFree.allocatedBlock_spec livePick
  have scope' : ∀ e ∈ Quic.HeapFree.X86_64.releaseTrace q actual b,
      Quic.HeapFree.Registered.permitted q 208 8 e :=
    Quic.HeapFree.X86_64.release_scope (p := q) (m := observed) (heap := actual) qLeases
      blockFacts.1 blockFacts.2.1
  have eqTrace := congrArg (fun v : Quic.HeapFree.Registered.Buffers =>
    Quic.HeapFree.X86_64.releaseTrace v actual b) sameBuffers
  have hPath : Quic.HeapFree.X86_64.Steps p.heapEntry (Quic.HeapFree.X86_64.releaseTrace q actual b) ready u := by
    have run := path
    change Quic.HeapFree.X86_64.Steps a.callee.actualEntry
      (Quic.HeapFree.X86_64.releaseTrace (Quic.HeapFree.X86_64.buffers a.callee.actualEntry nested) actual b)
      ready u at run
    change Quic.HeapFree.X86_64.releaseTrace (Quic.HeapFree.X86_64.buffers a.callee.actualEntry nested) actual b =
      Quic.HeapFree.X86_64.releaseTrace q actual b at eqTrace
    rw [eqTrace] at run
    exact run

  have ra : MemoryFrame p.stateRegion.Contains ready.mem u.mem := by
    intro v outside
    have val := congrFun result v.toNat
    have no : ¬ (ready.regs.rdi.toNat ≤ v.toNat ∧ v.toNat < ready.regs.rdi.toNat+a.extent) := by
      rw [setup.arg0]; exact outside
    change bytes u.mem v.toNat = (if ready.regs.rdi.toNat ≤ v.toNat ∧
      v.toNat < ready.regs.rdi.toNat+a.extent then _ else bytes ready.mem v.toNat) at val
    rw [if_neg no,bytes_address,bytes_address] at val
    exact congrArg UInt8.toBitVec val
  have memory : MemoryFrame (allowed os p) a.initial.mem u.mem :=
    setup.memory.trans (ra.weaken fun _ v => Or.inl v)
  have sp : u.regs.rsp = workingStack p := hSP.trans (congrArg (· + 8) setup.sp)
  have uCtl : Control a u := ⟨sp,hLive,fun j hj => (hRegs j hj).trans (setup.regs j hj),
    hVec.trans setup.env,memory,setup.saved.stateWrite geo ra⟩
  have viewU : ∀ i < a.extent, stateBytes (bytes u.mem) p i = after h off i :=
    nested_view h agrees setup.arg0 setup.word rep result
  have req : ready.regs.rsi = p.sp - 24 := by
    rw [setup.arg1]
    change p.sp - 48 + 24 = p.sp - 24
    bv_omega
  have seg : Segment a d (Quic.HeapFree.X86_64.releaseTrace q actual b) ready u :=
    ⟨.release nested rfl rfl rfl rfl setup.arg0 req checked hPath hReturned,
      fun e em => liftScope geo (scope' e em)⟩
  have sameTrace := releaseTrace_view q h agrees b
  rw [sameTrace] at seg
  exact ⟨u,seg,back,uCtl,viewU⟩

end Quic.StreamAdvance.X86_64
