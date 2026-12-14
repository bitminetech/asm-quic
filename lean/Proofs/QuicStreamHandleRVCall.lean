import Expected.QuicStreamHandleRVCall
import Proofs.QuicStreamHandleRV
import Proofs.QuicStreamHandleReference
import Proofs.QuicHandleRV

noncomputable section

namespace Quic.StreamHandle.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract
open Quic.Handle.Registered (Input StateLayout TraceEvent)

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

private theorem stackAlignment {c : Call} {m : LinuxMapping} (e : SetupEntry c m) :
    (frame c).toNat % 16 = 0 := by
  have eq : (frame c).toNat = c.stack.toNat - 32 :=
    BitVec.toNat_sub_of_le (x := c.stack) (y := 32#64) e.limitStack
  rw [eq]
  have := e.alignedStack
  have := e.limitStack
  omega

private structure PreparedRegisters (p : Quic.Handle.RISCV64.CallState) (sp : Address) : Prop where
  pc : p.entry.regs.get? .PC = some p.pc
  x10 : p.entry.regs.get? .x10 = some p.statePtr
  x11 : p.entry.regs.get? .x11 = some p.tablePtr
  x12 : p.entry.regs.get? .x12 = some p.stridePtr
  x13 : p.entry.regs.get? .x13 = some p.slotPtr
  x14 : p.entry.regs.get? .x14 = some p.output
  link : p.entry.regs.get? .x1 = some p.target
  stack : p.entry.regs.get? .x2 = some sp

private def makeContext (p : Quic.Handle.RISCV64.CallState) (platform : NestedPlatform p)
    (sp : Address) (regs : PreparedRegisters p sp) (align : sp.toNat % 16 = 0) :
    Quic.Handle.RISCV64.Context :=
  { p := p
    pc := regs.pc
    stateReg := regs.x10
    tableReg := regs.x11
    strideReg := regs.x12
    slotReg := regs.x13
    outputReg := regs.x14
    linkReg := regs.link
    stack := sp
    stackReg := regs.stack
    stackAligned := align
    mapping := platform.mapping
    footprint := platform.footprint
    scope := platform.scope
    platform := platform.platform
    wordPlatform := platform.wordPlatform
    separate := platform.separate
    targetAligned := platform.targetAligned
    misa := platform.misa
    supervisor := platform.supervisor
    machine := platform.machine
    privilege := platform.privilege
    mstatus := platform.mstatus
    mode := platform.mode
    tableAligned := platform.tableAligned
    tableExtent := platform.tableExtent
    tableReadable := platform.tableReadable
    outputApartTable := platform.outputApartTable
    strideAligned := platform.strideAligned
    strideExtent := platform.strideExtent
    strideReadable := platform.strideReadable
    outputApartStride := platform.outputApartStride
    slotAligned := platform.slotAligned
    slotExtent := platform.slotExtent
    slotReadable := platform.slotReadable
    outputApartSlot := platform.outputApartSlot
    generationAligned := platform.generationAligned
    generationExtent := platform.generationExtent
    generationReadable := platform.generationReadable
    outputApartGeneration := platform.outputApartGeneration
    outputAligned := platform.outputAligned
    outputExtent := platform.outputExtent
    codeExtent := platform.codeExtent
    codeExecutable := platform.codeExecutable
    outputCode := platform.outputCode
    codeAligned := platform.codeAligned
    codeScope := platform.codeScope
    code := platform.code
    tableScope := platform.tableScope
    tableLoad := platform.tableLoad
    tableUnmasked := platform.tableUnmasked
    table := platform.table
    strideScope := platform.strideScope
    strideLoad := platform.strideLoad
    strideUnmasked := platform.strideUnmasked
    stride := platform.stride
    slotScope := platform.slotScope
    slotLoad := platform.slotLoad
    slotUnmasked := platform.slotUnmasked
    slot := platform.slot
    generationScope := platform.generationScope
    generationLoad := platform.generationLoad
    generationUnmasked := platform.generationUnmasked
    generation := platform.generation
    output := platform.output }

private theorem prepareRegisters (c : Call) (mapping : LinuxMapping) (e : SetupEntry c mapping) :
    PreparedRegisters (nestedState c mapping) (frame c) := by
  obtain ⟨_, pc, ra, sp, x10, x11, x12, x13, x14⟩ := setup _ _ e
  unfold nestedState
  exact ⟨pc, x10, x11, x12, x13, x14, ra, sp⟩

private def establish {outer inner : Load .linuxRV} {c : Call} (e : Entry outer inner c) :
    CalleeInterface outer inner c e := by
  have regs : PreparedRegisters e.callState (frame c) := e.nestedShape.symm ▸
    prepareRegisters c e.mapping e.prologue
  let ctx := makeContext e.callState e.nested (frame c) regs (stackAlignment e.prologue)
  exact ⟨⟨ctx, stage c 11⟩, rfl, e.nestedShape, rfl⟩

private theorem stagedInput {outer inner : Load .linuxRV} {c : Call} (e : Entry outer inner c) :
    Quic.Handle.RISCV64.input (establish e).first.context = outerInput c e.mapping := by
  let n := (establish e).first.context
  have tbl := n.table.symm
  have str := n.stride.symm
  have slt := n.slot.symm
  have gen := n.generation.symm
  change (⟨_, _, _, _⟩ : Input) = _
  rw [tbl, str, slt, gen]
  change (⟨n.p.table, n.p.stride, n.p.slot, n.p.generation⟩ : Input) = _
  rw [show n.p = nestedState c e.mapping from (establish e).context]
  unfold nestedState outerInput
  rfl

private theorem stagedReady {outer inner : Load .linuxRV} {c : Call} (e : Entry outer inner c) :
    Quic.Handle.RISCV64.ReplayEntry inner (establish e).first := by
  let call := establish e
  have initial : call.first.machine = call.first.context.p.entry := by
    rw [call.start, call.context]
    rfl
  have reflpc : call.first.context.p.pc = c.base - 320 := by rw [call.context]; rfl
  have areg : site c 11 = inner.actualCall + 4 := by
    rw [e.nestedActualCall]
    unfold site
    bv_omega
  refine ⟨initial, reflpc.trans e.nestedActualEntry.symm, reflpc ▸ e.alignNested, ?_, ?_⟩
  · rw [stagedInput e, call.context]
    exact e.layout
  · rw [call.context]
    exact areg

private theorem stageMemory (c : Call) : (stage c 11).mem = (savedMachine c).mem := by
  unfold savedMachine
  rfl

private theorem readRegs (s : RAMMachine) (a v : Address) : (patchWord s a v).regs = s.regs := by
  unfold patchWord
  generalize List.range 8 = bytes
  induction bytes generalizing s with
  | nil => rfl
  | cons i tail step => exact step _

private theorem stagedPreserved (c : Call) (r : Register) (pc : r ≠ .PC) (nx : r ≠ .nextPC)
    (ra : r ≠ .x1) (sp : r ≠ .x2) (scratch : r ≠ .x5)
    (x11 : r ≠ .x11) (x12 : r ≠ .x12) (x13 : r ≠ .x13) (x14 : r ≠ .x14) :
    (stage c 11).regs.get? r = c.initial.regs.get? r := by
  simp [stage, effect, put, Std.ExtDHashMap.get?_insert, readRegs, Ne.symm pc, Ne.symm nx,
    Ne.symm ra, Ne.symm sp, Ne.symm scratch, Ne.symm x11, Ne.symm x12, Ne.symm x13, Ne.symm x14]

private theorem resultWord {outer inner : Load .linuxRV} {c : Call} (e : Entry outer inner c) :
    (Quic.Handle.RISCV64.input (establish e).first.context).word = outputWord c e.mapping := by
  rw [stagedInput e]
  unfold outputWord Quic.Handle.Registered.Input.word
  rw [result_bridge]
  unfold outerInput
  rfl

private theorem stackFrame (c : Call) (a : Nat)
    (outside : ∀ off ∈ [0, 8, 24], ∀ i < 8,
       a ≠ (c.physical (frame c + BitVec.ofNat 64 off) + BitVec.ofNat 64 i).toNat) :
    (savedMachine c).mem[a]? = c.initial.mem[a]? := by
  have h0 (i : Nat) (hi : i < 8) :
      a ≠ (c.physical (frame c) + BitVec.ofNat 64 i).toNat := by
    simpa [show BitVec.ofNat 64 0 = 0#64 by rfl] using outside 0 (by simp) i hi
  unfold savedMachine
  dsimp only
  rw [patchWord_outside _ _ _ _ (outside 8 (by simp)),
    patchWord_outside _ _ _ _ h0, patchWord_outside _ _ _ _ (outside 24 (by simp))]

private theorem patchMem (a b : RAMMachine) (loc word : Address) (hm : a.mem = b.mem) :
    (patchWord a loc word).mem = (patchWord b loc word).mem := by
  unfold patchWord
  generalize List.range 8 = bytes
  induction bytes generalizing a b with
  | nil => exact hm
  | cons i rest ih =>
    apply ih
    change a.mem.insert _ _ = b.mem.insert _ _
    rw [hm]

private theorem projectedTrace {outer inner : Load .linuxRV} {c : Call} (e : Entry outer inner c)
    (path : (Quic.Handle.RISCV64.input (establish e).first.context).stride = 352) :
    Quic.Handle.Registered.trace .linuxRV
      (Quic.Handle.RISCV64.registered.publicKey inner (establish e).first) =
    Quic.Handle.Registered.trace .linuxRV
      ⟨inner.actualEntry, table c, frame c + 8, frame c, c.stream, c.output,
        frame c, site c 11, true⟩ := by
  have signal : ((Quic.Handle.RISCV64.input (establish e).first.context).stride == 352) = true := by rw [path]; rfl
  have link : inner.actualCall + 4 = site c 11 := by
    rw [e.nestedActualCall]
    unfold site
    bv_omega
  let call := establish e
  let n := call.first.context
  change Quic.Handle.Registered.trace .linuxRV
    ⟨inner.actualEntry, n.p.tablePtr, n.p.stridePtr, n.p.slotPtr, n.p.generationPtr,
      n.p.output, frame c, inner.actualCall + 4,
      (Quic.Handle.RISCV64.input (establish e).first.context).stride == 352⟩ = _
  rw [show n.p = nestedState c e.mapping from call.context, link, signal]
  have gen : (nestedState c e.mapping).generationPtr = c.stream := by
    unfold Quic.Handle.RISCV64.CallState.generationPtr nestedState
    bv_omega
  rw [gen]
  rfl

private theorem epilogue {outer inner : Load .linuxRV} {c : Call} (e : Entry outer inner c)
    (last : RAMMachine) (hm : last.mem = afterMemory c e.mapping)
    (regs : ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x5 → r ≠ .x6 →
      r ≠ .x7 → r ≠ .x15 → last.regs.get? r = (stage c 11).regs.get? r)
    (pc : last.regs.get? .PC = some (site c 11))
    (sp : last.regs.get? .x2 = some (frame c)) (status : last.regs.get? .x10 = some 0) :
    FinishEntry c last (snapshot c e.mapping last) := by
  have platform := e.suffix last hm regs
  refine
    { pc := pc
      stack := sp
      status := status
      alignedStack := e.prologue.alignedStack
      limitStack := e.prologue.limitStack
      codeGrant := platform.codeGrant
      codeAligned := platform.codeAligned
      landingDisabled := platform.landingDisabled
      compressedEnabled := platform.compressedEnabled
      returnAligned := platform.returnAligned
      returnLandingDisabled := platform.returnLandingDisabled
      returnCompressedEnabled := platform.returnCompressedEnabled
      linkRead := platform.linkRead
      linkUnmasked := platform.linkUnmasked
      linkValue := platform.linkValue
      mstatus := platform.mstatus
      user := platform.user
      translationMode := platform.translationMode }

theorem complete : CompleteExpected := by
  intro outer inner c e
  let call := establish e
  let first := call.first
  obtain ⟨pre, _, _, preStack, _, _, _, _, _⟩ := setup _ _ e.prologue
  have path : (Quic.Handle.RISCV64.input first.context).stride = 352 := by
    change (Quic.Handle.RISCV64.input (establish e).first.context).stride = 352
    rw [stagedInput e]
    unfold outerInput
    rfl
  obtain ⟨calleeFinal, body, output, ⟨pc, regs⟩, status⟩ :=
    Quic.Handle.RISCV64.replayStream inner first (stagedReady e) path
  let last := calleeFinal.machine
  obtain ⟨mem, _, bytes⟩ := output
  change last.mem = (patchWord first.machine first.context.p.physical
    (Quic.Handle.RISCV64.input first.context).word).mem at mem
  have physical : first.context.p.physical = c.physical c.output := by
    rw [call.context]
    rfl
  rw [show first.machine = stage c 11 from call.start, physical,
    show (Quic.Handle.RISCV64.input first.context).word = _ from resultWord e] at mem
  have after : last.mem = afterMemory c e.mapping := by
    unfold afterMemory
    exact mem.trans (patchMem _ _ _ _ (stageMemory c))
  have ra : inner.actualCall + 4 = site c 11 := by
    rw [e.nestedActualCall]
    unfold site
    bv_omega
  have atPC : last.regs.get? .PC = some (site c 11) := by
    change last.regs.get? .PC = some (inner.actualCall + 4) at pc
    rwa [ra] at pc
  have stack : last.regs.get? .x2 = some (frame c) :=
    (regs .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans preStack
  have finishEntry := epilogue e last after regs atPC stack status
  obtain ⟨fetched, fpc, fra, fsp, fstatus, fmem, preserved⟩ :=
    finish c last _ finishEntry
  have observedHead := setup_observed e.prologue
  have observedTail := finish_observed finishEntry
  let final := finishStage c last 3
  have traceEq : CallTrace inner c = setupTrace c ++
      Quic.Handle.Registered.trace .linuxRV (Quic.Handle.RISCV64.registered.publicKey inner first) ++
      finishTrace c := by
    unfold CallTrace
    rw [projectedTrace e path]
  have same : Invocation inner c first (CallTrace inner c) final :=
    ⟨calleeFinal, _, pre, body, fetched, by rw [observedHead, observedTail]; exact traceEq⟩
  refine ⟨call, ⟨final, same⟩, ?_⟩
  intro es t h
  obtain ⟨last', trace', _, nested', finish', rfl⟩ := h
  have eqLast : last = last'.machine := by
    have sameRun := body.2.1.symm.trans nested'.2.1
    exact (EStateM.Result.ok.inj sameRun).2
  rw [← eqLast] at finish' ⊢
  have eqTrace : trace' = Quic.Handle.Registered.trace .linuxRV
      (Quic.Handle.RISCV64.registered.publicKey inner first) :=
    nested'.2.2.trans body.2.2.symm
  subst trace'
  have eqFinal : final = t := by
    have sameRun := fetched.symm.trans finish'
    exact (EStateM.Result.ok.inj sameRun).2
  subst t
  refine ⟨?_, fstatus, ?_, fra, fsp, fmem.trans after, ?_, ?_, ?_⟩
  · rw [observedHead, observedTail]; exact traceEq.symm
  · rw [fpc, e.continuation]
  · intro i hi
    have data := bytes i hi
    change last.mem[(first.context.p.physical + BitVec.ofNat 64 i).toNat]? =
      some ((((Quic.Handle.RISCV64.input first.context).word) >>> (8 * i)).setWidth 8) at data
    rw [physical, show (Quic.Handle.RISCV64.input first.context).word = _ from resultWord e] at data
    exact fmem ▸ data
  · intro r atPC atNext x5 x6 x7 x10 x11 x12 x13 x14 x15
    by_cases atRA : r = .x1
    · subst r; exact fra.trans e.prologue.continuation.symm
    by_cases atSP : r = .x2
    · subst r; exact fsp.trans e.prologue.stack.symm
    exact (preserved r atPC atNext atRA atSP).trans
      ((regs r atPC atNext x10 x5 x6 x7 x15).trans
        (stagedPreserved c r atPC atNext atRA atSP x5 x11 x12 x13 x14))
  · intro a outputOut stackOut
    rw [fmem, after]
    unfold afterMemory
    rw [patchWord_outside _ _ _ _ outputOut]
    exact stackFrame c a stackOut


private theorem invocationTransfer {outer inner : Load .linuxRV} {c : Call}
    {e : Entry outer inner c} (a b : CalleeInterface outer inner c e) {es t}
    (h : Invocation inner c a.first es t) : Invocation inner c b.first es t := by
  obtain ⟨last, trace, pre, body, finish, observed⟩ := h
  have machine : a.first.machine = b.first.machine := a.start.trans b.start.symm
  have steps : Quic.Handle.RISCV64.steps a.first.context =
      Quic.Handle.RISCV64.steps b.first.context := by
    unfold Quic.Handle.RISCV64.steps Quic.Handle.RISCV64.input
    rw [a.first.context.stride.symm, b.first.context.stride.symm, a.context, b.context]
  have events : Quic.Handle.RISCV64.events a.first = Quic.Handle.RISCV64.events b.first := by
    unfold Quic.Handle.RISCV64.events
    rw [steps, machine]
  refine ⟨⟨b.first.context, last.machine⟩, trace, ?_, ⟨rfl, ?_, ?_⟩, finish, observed⟩
  · rw [← machine]
    exact pre
  · rw [← steps, ← machine]
    exact body.2.1
  · exact body.2.2.trans events

private theorem writes (inner : Load .linuxRV) (c : Call) : WrittenWithin c (CallTrace inner c) := by
  have listed : (CallTrace inner c).filterMap (fun event => event.2.2) =
      [(frame c + 24, 8), (frame c, 8), (frame c + 8, 8), (c.output, 8)] := by
    rfl
  intro a n h
  rw [listed] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩
  · exact ⟨rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨rfl, Or.inl rfl⟩

private theorem reads (inner : Load .linuxRV) (c : Call) : ReadWithin c (CallTrace inner c) := by
  have listed : (CallTrace inner c).filterMap (fun event => event.2.1) =
      [(frame c, 8), (table c, 8), (c.stream, 4), (frame c + 8, 8), (frame c + 24, 8)] := by
    rfl
  intro a n h
  rw [listed] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl, Or.inl rfl⟩
  · exact Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩

private theorem samePublic : SamePublic := by
  intro inner c other h
  simp only [PublicInputs, Prod.mk.injEq] at h
  obtain ⟨base, state, stream, out, stack⟩ := h
  simp only [CallTrace, setupTrace, finishTrace, site, table, frame, base, state, stream, out, stack]

private theorem loading : Loaded := by
  intro outer inner c e
  have slidePreserved (load : Load .linuxRV) :
      load.actualCall + load.displacement = load.actualEntry := by
    rw [load.callIdentity, load.entryIdentity]
    calc
      load.linkedCall + load.slide + load.displacement =
          load.linkedCall + load.displacement + load.slide := by bv_omega
      _ = _ := by rw [load.linkedTarget]
  have target : outer.actualEntry + BitVec.ofNat 64 (Linked.calleeCall .linuxRV) +
      Linked.branchDelta .linuxRV (Linked.nestedBytes .linuxRV) = inner.actualEntry := by
    rw [outer.entryIdentity, inner.entryIdentity, e.caller.1, e.nestedEntry, e.nestedSlide]
    have link := (nested_link .linuxRV).2
    bv_omega
  exact ⟨slidePreserved outer, slidePreserved inner, target⟩

private theorem calleeCondition : CalleeCondition := by
  intro outer inner c e
  let call := establish e
  have ready := stagedReady e
  obtain ⟨pre, _, _, _, _, _, _, _, _⟩ := setup _ _ e.prologue
  have path : (Quic.Handle.RISCV64.input call.first.context).stride = 352 := by
    change (Quic.Handle.RISCV64.input (establish e).first.context).stride = 352
    rw [stagedInput e]
    unfold outerInput
    rfl
  exact ⟨call, call.start ▸ pre, ready.initial, ready.atEntry, ready.entryAligned, ready.layout, ready.link, path⟩

theorem linux_equal : LinuxExpected := by
  have all : All (fun outer inner c e es t => Correct outer inner c e es t) := by
    intro outer inner c e call es t h
    obtain ⟨proved, _, correct⟩ := complete outer inner c e
    exact correct es t (invocationTransfer call proved h)
  have execution : Execution := by
    refine ⟨?_, ?_⟩
    · intro outer inner c e
      obtain ⟨call, ⟨t, fetched⟩, _⟩ := complete outer inner c e
      exact ⟨call, t, fetched⟩
    · intro outer inner c e call es t h
      rw [(all outer inner c e call es t h).1]
      rfl
  have interaction : Interaction := by
    intro outer inner c e call es t h
    obtain ⟨trace, _, _, _, _, _, _, _, frame⟩ := all outer inner c e call es t h
    exact ⟨trace ▸ writes inner c, trace, frame⟩
  have timing : Timing := by
    intro cost inner c other h
    rw [samePublic inner c other h]
  refine {
    referenceStatus := ?_
    sufficientCapacity := ?_
    referenceOutput := ?_
    priorContentsIndependent := ?_
    rollback := ?_
    commitPropagation := ?_
    memoryBounds := ?_
    resourceOwnership := interaction
    lifetime := ⟨execution, interaction⟩
    noBorrowedPendingAccess := interaction
    cancellationSafety := interaction
    noDoubleRelease := interaction
    transferredObligations := interaction
    calleePreconditions := calleeCondition
    callingConvention := ⟨loading, ?_⟩
    concurrency := interaction
    memoryOrdering := interaction
    terminationAndBounds := execution
    progressAssumptions := ⟨execution, calleeCondition⟩
    confidentialityClassification := samePublic
    publicControlAndAddresses := ⟨?_, samePublic⟩
    callerConfidentialityObligations := samePublic
    timingModel := timing
    permittedDisclosure := ?_
    otherTimingClaims := timing
    interactionReference := interaction
    effectPaths := interaction
    queuedOwnership := interaction
    integrationClaims := ⟨loading, calleeCondition⟩ }
  all_goals intro outer inner c e call es t h
  all_goals obtain ⟨trace, status, pc, link, stack, mem, output, registers, frame⟩ := all outer inner c e call es t h
  · exact status
  · rw [status]; decide
  · exact output
  · intro input same
    simpa only [outputWord, same] using output
  · exact fun fail => False.elim (fail status)
  · exact ⟨status, output, frame⟩
  · exact ⟨trace ▸ reads inner c, trace ▸ writes inner c, frame⟩
  · exact ⟨pc, link, stack, registers⟩
  · exact trace
  · exact ⟨status, output, frame⟩

end Quic.StreamHandle.RISCV64
