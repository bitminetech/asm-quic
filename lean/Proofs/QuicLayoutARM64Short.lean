import Proofs.QuicLayoutARM64Fetch

namespace Quic.Layout.ARM64

open Quic.Baseline (Address)
open Arm64 Quic.Put24.Contract Registered

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem compareCarry (a b : Address) :
    (AddWithCarry64 a (~~~b) true).2.c = decide (b.toNat ≤ a.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem appNat {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).toNat = a.toNat * 2^n + b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]

theorem readWord_at (s : State) (a : Address) (i : Nat) :
    readWord (byteAt s a) i = (s.mem.read64 (a + BitVec.ofNat 64 i)).toNat := by
  rw [readWord, EthLib.Base.ByteOrder.ofLE, ← Array.foldr_toList]
  simp only [Memory.read64, appNat, BitVec.add_zero, Nat.reducePow]
  simp only [Vector.ofFn, Array.toList_ofFn]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil,
    Fin.val_zero, Fin.val_succ, byteAt, UInt8.toNat, BitVec.ofNat_add,
    BitVec.add_assoc, BitVec.add_zero, BitVec.reduceAdd]
  omega

theorem eval_load (base : Address) (s : State) (b d : BitVec 5) (off : Address)
    (allowed : s.mem.canRead (s.readReg64 (.gpr b) + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) off)) s =
      (s.writeReg64 (.gpr d) (s.mem.read64 (s.readReg64 (.gpr b) + off))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed, State.writeReg]

theorem eval_cmp (base : Address) (s : State) (r : BitVec 5) (n : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr r) n false) s =
      (s.setPState (AddWithCarry64 (s.readReg64 (.gpr r)) (~~~n.zeroExtend 64) true).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.writeReg, State.writeReg64]

theorem eval_cc (base : Address) (s : State) (off : Address) :
    (program base).evalInst (.bCond .CC off) s =
      if s.pstate.c then s.advancePC else s.setPC (s.pc + off) := by
  cases c : s.pstate.c <;> simp [Program.evalInst, execInstWithSvc, ConditionHolds, c]

private theorem eval_status (base : Address) (s : State) (v : BitVec 16) :
    (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) v 0) s =
      (s.writeReg64 (.gpr 0) (v.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.writeReg, State.writeReg64]

private theorem next {base : Address} {s t u : State} {i : Instr} {trace}
    (index : Fin words.length)
    (code : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * index.val))
    (decoded : decode words[index.val] = some i) (ordinary : ∀ r, i ≠ .ret r)
    (execution : (program base).evalInst i s = t) (rest : Scoped base t trace u) :
    Scoped base s (observe s i :: trace) u :=
  (BeforeReturn.atWord index code running pc decoded ordinary execution).thenScoped rest

private theorem last {base : Address} {s t : State}
    (index : Fin words.length)
    (code : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * index.val))
    (decoded : decode words[index.val] = some (.ret (.gpr 30)))
    (execution : s.setPC (s.readReg64 (.gpr 30)) = t) :
    Scoped base s [observe s (.ret (.gpr 30))] t := by
  rw [← execution]
  exact Scoped.retWord index code running pc decoded

open Quic.Put24.Contract (Event)

private def extentObservation (base : Address) (k : Nat) (reads : List Event := []) : Observation :=
  let pc := base + BitVec.ofNat 64 k
  ⟨pc, [⟨.fetch,pc,4⟩], reads, []⟩

def shortOutputTrace (base extent : Address) : List Observation :=
  [extentObservation base 0 [⟨.read,extent + 8,8⟩],
    extentObservation base 4, extentObservation base 8,
    extentObservation base 376, extentObservation base 380]

def shortConfigTrace (base extent : Address) : List Observation :=
  [extentObservation base 0 [⟨.read,extent + 8,8⟩],
    extentObservation base 4, extentObservation base 8,
    extentObservation base 12 [⟨.read,extent,8⟩],
    extentObservation base 16, extentObservation base 20,
    extentObservation base 384, extentObservation base 388]

/-- The insufficient-layout branch completes with the caller's continuation,
without touching config data or writing memory. -/
theorem small_execution_scoped {os : OS} {load : Load os.profile} {s : State}
    (h : Entry os load s) (small : (key os load s).outputExtent < resultSize) :
    ∃ trace t, Scoped load.actualEntry s trace t ∧ trace.length = 5 ∧
      t.mem = s.mem ∧ configPtr t = 1 ∧ t.pc = load.actualCall + 4 ∧
      ExtentReadsOnly s trace ∧ NoWrites trace ∧
      trace = shortOutputTrace load.actualEntry (extentPtr s) := by
  let base := load.actualEntry
  let value := s.mem.read64 (extentPtr s + 8)
  have rd : s.mem.canRead (extentPtr s + 8) 8 = true := by
    simpa using h.extentReadable 8 (by decide)
  have smallNat : value.toNat < 32 := by
    simp only [key, publicView, resultSize] at small
    rw [readWord_at] at small
    exact small
  let a := (s.writeReg64 (.gpr 9) value).advancePC
  let b := (a.setPState (AddWithCarry64 value (~~~32#64) true).2).advancePC
  let c := b.setPC (base + 376)
  let d := (c.writeReg64 (.gpr 0) 1).advancePC
  let t := d.setPC (d.readReg64 (.gpr 30))
  have e0 : (program base).evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 8)) s = a :=
    eval_load base s 1 9 8 rd
  have av : a.readReg64 (.gpr 9) = value := by
    simp [a, State.writeReg64, State.readReg64, RegFile.read, RegFile.write,
      State.advancePC, State.setPC]
  have e1 : (program base).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 9) 32 false) a = b := by
    rw [eval_cmp, av]
    rfl
  have carry : b.pstate.c = false := by
    change (AddWithCarry64 value (~~~32#64) true).2.c = false
    rw [compareCarry]
    exact decide_eq_false (by change ¬32 ≤ value.toNat; omega)
  have e2 : (program base).evalInst (.bCond .CC 368) b = c := by
    rw [eval_cc, carry]
    simp [a, b, c, h.pc, base, State.advancePC, State.setPC, State.setPState, State.writeReg64,
      BitVec.add_assoc, show 4#64 + (4#64 + 368#64) = 376#64 by decide]
  have e3 : (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 1 0) c = d :=
    eval_status base c 1
  have pa : a.pc = base + 4 := by simp [a, base, h.pc, State.advancePC, State.setPC, State.writeReg64]
  have pb : b.pc = base + 8 := by
    simp [b, pa, State.advancePC, State.setPC, State.setPState, BitVec.add_assoc,
      show 4#64 + 4#64 = 8#64 by decide]
  have pd : d.pc = base + 380 := by
    simp [d, c, State.advancePC, State.setPC, State.writeReg64, BitVec.add_assoc,
      show 376#64 + 4#64 = 380#64 by decide]
  have returned : t.pc = load.actualCall + 4 := by
    simpa [t, d, c, b, a, State.advancePC, State.setPC, State.setPState, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write] using h.link
  have status : configPtr t = 1 := by
    simp [configPtr, t, d, c, b, a, State.advancePC, State.setPC, State.setPState,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  let trace := [
    observe s (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 8)),
    observe a (.addSubImm .W64 .SUBS .xzr (.gpr 9) 32 false),
    observe b (.bCond .CC 368), observe c (.moveWide .W64 .MOVZ (.gpr 0) 1 0),
    observe d (.ret (.gpr 30))]
  have noStores : NoWrites trace := by
    intro o member
    simp only [trace, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    all_goals rfl
  have reads : ExtentReadsOnly s trace := by
    intro o member e data
    simp only [trace, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · simp only [observe, List.mem_singleton] at data
      rw [data]
      exact ⟨rfl,Or.inr rfl,rfl⟩
    all_goals cases data
  have traceExact : trace = shortOutputTrace load.actualEntry (extentPtr s) := by
    simp only [trace, shortOutputTrace, extentObservation, observe, h.pc, pa, pb, pd, base,
      extentPtr, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    rfl
  refine ⟨trace, t, ?_, rfl, rfl, status, returned, reads, noStores, traceExact⟩
  refine next ⟨0, by decide⟩ h.code h.running ?_ (by decide +kernel) (by intro r; simp) e0 ?_
  · simpa [base] using h.pc
  refine next ⟨1, by decide⟩ h.code h.running pa (by decide +kernel) (by intro r; simp) e1 ?_
  refine next ⟨2, by decide⟩ h.code h.running pb (by decide +kernel) (by intro r; simp) e2 ?_
  refine next ⟨94, by decide⟩ h.code h.running rfl (by decide +kernel) (by intro r; simp) e3 ?_
  exact last ⟨95, by decide⟩ h.code h.running pd (by decide +kernel) rfl


/-- A short physical config extent returns its documented error before
reading any configuration bytes, even if the size word is unreadable. -/
theorem short_config_execution_scoped {os : OS} {load : Load os.profile} {s : State}
    (h : Entry os load s) (room : resultSize ≤ (key os load s).outputExtent)
    (small : (key os load s).configExtent < configPrefix) :
    ∃ trace t, Scoped load.actualEntry s trace t ∧ trace.length = 8 ∧
      t.mem = s.mem ∧ configPtr t = 6 ∧ t.pc = load.actualCall + 4 ∧
      ExtentReadsOnly s trace ∧ NoWrites trace ∧
      trace = shortConfigTrace load.actualEntry (extentPtr s) := by
  let base := load.actualEntry
  let outValue := s.mem.read64 (extentPtr s + 8)
  let inValue := s.mem.read64 (extentPtr s)
  have outRead : s.mem.canRead (extentPtr s + 8) 8 = true := by
    simpa using h.extentReadable 8 (by decide)
  have inRead : s.mem.canRead (extentPtr s) 8 = true := by
    simpa using h.extentReadable 0 (by decide)
  have outBound : 32 ≤ outValue.toNat := by
    simp only [key, publicView, resultSize, readWord_at] at room
    exact room
  have inBound : inValue.toNat < 192 := by
    simp only [key, publicView, configPrefix, readWord_at] at small
    simpa [inValue] using small
  let a := (s.writeReg64 (.gpr 9) outValue).advancePC
  let b := (a.setPState (AddWithCarry64 outValue (~~~32#64) true).2).advancePC
  let c := b.advancePC
  let d := (c.writeReg64 (.gpr 9) inValue).advancePC
  let e := (d.setPState (AddWithCarry64 inValue (~~~192#64) true).2).advancePC
  let f := e.setPC (base + 384)
  let g := (f.writeReg64 (.gpr 0) 6).advancePC
  let t := g.setPC (g.readReg64 (.gpr 30))
  have e0 : (program base).evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 8)) s = a :=
    eval_load base s 1 9 8 outRead
  have av : a.readReg64 (.gpr 9) = outValue := by
    simp [a, State.writeReg64, State.readReg64, RegFile.read, RegFile.write,
      State.advancePC, State.setPC]
  have e1 : (program base).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 9) 32 false) a = b := by
    rw [eval_cmp, av]
    rfl
  have carry : b.pstate.c = true := by
    change (AddWithCarry64 outValue (~~~32#64) true).2.c = true
    rw [compareCarry]
    exact decide_eq_true outBound
  have e2 : (program base).evalInst (.bCond .CC 368) b = c := by rw [eval_cc, carry]; rfl
  have ca : c.readReg64 (.gpr 1) = extentPtr s := by
    simp [c, b, a, extentPtr, State.advancePC, State.setPC, State.setPState, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write]
  have e3 : (program base).evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 0#64)) c = d := by
    have rd : c.mem.canRead (c.readReg64 (.gpr 1) + 0#64) 8 = true := by
      rw [ca, BitVec.add_zero]
      exact inRead
    rw [eval_load base c 1 9 0#64 rd, ca, BitVec.add_zero]
    rfl
  have dv : d.readReg64 (.gpr 9) = inValue := by
    simp [d, State.writeReg64, State.readReg64, RegFile.read, RegFile.write,
      State.advancePC, State.setPC]
  have e4 : (program base).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 9) 192 false) d = e := by
    rw [eval_cmp, dv]
    rfl
  have carry₂ : e.pstate.c = false := by
    change (AddWithCarry64 inValue (~~~192#64) true).2.c = false
    rw [compareCarry]
    exact decide_eq_false (by change ¬192 ≤ inValue.toNat; omega)
  have e5 : (program base).evalInst (.bCond .CC 364) e = f := by
    rw [eval_cc, carry₂]
    simp [a, b, c, d, e, f, h.pc, base, State.advancePC, State.setPC, State.setPState, State.writeReg64,
      BitVec.add_assoc, BitVec.reduceAdd]
  have e6 : (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 6 0) f = g :=
    eval_status base f 6
  have pa : a.pc = base + 4 := by simp [a, base, h.pc, State.advancePC, State.setPC, State.writeReg64]
  have pb : b.pc = base + 8 := by
    simp [b, pa, State.advancePC, State.setPC, State.setPState, BitVec.add_assoc, BitVec.reduceAdd]
  have pc : c.pc = base + 12 := by
    simp [c, pb, State.advancePC, State.setPC, BitVec.add_assoc, BitVec.reduceAdd]
  have pd : d.pc = base + 16 := by
    simp [d, pc, State.advancePC, State.setPC, State.writeReg64, BitVec.add_assoc, BitVec.reduceAdd]
  have pe : e.pc = base + 20 := by
    simp [e, pd, State.advancePC, State.setPC, State.setPState, BitVec.add_assoc, BitVec.reduceAdd]
  have pg : g.pc = base + 388 := by
    simp [g, f, State.advancePC, State.setPC, State.writeReg64, BitVec.add_assoc, BitVec.reduceAdd]
  have returned : t.pc = load.actualCall + 4 := by
    simpa [t, g, f, e, d, c, b, a, State.advancePC, State.setPC, State.setPState, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write] using h.link
  have status : configPtr t = 6 := by
    simp [configPtr, t, g, f, e, d, c, b, a, State.advancePC, State.setPC, State.setPState,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  let trace := [
    observe s (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 8)),
    observe a (.addSubImm .W64 .SUBS .xzr (.gpr 9) 32 false),
    observe b (.bCond .CC 368),
    observe c (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 0#64)),
    observe d (.addSubImm .W64 .SUBS .xzr (.gpr 9) 192 false),
    observe e (.bCond .CC 364), observe f (.moveWide .W64 .MOVZ (.gpr 0) 6 0),
    observe g (.ret (.gpr 30))]
  have noStores : NoWrites trace := by
    intro o member
    simp only [trace, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rfl
  have reads : ExtentReadsOnly s trace := by
    intro o member e data
    simp only [trace, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [observe, List.mem_singleton] at data
      rw [data]
      exact ⟨rfl,Or.inr rfl,rfl⟩
    · cases data
    · cases data
    · simp only [observe, List.mem_singleton] at data
      rw [data]
      have same : c.readReg64 (.gpr 1) = extentPtr s := by
        simp [c, b, a, extentPtr, State.advancePC, State.setPC, State.setPState, State.writeReg64,
          State.readReg64, RegFile.write, RegFile.read]
      exact ⟨rfl,Or.inl ((BitVec.add_zero _).trans same),rfl⟩
    all_goals cases data
  have traceExact : trace = shortConfigTrace load.actualEntry (extentPtr s) := by
    have same : c.readReg64 (.gpr 1) = extentPtr s := by
      simp [c, b, a, extentPtr, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.write, RegFile.read]
    simp only [trace, shortConfigTrace, extentObservation, observe, h.pc, pa, pb, pc, pd, pe, pg, base,
      same, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    rfl
  refine ⟨trace, t, ?_, rfl, rfl, status, returned, reads, noStores, traceExact⟩
  refine next ⟨0, by decide⟩ h.code h.running ?_ (by decide +kernel) (by intro r; simp) e0 ?_
  · simpa [base] using h.pc
  refine next ⟨1, by decide⟩ h.code h.running pa (by decide +kernel) (by intro r; simp) e1 ?_
  refine next ⟨2, by decide⟩ h.code h.running pb (by decide +kernel) (by intro r; simp) e2 ?_
  refine next ⟨3, by decide⟩ h.code h.running pc (by decide +kernel) (by intro r; simp) e3 ?_
  refine next ⟨4, by decide⟩ h.code h.running pd (by decide +kernel) (by intro r; simp) e4 ?_
  refine next ⟨5, by decide⟩ h.code h.running pe (by decide +kernel) (by intro r; simp) e5 ?_
  refine next ⟨96, by decide⟩ h.code h.running rfl (by decide +kernel) (by intro r; simp) e6 ?_
  exact last ⟨97, by decide⟩ h.code h.running pg (by decide +kernel) rfl

theorem small_execution {os : OS} {load : Load os.profile} {s : State}
    (h : Entry os load s) (small : (key os load s).outputExtent < resultSize) :
    ∃ trace t, Fetched (program load.actualEntry) s trace t ∧ trace.length = 5 ∧
      t.mem = s.mem ∧ configPtr t = 1 ∧ t.pc = load.actualCall + 4 := by
  obtain ⟨trace,t,run,len,mem,status,pc,_,_⟩ := small_execution_scoped h small
  exact ⟨trace,t,run.fetched,len,mem,status,pc⟩

theorem short_config_execution {os : OS} {load : Load os.profile} {s : State}
    (h : Entry os load s) (room : resultSize ≤ (key os load s).outputExtent)
    (small : (key os load s).configExtent < configPrefix) :
    ∃ trace t, Fetched (program load.actualEntry) s trace t ∧ trace.length = 8 ∧
      t.mem = s.mem ∧ configPtr t = 6 ∧ t.pc = load.actualCall + 4 := by
  obtain ⟨trace,t,run,len,mem,status,pc,_,_⟩ := short_config_execution_scoped h room small
  exact ⟨trace,t,run.fetched,len,mem,status,pc⟩

end Quic.Layout.ARM64
