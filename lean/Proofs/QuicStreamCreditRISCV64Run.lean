import Proofs.QuicStreamCreditRISCV64Commit

noncomputable section
namespace Quic.StreamCredit.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def Side.stageTrace (d : Side) (b : Baseline.Address) (buf : Buffers) (w : Word) (c : Credit) :
    List Access :=
  d.loadTrace b buf ++ d.mathTrace b w c ++
    if Raises w c then d.commitTrace b buf else []

def Side.stageMemory (d : Side) (s : Guest) (m : RAMMachine) : RAMMachine :=
  if Raises (d.window s) (d.credit s) then
    d.commitMemory s m (candidate (d.window s) (d.credit s)) (d.credit s).flags
  else m

structure StageReady (s : Guest) (m : RAMMachine) (d : Side) : Prop where
  win : WordUnchanged s m (address s.buffers.config d.windowOffset)
  done : WordUnchanged s m (d.doneAddress s.buffers)
  max : WordUnchanged s m (d.maxAddress s.buffers)
  flags : WordUnchanged s m (d.flagAddress s.buffers)

theorem stageReady_of_mem {s : Guest} {m : RAMMachine} (h : m.mem = s.machine.mem) (d : Side) :
    StageReady s m d :=
  ⟨wordUnchanged_of_mem h, wordUnchanged_of_mem h, wordUnchanged_of_mem h, wordUnchanged_of_mem h⟩

structure StageAfter (l : Load .linuxRV) (s : Guest) (m t : RAMMachine) (d : Side) : Prop where
  path : Executes (d.stageTrace l.actualEntry s.buffers (d.window s) (d.credit s)) m t
  frame : Frame s t
  pc : t.regs.get? .PC = some (address l.actualEntry d.skip)
  cap : t.regs.get? .x13 = some maxWord
  cfg : t.regs.get? .x10 = some s.buffers.config
  memory : t.mem = (d.stageMemory s m).mem

theorem stage {l : Load .linuxRV} {s : Guest} (e : Loaded l s) (d : Side)
    {m : RAMMachine} (fm : Frame s m) (grants : StageReady s m d)
    (pc : m.regs.get? .PC = some (address l.actualEntry d.start))
    (cfg : m.regs.get? .x10 = some s.buffers.config)
    (cap : m.regs.get? .x13 = some maxWord)
    (flagReg : d = .stream → m.regs.get? .x5 = some (d.credit s).flags) :
    ∃ t, StageAfter l s m t d := by
  obtain ⟨u, hu⟩ := loadBlock e d fm pc cfg grants.win grants.done grants.max
  obtain ⟨v, hv⟩ := mathBlock e d hu.frame hu.pc (d.window s) (d.credit s)
    hu.win hu.done hu.limit (hu.cap.trans cap)
  have before := append hu.path hv.path
  have memV := hv.memory.trans hu.mem
  have cfgV := hv.config.trans (hu.cfg.trans cfg)
  by_cases raised : Raises (d.window s) (d.credit s)
  · have cp : v.regs.get? .PC = some (address l.actualEntry (d.math+24)) := by
      simpa only [Side.mathDest, if_pos raised] using hv.pc
    have streamFlag (h : d = .stream) : v.regs.get? .x5 = some (d.credit s).flags :=
      hv.flags.trans (hu.flags.trans (flagReg h))
    have bias (h : d = .connection) : v.regs.get? .x17 = some (d.biased s.buffers) :=
      hv.biased.trans (hu.bias h)
    have unchanged : WordUnchanged s v (d.flagAddress s.buffers) := by
      unfold WordUnchanged
      rw [memV]
      exact grants.flags
    obtain ⟨t, ht⟩ := commitBlock e d hv.frame cp (candidate (d.window s) (d.credit s))
      (hv.value raised.1) streamFlag bias unchanged
    refine ⟨t, ?_, ht.frame, ht.pc, ht.cap.trans hv.cap, ht.cfg.trans cfgV, ?_⟩
    · simpa only [Side.stageTrace, if_pos raised] using append before ht.path
    · rw [ht.memory, Side.stageMemory, if_pos raised, Side.commitMemory, Side.commitMemory]
      exact patch_mem (patch_mem memV _ _) _ _
  · refine ⟨v, ?_, hv.frame, ?_, hv.cap, cfgV, ?_⟩
    · simpa only [Side.stageTrace, if_neg raised, List.append_nil] using before
    · simpa only [Side.mathDest, if_neg raised] using hv.pc
    · simpa only [Side.stageMemory, if_neg raised] using memV

def streamPart (p : Public) : List Access :=
  if streamOpen p.state then Side.stream.stageTrace p.entry p.buffers p.windows.stream p.state.stream
  else []

def trace (p : Public) : List Access :=
  guardTrace p.entry p.buffers p.state.stream.flags ++ streamPart p ++
    Side.connection.stageTrace p.entry p.buffers p.windows.connection p.state.connection ++
    [plain p.entry 132 2, plain p.entry 134 2]

def streamMemory (l : Load .linuxRV) (s : Guest) : RAMMachine :=
  if streamOpen (publicKey l s).state then Side.stream.stageMemory s s.machine
  else s.machine

def finalMemory (l : Load .linuxRV) (s : Guest) : RAMMachine :=
  Side.connection.stageMemory s (streamMemory l s)

theorem streamMemory_keeps {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    (a : Baseline.Address)
    (max : ∀ j < 8, ¬ (Region.mk (Side.stream.maxAddress s.buffers) 8).Contains (address a j))
    (flags : ∀ j < 8, ¬ (Region.mk (Side.stream.flagAddress s.buffers) 8).Contains (address a j)) :
    WordUnchanged s (streamMemory l s) a := by
  unfold streamMemory Side.stageMemory
  split
  · split
    · exact patch_keeps_word e _ (flagWritable .stream _) flags
        (patch_keeps_word e _ (maxWritable .stream _) max (wordUnchanged_of_mem rfl))
    · exact wordUnchanged_of_mem rfl
  · exact wordUnchanged_of_mem rfl

theorem connWordSafe {l : Load .linuxRV} {s : Guest} (e : Loaded l s) (i : Nat)
    (fit : i+8 ≤ connectionSize) :
    WordUnchanged s (streamMemory l s) (address s.buffers.connection i) := by
  apply streamMemory_keeps e
  · exact word_apart e.geometry.connectionValid e.geometry.streamValid (connection_stream e.geometry)
      fit (show streamMaxOffset+8 ≤ streamSize by decide)
  · exact word_apart e.geometry.connectionValid e.geometry.streamValid (connection_stream e.geometry)
      fit (show streamFlagsOffset+8 ≤ streamSize by decide)

theorem connWindowSafe {l : Load .linuxRV} {s : Guest} (e : Loaded l s) :
    WordUnchanged s (streamMemory l s) (address s.buffers.config configConnectionOffset) := by
  apply streamMemory_keeps e
  · exact word_apart e.geometry.configValid e.geometry.streamValid (config_stream e.geometry)
      (show configConnectionOffset+8 ≤ configSize by decide) (show streamMaxOffset+8 ≤ streamSize by decide)
  · exact word_apart e.geometry.configValid e.geometry.streamValid (config_stream e.geometry)
      (show configConnectionOffset+8 ≤ configSize by decide) (show streamFlagsOffset+8 ≤ streamSize by decide)

theorem streamRun {l : Load .linuxRV} {s : Guest} (e : Loaded l s) :
    let p := publicKey l s
    ∃ t, Executes (guardTrace p.entry p.buffers p.state.stream.flags ++ streamPart p) s.machine t ∧
      t.regs.get? .PC = some (address p.entry 76) ∧ Frame s t ∧ t.mem = (streamMemory l s).mem ∧
      t.regs.get? .x10 = some s.buffers.config ∧ t.regs.get? .x13 = some maxWord := by
  intro p
  obtain ⟨u, walk, pcU, cap, flags, cfg, fr, memU⟩ := guard e
  change u.regs.get? .PC = some (address p.entry (guardDest p.state.stream.flags p.state.streamFinal)) at pcU
  have streamMem : streamMemory l s =
      if streamOpen p.state then Side.stream.stageMemory s s.machine else s.machine := rfl
  by_cases opened : streamOpen p.state
  · have can : p.state.stream.flags &&& receiveDone = 0 ∧ p.state.streamFinal = noFinal := opened
    have start : u.regs.get? .PC = some (address p.entry Side.stream.start) := by
      simpa only [guardDest, if_pos can] using pcU
    obtain ⟨v, run⟩ := stage e .stream fr (stageReady_of_mem memU _) start cfg cap (fun _ => flags)
    refine ⟨v, ?_, run.pc, run.frame, ?_, run.cfg, run.cap⟩
    · simpa only [streamPart, if_pos opened] using append walk run.path
    · rw [run.memory, streamMem, if_pos opened]
      unfold Side.stageMemory
      split
      · unfold Side.commitMemory
        exact patch_mem (patch_mem memU _ _) _ _
      · exact memU
  · refine ⟨u, ?_, ?_, fr, ?_, cfg, cap⟩
    · simpa only [streamPart, if_neg opened, List.append_nil] using walk
    · have cannot : ¬ (p.state.stream.flags &&& receiveDone = 0 ∧ p.state.streamFinal = noFinal) := opened
      simpa only [guardDest, if_neg cannot] using pcU
    · simpa only [streamMem, if_neg opened] using memU

theorem replay {l : Load .linuxRV} {s : Guest} (e : Loaded l s) :
    let p := publicKey l s
    ∃ t, Executes (trace p) s.machine t ∧ t.regs.get? .PC = some p.returnPC ∧
      t.mem = (finalMemory l s).mem ∧ t.regs.get? .x10 = some status ∧ Frame s t := by
  intro p
  obtain ⟨u, walked, pcU, fu, memU, cfgU, capU⟩ := streamRun e
  have grants : StageReady s u .connection := by
    have fields : StageReady s (streamMemory l s) .connection :=
      ⟨connWindowSafe e, connWordSafe e connectionDoneOffset (by decide),
        connWordSafe e connectionMaxOffset (by decide), connWordSafe e connectionFlagsOffset (by decide)⟩
    constructor
    · unfold WordUnchanged; rw [memU]; exact fields.win
    · unfold WordUnchanged; rw [memU]; exact fields.done
    · unfold WordUnchanged; rw [memU]; exact fields.max
    · unfold WordUnchanged; rw [memU]; exact fields.flags
  obtain ⟨v, run⟩ := stage e .connection fu grants pcU cfgU capU (by intro h; cases h)
  let q := update l.actualEntry v 132 2 .x10 status
  have zeroStatus : Executes [plain l.actualEntry 132 2] v q := by
    apply step_value e run.frame 132 2 (by decide) (by decide) run.pc (.ITYPE (0,r 0,r 10,.ADDI))
      rfl .x10 status (by decide)
    · have rd : (get_arch_pc ()).run v = .ok (address l.actualEntry 132) v := run_read _ _ _ run.pc
      simp [observed, run_map, rd, plain]
    · simp only [scalar, execute_ITYPE, run_bind, read0, run_pure, RETIRE_SUCCESS]
      rfl
  have fq : Frame s q := run.frame.update _ _ _ _ _ (by simp [ScratchRegister]) (by decide) (by decide)
  let t := retired (put (staged l.actualEntry q 134 2) .nextPC p.returnPC) p.returnPC
  have ret : Executes [plain p.entry 134 2] q t := retStep e fq (by credit_regs)
  refine ⟨t, append (append walked run.path) (append zeroStatus ret), read_put _ _ _, ?_, ?_, ?_⟩
  · change v.mem = (finalMemory l s).mem
    rw [run.memory, finalMemory]
    unfold Side.stageMemory
    split
    · unfold Side.commitMemory
      exact patch_mem (patch_mem memU _ _) _ _
    · exact memU
  · credit_regs
  · exact ((fq.next _).next _).pc _

end Quic.StreamCredit.RISCV64
