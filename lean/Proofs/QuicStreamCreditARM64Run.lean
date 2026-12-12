import Proofs.QuicStreamCreditARM64Frame

namespace Quic.StreamCredit.ARM64

open Arm64 Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def streamPart (p : Public) : List Access :=
  if streamOpen p.state then Side.stream.stageTrace p.entry p.buffers p.windows.stream p.state.stream
  else []

def trace (p : Public) : List Access :=
  guardTrace p.entry p.buffers p.state.stream.flags ++ streamPart p ++
    Side.connection.stageTrace p.entry p.buffers p.windows.connection p.state.connection ++
    [plain p.entry 36, plain p.entry 37]

def streamMemory (p : Public) (mem : Memory) : Memory :=
  if streamOpen p.state then Side.stream.stageMemory mem p.buffers p.windows.stream p.state.stream
  else mem

def finalMemory (p : Public) (mem : Memory) : Memory :=
  Side.connection.stageMemory (streamMemory p mem) p.buffers p.windows.connection p.state.connection

theorem streamMemory_keeps_word (p : Public) (mem : Memory) (a : Address)
    (max : ApartWords a (Side.stream.maxAddress p.buffers))
    (flags : ApartWords a (Side.stream.flagsAddress p.buffers)) :
    (streamMemory p mem).read64 a = mem.read64 a := by
  unfold streamMemory
  split
  · exact stageMemory_keeps_word _ _ _ _ _ _ max flags
  · rfl

theorem streamMemory_keeps_connection {profile} {p : Public} (g : Geometry profile p)
    (mem : Memory) (i : Nat) (fit : i + 8 ≤ connectionSize) :
    (streamMemory p mem).read64 (address p.buffers.connection i) =
      mem.read64 (address p.buffers.connection i) := by
  apply streamMemory_keeps_word
  · exact wordApart g.connectionValid g.streamValid (connectionSeparateStream g)
      fit (show streamMaxOffset + 8 ≤ streamSize by decide)
  · exact wordApart g.connectionValid g.streamValid (connectionSeparateStream g)
      fit (show streamFlagsOffset + 8 ≤ streamSize by decide)

theorem streamMemory_keeps_window {profile} {p : Public} (g : Geometry profile p)
    (mem : Memory) :
    (streamMemory p mem).read64 (address p.buffers.config configConnectionOffset) =
      mem.read64 (address p.buffers.config configConnectionOffset) := by
  apply streamMemory_keeps_word
  · exact wordApart g.configValid g.streamValid (configSeparateStream g)
      (show configConnectionOffset + 8 ≤ configSize by decide) (show streamMaxOffset + 8 ≤ streamSize by decide)
  · exact wordApart g.configValid g.streamValid (configSeparateStream g)
      (show configConnectionOffset + 8 ≤ configSize by decide) (show streamFlagsOffset + 8 ≤ streamSize by decide)

theorem after_stream_ready {p : Public} {mem : Memory}
    (data : StageReady .connection p.entry p.buffers mem) :
    StageReady .connection p.entry p.buffers (streamMemory p mem) := by
  unfold streamMemory
  split
  · refine ⟨stageMemory_readable _ _ _ _ _ _ _ data.winRead,
      stageMemory_readable _ _ _ _ _ _ _ data.doneRead,
      stageMemory_readable _ _ _ _ _ _ _ data.maxRead,
      stageMemory_readable _ _ _ _ _ _ _ data.flagRead, ?_, ?_, data.maxCode, data.flagCode, data.separate⟩
    · simpa only [stageMemory_writable] using data.maxWrite
    · simpa only [stageMemory_writable] using data.flagsWrite
  · exact data

theorem finish (base stop : Address) (s : Machine) (ready : Ready base stop s)
    (start : s.pc = site base 36) (link : s.readReg64 .lr = stop) :
    let t := (s.writeReg64 .x0 0).setPC stop
    Walk base stop [plain base 36, plain base 37] s t ∧
    t.pc = stop ∧ t.status = .Running ∧ t.mem = s.mem ∧ reg t 0 = status ∧ preserved s t := by
  intro t
  let q := (s.writeReg64 .x0 0).setPC (site base 37)
  have w0 : Walk base stop [plain base 36] s q := by
    apply atStep ready (by decide) start
    · simp [plain, observation, instructions, start]
    · change (s.writeReg64 .x0 0).advancePC = q
      exact advance base 36 _ start
  have w1 : Walk base stop [plain base 37] q t := by
    apply atStep (show Ready base stop q from ⟨ready.loaded, ready.live, ready.apart⟩)
      (i := 37) (by decide) rfl
    · rfl
    · change q.setPC (q.readReg64 .lr) = t
      rw [show q.readReg64 .lr = stop from link]
      rfl
  refine ⟨w0.append w1, rfl, ready.live, rfl, rfl, ?_⟩
  refine ⟨?_, rfl⟩
  intro r h0 h9 h10 h11 h12 h13 h15
  change r ≠ 0#5 at h0
  simp [t, State.setPC, State.writeReg64, RegFile.read, RegFile.write, h0]

theorem streamRun {os : OS} {l : Load os.profile} {s : Machine} (e : Loaded os l s) :
    let p := publicKey (os := os) l s
    ∃ t, Walk p.entry p.returnPC (guardTrace p.entry p.buffers p.state.stream.flags ++ streamPart p) s t ∧
      t.pc = site p.entry 21 ∧ Ready p.entry p.returnPC t ∧ t.mem = streamMemory p s.mem ∧
      buffers t = p.buffers ∧ reg t 15 = maxWord ∧ preserved s t := by
  intro p
  have ready := ready_from_entry e
  have start : s.pc = site p.entry 0 := by simpa [site, address, p, publicKey] using e.pc
  have flagsReadable : s.mem.canRead (reg s 2 + 48) 8 = true :=
    e.readable (address p.buffers.stream streamFlagsOffset) (by simp [p, publicKey, readAddresses])
  have finalReadable : s.mem.canRead (reg s 2 + 328) 8 = true :=
    e.readable (address p.buffers.stream streamFinalOffset) (by simp [p, publicKey, readAddresses])
  obtain ⟨u, walk, pcU, liveU, ramU, cap, flags, preservedU, argsU⟩ :=
    streamGuard p.entry p.returnPC s ready start flagsReadable finalReadable
  have readyU : Ready p.entry p.returnPC u := ⟨ramU ▸ ready.loaded, liveU, ready.apart⟩
  by_cases opened : streamOpen p.state
  · have pc : u.pc = site p.entry Side.stream.firstLoad := by
      have openFields : readWord s 2 48 &&& receiveDone = 0 ∧ readWord s 2 328 = noFinal := opened
      simpa only [guardDest, if_pos openFields] using pcU
    have g := stageReady_from_entry .stream e
    have grants : StageReady .stream p.entry (buffers u) u.mem := by
      simpa only [argsU, ramU] using g
    have flagU (h : Side.stream = .stream) : reg u 9 = (readCredit .stream u.mem (buffers u)).flags := by
      rw [argsU, ramU]
      exact flags
    obtain ⟨v, run, pc, readyV, memV, argsV, capV, preservedV⟩ :=
      stage .stream p.entry p.returnPC u readyU pc grants cap flagU
    refine ⟨v, ?_, pc, readyV, ?_, argsV.trans argsU, capV, preserved_trans preservedU preservedV⟩
    · rw [argsU, ramU] at run
      simpa only [streamPart, if_pos opened] using walk.append run
    · rw [argsU, ramU] at memV
      simpa only [streamMemory, if_pos opened] using memV
  · refine ⟨u, ?_, ?_, readyU, ?_, argsU, cap, preservedU⟩
    · simpa only [streamPart, if_neg opened, List.append_nil] using walk
    · have closed : ¬ (readWord s 2 48 &&& receiveDone = 0 ∧ readWord s 2 328 = noFinal) := opened
      simpa only [guardDest, if_neg closed] using pcU
    · simpa only [streamMemory, if_neg opened] using ramU

theorem replay {os : OS} {l : Load os.profile} {s : Machine} (e : Loaded os l s) :
    let p := publicKey (os := os) l s
    ∃ t, Executes p.entry p.returnPC (trace p) s t ∧
      t.pc = p.returnPC ∧ t.status = .Running ∧ t.mem = finalMemory p s.mem ∧
      reg t 0 = status ∧ preserved s t := by
  intro p
  obtain ⟨u, walk, pcU, readyU, memU, argsU, capU, preserveU⟩ := streamRun e
  have args : buffers u = p.buffers := argsU
  have origin := stageReady_from_entry .connection e
  have grants : StageReady .connection p.entry (buffers u) u.mem := by
    rw [argsU, memU]
    exact after_stream_ready origin
  obtain ⟨v, vwalk, pcV, readyV, memV, argsV, capV, preserveV⟩ :=
    stage .connection p.entry p.returnPC u readyU pcU grants capU (by intro h; cases h)
  have field (off : Nat) (fit : off + 8 ≤ connectionSize) :
      u.mem.read64 (address (buffers u).connection off) =
        s.mem.read64 (address p.buffers.connection off) := by
    rw [args, memU]
    exact streamMemory_keeps_connection e.geometry s.mem off fit
  have creditU : readCredit .connection u.mem (buffers u) = p.state.connection := by
    change (⟨u.mem.read64 (address (buffers u).connection connectionDoneOffset),
        u.mem.read64 (address (buffers u).connection connectionMaxOffset),
        u.mem.read64 (address (buffers u).connection connectionFlagsOffset)⟩ : Credit) = _
    rw [field _ (by decide), field _ (by decide), field _ (by decide)]
    rfl
  have windowU : u.mem.read64 (address (buffers u).config configConnectionOffset) = p.windows.connection := by
    rw [args, memU, streamMemory_keeps_window e.geometry]
    rfl
  have link : v.readReg64 .lr = p.returnPC := by
    change v.regs.read 30 = _
    have preserved := preserved_trans preserveU preserveV
    rw [preserved.1 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact e.link
  obtain ⟨ret, pcT, liveT, memT, statusT, preserveT⟩ := finish p.entry p.returnPC v readyV pcV link
  refine ⟨_, ?_, pcT, liveT, ?_, statusT, preserved_trans (preserved_trans preserveU preserveV) preserveT⟩
  · change Walk p.entry p.returnPC (Side.connection.stageTrace p.entry (buffers u)
        (u.mem.read64 (address (buffers u).config configConnectionOffset))
        (readCredit .connection u.mem (buffers u))) u v at vwalk
    rw [windowU, creditU, args] at vwalk
    exact (((walk.append vwalk).append ret).execute pcT)
  · change v.mem = Side.connection.stageMemory u.mem (buffers u)
        (u.mem.read64 (address (buffers u).config configConnectionOffset))
        (readCredit .connection u.mem (buffers u)) at memV
    rw [windowU, creditU, args, memU] at memV
    exact memT.trans memV

end Quic.StreamCredit.ARM64
