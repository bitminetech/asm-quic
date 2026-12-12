import Proofs.QuicStreamCreditX86_64Frame

namespace Quic.StreamCredit.X86_64

open X86 Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def streamPart (p : Public) : List Access :=
  if streamOpen p.state then Side.stream.stageTrace p.entry p.buffers p.windows.stream p.state.stream
  else []

def trace (p : Public) : List Access :=
  guardTrace p.entry p.buffers p.state.stream.flags ++ streamPart p ++
    Side.connection.stageTrace p.entry p.buffers p.windows.connection p.state.connection ++
    [plain p.entry 166 2, loadAt p.entry 168 1 p.stack]

def streamMemory (p : Public) (mem : Mem) : Mem :=
  if streamOpen p.state then Side.stream.stageMemory mem p.buffers p.windows.stream p.state.stream
  else mem

def finalMemory (p : Public) (mem : Mem) : Mem :=
  Side.connection.stageMemory (streamMemory p mem) p.buffers p.windows.connection p.state.connection

theorem streamMemory_keeps_word (p : Public) (mem : Mem) (a : Address)
    (max : ApartWords a (Side.stream.maxAddress p.buffers))
    (flags : ApartWords a (Side.stream.flagsAddress p.buffers)) :
    (streamMemory p mem).readSize .q a = mem.readSize .q a := by
  unfold streamMemory
  split
  · exact stageMemory_keeps_word _ _ _ _ _ _ max flags
  · rfl

theorem streamMemory_keeps_connection {profile} {p : Public} (g : Geometry profile p)
    (mem : Mem) (i : Nat) (fit : i + 8 ≤ connectionSize) :
    (streamMemory p mem).readSize .q (address p.buffers.connection i) =
      mem.readSize .q (address p.buffers.connection i) := by
  apply streamMemory_keeps_word
  · exact wordApart g.connectionValid g.streamValid (connectionSeparateStream g)
      fit (show streamMaxOffset + 8 ≤ streamSize by decide)
  · exact wordApart g.connectionValid g.streamValid (connectionSeparateStream g)
      fit (show streamFlagsOffset + 8 ≤ streamSize by decide)

theorem streamMemory_keeps_window {profile} {p : Public} (g : Geometry profile p)
    (mem : Mem) :
    (streamMemory p mem).readSize .q (address p.buffers.config configConnectionOffset) =
      mem.readSize .q (address p.buffers.config configConnectionOffset) := by
  apply streamMemory_keeps_word
  · exact wordApart g.configValid g.streamValid (configSeparateStream g)
      (show configConnectionOffset + 8 ≤ configSize by decide) (show streamMaxOffset + 8 ≤ streamSize by decide)
  · exact wordApart g.configValid g.streamValid (configSeparateStream g)
      (show configConnectionOffset + 8 ≤ configSize by decide) (show streamFlagsOffset + 8 ≤ streamSize by decide)

theorem stackApart {os : OS} {p : Public} (g : Geometry os.profile p) (side : Side) :
    (Region.mk p.stack 8).Disjoint (side.region p.buffers) := by
  have sc := (List.pairwise_cons.mp g.separate).1 (Region.mk p.stack os.profile.stack)
    (by simp)
  have cc := (List.pairwise_cons.mp (List.pairwise_cons.mp g.separate).2).1
    (Region.mk p.stack os.profile.stack)
    (by simp)
  intro a stk data
  cases side
  · exact sc a data (by cases os <;> exact stk)
  · exact cc a data (by cases os <;> exact stk)

theorem finalMemory_keeps_stack {os : OS} {p : Public} (g : Geometry os.profile p) (m : Mem) :
    (finalMemory p m).readSize .q p.stack = m.readSize .q p.stack := by
  have st : (Region.mk p.stack 8).Valid := by cases os <;> exact g.stackValid
  have away (side : Side) (i : Nat) (fit : i + 8 ≤ (side.region p.buffers).size) :
      ApartWords p.stack (address (side.slot p.buffers) i) := by
    have eq : (side.region p.buffers).base = side.slot p.buffers := by cases side <;> rfl
    rw [← eq, show p.stack = address (Region.mk p.stack 8).base 0 by simp [address]]
    exact wordApart st (side.regionValid g) (stackApart g side) (by change 0 + 8 ≤ 8; decide) fit
  unfold finalMemory
  rw [stageMemory_keeps_word _ _ _ _ _ _ (away .connection _ (by credit_offsets))
    (away .connection _ (by credit_offsets))]
  exact streamMemory_keeps_word p m _ (away .stream _ (by credit_offsets))
    (away .stream _ (by credit_offsets))

def clear (s : Cpu) : Cpu :=
  let (af, q) := s.undefBit
  move (flagsAt q (Flags.logic .d 0 af q.flags) (q.rip+2)) .rax 0 (q.rip+2)

theorem clearStatus (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = clear s := by
  simp [clear, move, flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Regs.get, Regs.set, Value.trunc, Size.mask]

theorem returnToCaller (s : Cpu) (live : s.ms = none)
    (pc : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s =
      {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, pc, Value.writeView]

theorem finish (b r : Address) (s : Cpu) (ready : Ready b r s)
    (start : s.rip = address b 166) (link : s.mem.readSize .q s.regs.rsp = r)
    (retCanonical : canonical r = true) :
    ∃ t, Walk b r [plain b 166 2, loadAt b 168 1 s.regs.rsp] s t ∧
      t.rip = r ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs.rax = status ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ preserved s t := by
  let q := pcAt (clear s) (address b 168)
  let t := {q with regs := {q.regs with rsp := s.regs.rsp + 8}, rip := r}
  have w0 : Walk b r [plain b 166 2] s q := by
    apply atStep ready start (bs := [0x31,0xc0])
      (op := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩)
      (by exact List.getElem_mem (l := sites) (n := 41) (by decide))
    · simp [observe, plain, start]
    · rw [clearStatus s ready.live]
      have pc : s.rip + BitVec.ofNat 64 2 = address b 168 := by rw [start, address_add]
      simp [q, clear, pcAt, move, flagsAt, Cpu.undefBit, pc]
  have w1 : Walk b r [loadAt b 168 1 s.regs.rsp] q t := by
    apply atStep (ready.same (t := q) rfl rfl) (off := 168) rfl
      (bs := [0xc3]) (op := ⟨.ret,1⟩)
      (by exact List.getElem_mem (l := sites) (n := 42) (by decide))
    · rfl
    · have qlink : q.mem.readSize .q q.regs.rsp = r := link
      rw [returnToCaller q ready.live (by rw [qlink]; exact retCanonical), qlink]
      rfl
  refine ⟨t, w0.append w1, rfl, ready.live, rfl, rfl, rfl, ?_⟩
  refine ⟨?_, rfl, rfl, rfl⟩
  intro reg rax rcx r8 r9 r10 r11 rsp
  cases reg <;> simp_all [t, q, clear, move, flagsAt, pcAt, Cpu.undefBit, Regs.get, Regs.set]

theorem streamRun {os : OS} {l : Load os.profile} {s : Cpu} (e : Loaded os l s) :
    let p := publicKey (os := os) l s
    ∃ t, Walk p.entry p.returnPC (guardTrace p.entry p.buffers p.state.stream.flags ++ streamPart p) s t ∧
      t.rip = address p.entry 97 ∧ Ready p.entry p.returnPC t ∧ t.mem = streamMemory p s.mem ∧
      buffers t = p.buffers ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.r11 = maxWord ∧ preserved s t := by
  intro p
  have ready := ready_from_entry e
  have start : s.rip = address p.entry 0 := by simpa [address, p, publicKey] using e.pc
  obtain ⟨u, walk, pcU, liveU, ramU, cap, flags, spU, preservedU, argsU⟩ :=
    guard p.entry p.returnPC s ready start
  have readyU : Ready p.entry p.returnPC u := ⟨ramU ▸ ready.loaded, liveU, ready.apart, ready.canonical⟩
  by_cases opened : streamOpen p.state
  · have pc : u.rip = address p.entry Side.stream.firstLoad := by
      have openFields : p.state.stream.flags &&& receiveDone = 0 ∧ p.state.streamFinal = noFinal := opened
      change u.rip = address p.entry (guardDest p.state.stream.flags p.state.streamFinal) at pcU
      simpa only [guardDest, if_pos openFields] using pcU
    have grants : StageReady .stream p.entry (buffers u) := argsU ▸ stageReady_from_entry .stream e
    have flagU (_ : Side.stream = .stream) : u.regs.rax = (readCredit .stream u.mem (buffers u)).flags := by
      rw [argsU, ramU]
      exact flags
    obtain ⟨v, run, pc, readyV, memV, argsV, spV, capV, preservedV⟩ :=
      stage .stream p.entry p.returnPC u readyU pc grants cap flagU
    refine ⟨v, ?_, pc, readyV, ?_, argsV.trans argsU, spV.trans spU, capV,
      preserved_trans preservedU preservedV⟩
    · rw [argsU, ramU] at run
      simpa only [streamPart, if_pos opened] using walk.append run
    · rw [argsU, ramU] at memV
      simpa only [streamMemory, if_pos opened] using memV
  · refine ⟨u, ?_, ?_, readyU, ?_, argsU, spU, cap, preservedU⟩
    · simpa only [streamPart, if_neg opened, List.append_nil] using walk
    · have closed : ¬ (p.state.stream.flags &&& receiveDone = 0 ∧ p.state.streamFinal = noFinal) := opened
      change u.rip = address p.entry (guardDest p.state.stream.flags p.state.streamFinal) at pcU
      simpa only [guardDest, if_neg closed] using pcU
    · simpa only [streamMemory, if_neg opened] using ramU

theorem replay {os : OS} {l : Load os.profile} {s : Cpu} (e : Loaded os l s) :
    let p := publicKey (os := os) l s
    ∃ t, Executes p.entry p.returnPC (trace p) s t ∧
      t.rip = p.returnPC ∧ t.ms = none ∧ t.mem = finalMemory p s.mem ∧
      t.regs.rax = status ∧ t.regs.rsp = s.regs.rsp + 8 ∧ preserved s t := by
  intro p
  obtain ⟨u, walk, pcU, readyU, memU, argsU, spU, capU, preserveU⟩ := streamRun e
  have args : buffers u = p.buffers := argsU
  have grants : StageReady .connection p.entry (buffers u) := argsU ▸ stageReady_from_entry .connection e
  obtain ⟨v, vwalk, pcV, readyV, memV, argsV, spV, _, preserveV⟩ :=
    stage .connection p.entry p.returnPC u readyU pcU grants capU (by intro h; cases h)
  have field (off : Nat) (fit : off + 8 ≤ connectionSize) :
      u.mem.readSize .q (address (buffers u).connection off) =
        s.mem.readSize .q (address p.buffers.connection off) := by
    rw [args, memU]
    exact streamMemory_keeps_connection e.geometry s.mem off fit
  have creditU : readCredit .connection u.mem (buffers u) = p.state.connection := by
    change (⟨u.mem.readSize .q (address (buffers u).connection connectionDoneOffset),
        u.mem.readSize .q (address (buffers u).connection connectionMaxOffset),
        u.mem.readSize .q (address (buffers u).connection connectionFlagsOffset)⟩ : Credit) = _
    rw [field _ (by decide), field _ (by decide), field _ (by decide)]
    rfl
  have windowU : u.mem.readSize .q (address (buffers u).config configConnectionOffset) = p.windows.connection := by
    rw [args, memU, streamMemory_keeps_window e.geometry]
    rfl
  change Walk p.entry p.returnPC (Side.connection.stageTrace p.entry (buffers u)
      (u.mem.readSize .q (address (buffers u).config configConnectionOffset))
      (readCredit .connection u.mem (buffers u))) u v at vwalk
  rw [windowU, creditU, args] at vwalk
  change v.mem = Side.connection.stageMemory u.mem (buffers u)
      (u.mem.readSize .q (address (buffers u).config configConnectionOffset))
      (readCredit .connection u.mem (buffers u)) at memV
  rw [windowU, creditU, args, memU] at memV
  have sp : v.regs.rsp = p.stack := spV.trans spU
  have link : v.mem.readSize .q v.regs.rsp = p.returnPC := by
    rw [sp, show v.mem = finalMemory p s.mem from memV, finalMemory_keeps_stack e.geometry]
    exact e.returnWord
  obtain ⟨t, ret, pcT, liveT, memT, statusT, spT, preserveT⟩ :=
    finish p.entry p.returnPC v readyV pcV link e.returnCanonical
  refine ⟨t, ?_, pcT, liveT, memT.trans memV, statusT, ?_,
    preserved_trans (preserved_trans preserveU preserveV) preserveT⟩
  · rw [sp] at ret
    exact (((walk.append vwalk).append ret).finish pcT)
  · rw [spT, sp]
    rfl

end Quic.StreamCredit.X86_64
