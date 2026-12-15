import Proofs.QuicActionX86_64Start

namespace Quic.Action.X86_64
open X86 Quic.Baseline Registered Quic.Put24.Contract
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false

variable {os : OS} {l : Load os.profile} {x : Input}

theorem success (h : Entry os l x) (fit : (key (os := os) l x).fits) :
    let k := key (os := os) l x
    ∃ t, Walk k (traceAt k) x.cpu t ∧ t.regs.rax = 0 ∧
      t.mem.read = published x.cpu.mem.read k (kind x.cpu) ∧ (registered os).abi l x t := by
  let k := key (os := os) l x
  obtain ⟨s, prefixRun, prep⟩ := prepare h fit
  have sc := scope h
  have lim : k.actionOffset + k.requested ≤ k.extent := fit
  have min : 16 ≤ k.requested := h.geometry.admitted.2.2.1
  have len : 8 * payloadWords k = k.requested - 16 := payloadLength h.geometry
  have off : 24 ≤ k.actionOffset := offsetGe k
  let ptr := address k.actions (k.actionOffset + 16)
  have bound : ptr.toNat + 8 * payloadWords k ≤ 2^64 := by
    by_cases hn : payloadWords k = 0
    · have := ptr.isLt; omega
    exact (subRegion (start := k.actionOffset + 16) (size := 8 * payloadWords k)
      h.geometry.listValid (by change k.actionOffset + 16 + 8 * payloadWords k ≤ k.extent; omega)
      (by omega)).1
  have stores : ∀ j < payloadWords k, StoreAt k (address ptr (8*j)) := by
    intro j hj
    unfold ptr
    rw [address_assoc]
    exact inList h.geometry _ (by change k.actionOffset + 16 + 8*j + 8 ≤ k.extent; omega)
  obtain ⟨u, loop, rd, pc, mem, total, offset, listReg, outReg, frame⟩ :=
    clearLoop sc ptr (payloadWords k) prep.ready bound stores prep.pc prep.pointer prep.remaining
  have payload : u.mem.read = withPayload x.cpu.mem.read k (kind x.cpu) := by
    rw [mem, prep.mem, len]; rfl
  have rdi : u.regs.rdi = k.actions := listReg.trans prep.listReg
  have rdx : u.regs.rdx = k.output := outReg.trans prep.outReg
  have r8 : u.regs.r8 = BitVec.ofNat 64 (k.count + k.requested) := total.trans prep.total
  have rax : u.regs.rax = BitVec.ofNat 64 k.actionOffset := offset.trans prep.offset
  let a := next68 k u
  let b := next72 k a
  let c := next75 k b
  let d := next77 k c
  have countAt : StoreAt k (u.regs.rdi + 16) := by
    rw [rdi]; exact inList h.geometry 16 (by change 16 + 8 ≤ k.extent; omega)
  have resultAt : StoreAt k u.regs.rdx := by rw [rdx]; exact inResult h.geometry
  have m1 := rd.store countAt u.regs.r8
  have ra : Ready k a := ⟨rd.live,m1.image,rd.stack,m1.ret⟩
  have m2 := ra.store resultAt u.regs.rax
  have rb : Ready k b := ⟨rd.live,m2.image,rd.stack,m2.ret⟩
  have rc : Ready k c := ⟨rd.live,m2.image,rd.stack,m2.ret⟩
  have post : Walk k [writeAt k.entry 68 4 (u.regs.rdi + 16), writeAt k.entry 72 3 u.regs.rdx,
      ordinary k.entry 75 2, readAt k.entry 77 1 c.regs.rsp] u d :=
    (((step68 sc rd pc).append (step72 sc ra rfl)).append (step75 sc rb rfl)).append (step77 sc rc rfl)
  rw [rdi,rdx,rc.stack] at post
  have tail : Walk k (tailTrace k) u d := post
  refine ⟨d, ?_, rfl, ?_, rfl, rd.live, ?_, transFrame (transFrame prep.frame frame)
    (show preserved u d from ⟨rfl,rfl⟩)⟩
  · have walk := ((prefixRun.append loop).append tail)
    simpa only [traceAt, if_pos fit, List.append_assoc, k, ptr] using walk
  · change ((u.mem.writeSize .q (u.regs.rdi + 16) u.regs.r8).writeSize .q u.regs.rdx u.regs.rax).read = _
    rw [wordEffect _ _ _ resultAt.valid, wordEffect _ _ _ countAt.valid, payload, rdi,rdx,r8,rax]
    rfl
  · change c.regs.rsp + 8#64 = _
    rw [rc.stack]; rfl

theorem reached (h : Entry os l x) :
    let k := key (os := os) l x
    ∃ t, Executes l.actualEntry (continuation l) x (traceAt k) x.cpu t ∧
      t.regs.rax = status (k.commit (kind x.cpu)) ∧
      Completed k (kind x.cpu) x.cpu.mem.read t.mem.read ∧ (registered os).abi l x t ∧
      (∀ e ∈ traceAt k, Fits (k.code imageX86) ⟨.fetch,e.pc,e.width⟩) := by
  let k := key (os := os) l x
  by_cases fit : k.fits
  · obtain ⟨t, run, stat, mem, abi⟩ := success h fit
    refine ⟨t, permitted h run abi.1 abi.2.1, ?_, ?_, abi, run.code⟩
    · rw [stat, Registered.Public.commit, append_eq_some fit]; rfl
    · rw [mem]; exact publishedMatches h.geometry fit _ _
  · obtain ⟨t, run, stat, mem, abi⟩ := small h fit
    refine ⟨t, permitted h run abi.1 abi.2.1, ?_, ?_, abi, run.code⟩
    · rw [stat, Registered.Public.commit, append_eq_none (Nat.lt_of_not_ge fit)]; rfl
    · rw [mem]; exact unchangedCompleted fit _

theorem replayMatches {t : Cpu} {trace : List InstructionEvent} {effects : List ExternalAction}
    (h : Entry os l x) (run : (registered os).execute l x trace effects t) :
    let k := key (os := os) l x
    trace = traceAt k ∧ effects = [] ∧ t.regs.rax = status (k.commit (kind x.cpu)) ∧
    Completed k (kind x.cpu) x.cpu.mem.read t.mem.read ∧ (registered os).abi l x t ∧
    (∀ e ∈ traceAt k, Fits (k.code imageX86) ⟨.fetch,e.pc,e.width⟩) := by
  obtain ⟨u, uRun, stat, bytes, abi, code⟩ := reached h
  obtain ⟨traceEq, outEq⟩ := run.1.unique uRun
  cases outEq
  exact ⟨traceEq, run.2, stat, bytes, abi, code⟩

theorem full (os : OS) : Quic.Baseline.Equal (registered os).Requirements := by
  apply equalOfRunFacts
  constructor
  · exact fun _ _ h => h.geometry
  · constructor
    · intro l s h
      obtain ⟨t, run, _⟩ := reached h
      exact ⟨_, [], t, run, rfl⟩
    · intro l s trace effects t h run
      rw [(replayMatches h run).1]
      exact traceBound os h.geometry
  · intro l s trace effects t h run
    exact (replayMatches h run).2.2.1
  · intro l s trace effects t h run
    exact (replayMatches h run).2.2.2.1
  · intro l l' s s' es es' effects effects' t t' il ir el er same
    obtain ⟨left, noLeft, _⟩ := replayMatches il el
    obtain ⟨right, noRight, _⟩ := replayMatches ir er
    refine ⟨?_, noLeft.trans noRight.symm⟩
    exact left.trans ((congrArg traceAt same).trans right.symm)
  · intro l s trace effects t h run
    rw [(replayMatches h run).1]
    exact ⟨(replayMatches h run).2.2.2.2.2, traceReads os _, traceWrites os h.geometry⟩
  · intro l s trace effects t h run
    exact run.2
  · intro l s trace effects t h run
    exact (replayMatches h run).2.2.2.2.1

theorem linux_equal : LinuxExpected := full .linux
theorem windows_equal : WindowsExpected := full .windows
theorem macos_equal : MacosExpected := full .macos

#print axioms linux_equal
#print axioms windows_equal
#print axioms macos_equal

end Quic.Action.X86_64
