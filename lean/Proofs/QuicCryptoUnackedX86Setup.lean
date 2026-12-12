import Proofs.QuicCryptoUnackedX86Steps

namespace Quic.CryptoUnacked.X86_64

open X86 Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def savedMemory (s : Cpu) : Mem :=
  s.mem.writeSize .q (s.regs.rsp - 8) s.regs.rbx

theorem savedFrame {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {r : Region} (member : r ∈ [s.layout.stateRegion, s.layout.requestRegion,
      ⟨l.actualEntry, x86Image.length⟩, ⟨l.actualCall, (callerBytes os.profile).length⟩])
    {p : Address} (inside : r.Contains p) :
    (savedMemory s.machine).read p = s.machine.mem.read p := by
  have valid : (Region.mk (s.machine.regs.rsp - 8) 8).Valid := by
    have extent := h.geometry.2.2.1
    cases os <;> simp [stackRegion, OS.profile, key, publicKey, Region.Valid] at extent ⊢ <;> omega
  apply writeN_other (s.machine.mem) (s.machine.regs.rsp - 8) p s.machine.regs.rbx 8
  intro j hj eq
  have small : fits ⟨s.machine.regs.rsp - 8, 8⟩
      (address (s.machine.regs.rsp - 8) j) 1 :=
    address_fits _ valid j 1 (by decide) (by change j + 1 ≤ 8; omega)
  have same : p = address (s.machine.regs.rsp - 8) j := eq
  apply stackApart h member p _ inside
  rw [same]
  exact Fits.contains small (by decide)

theorem containsReadByte {r : Region} (valid : r.Valid) {a : Address}
    (f : fits r a 8) {j : Nat} (inside : j < 8) : r.Contains (address a j) := by
  unfold Region.Valid at valid
  unfold fits at f
  unfold Region.Contains
  rw [address_toNat _ _ (by omega)]
  omega

theorem savedAgreement {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {a : Address} (within : fits s.layout.stateRegion a 8 ∨ fits s.layout.requestRegion a 8) :
    (savedMemory s.machine).readSize .q a = s.machine.mem.readSize .q a := by
  apply Mem.readN_congr
  intro j hj
  rcases within with state | req
  · exact savedFrame h (r := s.layout.stateRegion) (by simp)
      (containsReadByte h.wellFormed.stateValid state hj)
  · exact savedFrame h (r := s.layout.requestRegion) (by simp)
      (containsReadByte h.wellFormed.requestValid req hj)

theorem entryPush {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s) :
    let t : Cpu := {s.machine with
      regs := s.machine.regs.set .rsp (s.machine.regs.rsp - 8)
      mem := savedMemory s.machine
      rip := site l.actualEntry 1}
    Walk l.actualEntry (returnPC l)
      [writeAt l.actualEntry 0 1 (s.machine.regs.rsp - 8)] s.machine t ∧
    Ready l.actualEntry (returnPC l) t := by
  intro t
  have ready := readyEntry h
  constructor
  · apply atStep (i := ⟨0, by decide⟩) ready (by simpa [atSite, offsets, x86Sites] using h.pc)
    · change Access.mk s.machine.rip 1 none (some (s.machine.regs.rsp - 8, 8)) = _
      rw [h.pc]
      simp [writeAt, site, offsets, x86Sites]
    · change step ⟨.push .q (.reg .rbx), 1⟩ s.machine = t
      rw [pushRbx _ h.live, h.pc]
      rfl
  · refine ⟨?_, h.live, ready.apart⟩
    intro i hi
    have inside := Fits.contains
      (address_fits ⟨l.actualEntry, x86Image.length⟩ h.geometry.1 i 1 (by decide)
        (by rw [imageLinked] at hi; exact hi)) (by decide)
    exact (savedFrame h (r := ⟨l.actualEntry, x86Image.length⟩) (by simp) inside).trans
      (h.image i hi)


abbrev set (s : Cpu) (r : GPR) (v pc : Val) : Cpu :=
  {s with regs := s.regs.set r v, rip := pc}

private theorem allOnes (x : Val) : x &&& 18446744073709551615#64 = x :=
  BitVec.and_allOnes

theorem argsRead {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s) :
    let base := l.actualEntry
    let a : Cpu := {s.machine with
      regs := s.machine.regs.set .rsp (s.machine.regs.rsp - 8)
      mem := savedMemory s.machine
      rip := site base 1}
    let b := set a .rax (.ofNat 64 s.layout.connOffset) (site base 2)
    let c := set {b with flags := Flags.add .q b.regs.rax b.regs.rdi b.flags}
      .rax s.layout.conn (site base 3)
    let t := set c .r8 (s.layout.space.toBitVec.setWidth 64) (site base 4)
    Walk base (returnPC l) [readAt base 1 3 s.layout.request, idle base 2 3,
      readAt base 3 4 (address s.layout.request 8)] a t ∧ Ready base (returnPC l) t := by
  intro base a b c t
  have ra : Ready base (returnPC l) a := (entryPush h).2
  have rb : Ready base (returnPC l) b := ⟨ra.loaded, ra.live, ra.apart⟩
  have rc : Ready base (returnPC l) c := ⟨ra.loaded, ra.live, ra.apart⟩
  have req : a.regs.rsi = s.layout.request := h.argRequest
  have state : b.regs.rdi = s.layout.state := h.argState
  have w1 : a.mem.readSize .q s.layout.request = .ofNat 64 s.layout.connOffset := by
    rw [show a.mem = savedMemory s.machine by rfl]
    rw [savedAgreement h (.inr (by
      simpa using fit_request h.wellFormed (off := 0) (width := 8) (by decide) (by decide))), readSize_q]
    exact h.layout.connection
  have w2 : c.mem.readSize .q (address s.layout.request 8) =
      s.layout.space.toBitVec.setWidth 64 := by
    rw [show c.mem = savedMemory s.machine by rfl]
    rw [savedAgreement h (.inr (fit_request h.wellFormed (off := 8)
      (width := 8) (by decide) (by decide))), readSize_q]
    exact h.layout.space
  have p1 : Walk base (returnPC l) [readAt base 1 3 s.layout.request] a b := by
    apply atStep (i := ⟨1, by decide⟩) ra rfl
    · change observe ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ a = _
      simp [observe, Ea.addr, Ea.offset, Regs.get, req, readAt]
      rfl
    · change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ a = b
      rw [loadQ a .rax .rsi 0 3 ra.live]
      simp only [Regs.get, req]
      change set a .rax (a.mem.readSize .q (s.layout.request + 0#64)) (address a.rip 3) = b
      rw [show s.layout.request + (0#64) = s.layout.request from BitVec.add_zero _, w1]
      have next : address a.rip 3 = site base 2 := address_add base 1 3
      rw [next]
  have p2 : Walk base (returnPC l) [idle base 2 3] b c := by
    apply atStep (i := ⟨2, by decide⟩) rb rfl rfl
    change step ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩ b = c
    have conn : b.regs.rax + b.regs.rdi = s.layout.conn := by
      rw [state, show b.regs.rax = BitVec.ofNat 64 s.layout.connOffset by rfl]
      simp [Layout.conn, address, BitVec.add_comm]
    simp [step, Cpu.stopped, rb.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
      Value.writeView, Regs.get, Value.trunc, Size.mask, allOnes, Flags.addResult, conn]
    have next : b.rip + 3#64 = site base 3 := address_add base 4 3
    simp only [c, set, next, rb.live]
  have p3 : Walk base (returnPC l) [readAt base 3 4 (address s.layout.request 8)] c t := by
    have req' : c.regs.rsi = s.layout.request := req
    apply atStep (i := ⟨3, by decide⟩) rc rfl
    · change observe ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 8}), 4⟩ c = _
      simp [observe, Ea.addr, Ea.offset, Regs.get, req', readAt, address]
      rfl
    · change step ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 8}), 4⟩ c = t
      rw [loadQ c .r8 .rsi 8 4 rc.live]
      simp only [Regs.get, req']
      rw [show s.layout.request + 8 = address s.layout.request 8 by rfl, w2]
      have next : address c.rip 4 = site base 4 := address_add base 7 4
      rw [next]
  exact ⟨p1.append (p2.append p3), ⟨ra.loaded, ra.live, ra.apart⟩⟩


theorem parseRequest {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s) :
    ∃ t, Walk l.actualEntry (returnPC l)
      [writeAt l.actualEntry 0 1 (s.machine.regs.rsp - 8),
        readAt l.actualEntry 1 3 s.layout.request, idle l.actualEntry 2 3,
        readAt l.actualEntry 3 4 (address s.layout.request 8)] s.machine t ∧
      Ready l.actualEntry (returnPC l) t ∧ t.rip = site l.actualEntry 4 ∧
      t.regs = (((s.machine.regs.set .rsp (s.machine.regs.rsp - 8)).set .rax
        s.layout.conn).set .r8 (s.layout.space.toBitVec.setWidth 64)) ∧
      t.mem = savedMemory s.machine ∧ t.flags.df = s.machine.flags.df ∧
      t.oracle = s.machine.oracle ∧
      {t with
        regs := s.machine.regs
        rip := s.machine.rip
        flags := s.machine.flags
        mem := s.machine.mem} = s.machine := by
  obtain ⟨args, ready⟩ := argsRead h
  have pushed := (entryPush h).1
  refine ⟨_, pushed.append args, ready, rfl, ?_, rfl, rfl, rfl, rfl⟩
  rfl

end Quic.CryptoUnacked.X86_64
