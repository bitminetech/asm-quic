import Proofs.QuicRecvPNX86Classify

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

theorem incrementWord (s : Cpu) (p : Word) (live : s.ms = none)
    (address : addr s.regs.rsp 16 = p) :
    step ⟨.un .inc .q (.mem {base := some .rsp, disp := 16}), 5⟩ s =
    storeWord (statusAt s (Flags.inc .q (s.mem.readSize .q p) s.flags) 0) p
      (s.mem.readSize .q p + 1) 5 := by
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.readMem,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset,
    Cpu.getReg, Regs.get, Value.trunc, Size.mask, mask, Flags.addResult, storeWord, statusAt, addr] at address ⊢
  simp [address]

theorem jumpAt (s : Cpu) (d : Word) (n : Nat) (live : s.ms = none)
    (target : canonical (addr s.rip n + d) = true) :
    step ⟨.jmp (.rel d), n⟩ s = {s with rip := addr s.rip n + d} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip, addr] at target ⊢
  simp [target]

def cursorEvents (base sp : Address) : List Access :=
  [updateWordEvent base 169 5 (addr sp 16), instruction base 174 2]

theorem advanceCursor {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {i : Nat} {s : Cpu} (head : ScanHead l g i s) {t : Cpu}
    (pc : t.rip = addr l.actualEntry 169) (live : t.ms = none) (memory : t.mem = s.mem)
    (stack : t.regs.rsp = bodyStack g) (space : t.regs.r12 = g.layout.space.base)
    (packet : t.regs.r13 = machinePacket g) :
    ∃ es u, Fragment l t es [] u ∧ es.length = 2 ∧ ScanHead l g (i+1) u ∧ es = cursorEvents l.actualEntry (bodyStack g) := by
  let p := addr (frame g.machine) 24
  have addrIndex : addr t.regs.rsp 16 = p := by rw [stack, bodyStack, address_add]
  have cursor : t.mem.readSize .q p = BitVec.ofNat 64 i := by
    rw [memory]
    simpa only [bodyStack, address_add] using head.index
  let a := storeWord (statusAt t (Flags.inc .q (t.mem.readSize .q p) t.flags) 0) p
    (t.mem.readSize .q p + 1) 5
  have bounded : FrameOnly g.machine t.mem := memory.symm ▸ head.bounded
  have aBounded : FrameOnly g.machine a.mem :=
    frameStore loaded bounded (frameWordAddress loaded 24 (by decide))
  have f0 : Fragment l t [observe (row ⟨47, by decide⟩) t] [] a :=
    one loaded ⟨47, by decide⟩ (frameImage loaded bounded) live pc (incrementWord t p live addrIndex)
  have apc : a.rip = addr l.actualEntry 174 := by
    change addr (addr t.rip 0) 5 = _
    rw [pc, address_add, address_add]
  have jump : addr a.rip 2 + (-113 : Word) = addr l.actualEntry 63 := by
    rw [apc, address_add]
    change l.actualEntry + 176#64 + (-113 : Word) = l.actualEntry + 63#64
    bv_omega
  let u := {a with rip := addr l.actualEntry 63}
  have f1 : Fragment l a [observe (row ⟨48, by decide⟩) a] [] u :=
    one loaded ⟨48, by decide⟩ (frameImage loaded aBounded) live apc (by
      rw [show row ⟨48, by decide⟩ = ⟨.jmp (.rel (-113)), 2⟩ from rfl,
        jumpAt a _ _ (show a.ms = none from live) (jump.symm ▸ receiverCanonical loaded (off := 63) (by decide)), jump])
  refine ⟨_, u, f0.append f1, rfl, ⟨live, rfl, aBounded, savedAfterStore loaded (memory.symm ▸ head.saved) (by decide) _, stack, space, packet, ?_, ?_, ?_⟩, ?_⟩
  · change (t.mem.writeSize .q p _).readSize .q (addr (frame g.machine) 8) = _
    rw [wordOutside _ _ _ _ (frameWordsApart loaded (by decide) (by decide) (by decide)), memory]
    exact head.slotBase
  · change (t.mem.writeSize .q p _).readSize .q (addr (bodyStack g) 8) = _
    rw [bodyStack, address_add, wordOutside _ _ _ _ (frameWordsApart loaded (by decide) (by decide) (by decide)), memory]
    simpa only [bodyStack, address_add] using head.count
  · change (t.mem.writeSize .q p _).readSize .q (addr (bodyStack g) 16) = _
    rw [show addr (bodyStack g) 16 = p by simp only [p, bodyStack, address_add], wordOn, cursor,
      BitVec.ofNat_add]
    rfl
  · unfold cursorEvents
    observe_word
    rw [pc, apc, stack]
    simp [addr]

def lowerWord (g : Guest) (i : Nat) : Word := g.machine.mem.readSize .q (slot g i)

def upperWord (g : Guest) (i : Nat) : Word := g.machine.mem.readSize .q (addr (slot g i) 8)

def select (g : Guest) (i : Nat) : Nat → Nat × Nat
  | 0 => (i, 198)
  | fuel+1 =>
    let target := classifyExit (machinePacket g) (lowerWord g i) (upperWord g i)
    if target = 169 then select g (i+1) fuel else (i, target)

def scanEvents (base : Address) (g : Guest) (i : Nat) : Nat → List Access
  | 0 => guardEvents base (bodyStack g)
  | fuel+1 =>
    let sp := bodyStack g
    let pn := machinePacket g
    let lo := lowerWord g i
    let hi := upperWord g i
    guardEvents base sp ++ endpointEvents base sp (slot g i) ++ classificationEvents base pn lo hi ++
      if classifyExit pn lo hi = 169 then
        cursorEvents base sp ++ scanEvents base g (i+1) fuel
      else []

structure ScanExit {os : OS} (l : Load os.profile) (g : Guest) (route : Nat × Nat) (t : Cpu) : Prop where
  pc : t.rip = addr l.actualEntry route.2
  live : t.ms = none
  bounded : FrameOnly g.machine t.mem
  saved : SavedWords g t.mem
  stack : t.regs.rsp = bodyStack g
  space : t.regs.r12 = g.layout.space.base
  packet : t.regs.r13 = machinePacket g
  cursor : t.regs.rcx = BitVec.ofNat 64 route.1
  index : t.mem.readSize .q (addr (bodyStack g) 16) = BitVec.ofNat 64 route.1
  count : t.mem.readSize .q (addr (bodyStack g) 8) = machineCount g
  slotBase : t.mem.readSize .q (bodyStack g) = g.layout.space.base + 80
  active : route.2 ≠ 198 →
    t.regs.r8 = slot g route.1 ∧ t.regs.r9 = lowerWord g route.1 ∧
      t.regs.r10 = upperWord g route.1

theorem walk {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    (legal : (machineCount g).toNat ≤ 12) {fuel i : Nat} (bound : i + fuel = (machineCount g).toNat)
    {q : Cpu} (head : ScanHead l g i q) :
    ∃ es t, Fragment l q es [] t ∧ es.length ≤ 17 * fuel + 3 ∧
      ScanExit l g (select g i fuel) t ∧ es = scanEvents l.actualEntry g i fuel := by
  induction fuel generalizing i q with
  | zero =>
    obtain ⟨es, run, len, guardTrace⟩ := scanIndex loaded head (by omega)
    have done : (machineCount g).toNat ≤ i := by omega
    refine ⟨es, _, run, by omega, ⟨?_, head.live, head.bounded, head.saved, head.stack,
      head.space, head.packet, rfl, head.index, head.count, head.slotBase, ?_⟩, guardTrace⟩
    · simp [select, nextBlock, done]
    · intro h
      exact (h rfl).elim
  | succ fuel ih =>
    have active : i < (machineCount g).toNat := by omega
    obtain ⟨_, guard, guardLen, guardTrace⟩ := scanIndex loaded head (by omega)
    obtain ⟨_, s, reads, readLen, start, live, mem, stack, space, packet, cursor, range, low, high, endpointTrace⟩ :=
      readEndpoints loaded head legal active
    have image := frameImage loaded (mem.symm ▸ head.bounded)
    obtain ⟨_, t, classify, size, same, pc, classTrace⟩ := classifySlot loaded start live image
    have run := (guard.append reads).append classify
    have tm := same.mem.trans mem
    have tl := same.live.trans live
    have ts := same.stack.trans stack
    have tp := same.packet.trans packet
    have tb := same.space.trans space
    rw [packet, low, high] at pc classTrace
    change t.rip = addr l.actualEntry (classifyExit (machinePacket g) (lowerWord g i) (upperWord g i)) at pc
    by_cases again : classifyExit (machinePacket g) (lowerWord g i) (upperWord g i) = 169
    · rw [again] at pc
      obtain ⟨_, u, bump, blen, next, cursorTrace⟩ := advanceCursor loaded head pc tl tm ts tb tp
      obtain ⟨_, v, tail, tlen, result, tailTrace⟩ := ih (i := i+1) (by omega) next
      refine ⟨_, v, (run.append bump).append tail, ?_, ?_, ?_⟩
      · simp only [List.length_append, guardLen, readLen, blen]
        omega
      · simpa only [select, if_pos again] using result
      · simp only [guardTrace, endpointTrace, classTrace, cursorTrace, tailTrace, scanEvents,
          if_pos again, List.append_assoc]
        rfl
    · simp only [select, if_neg again]
      refine ⟨_, t, run, ?_, ⟨pc, tl, tm.symm ▸ head.bounded, tm.symm ▸ head.saved, ts, tb, tp,
        same.idx.trans cursor, tm.symm ▸ head.index, tm.symm ▸ head.count,
        tm.symm ▸ head.slotBase, fun _ => ⟨same.range.trans range, same.low.trans low, same.high.trans high⟩⟩, ?_⟩
      · simp only [List.length_append, guardLen, readLen]
        omega
      · simp only [guardTrace, endpointTrace, classTrace, scanEvents, if_neg again, List.append_nil]
        rfl

end Quic.RecvPN.X86_64
