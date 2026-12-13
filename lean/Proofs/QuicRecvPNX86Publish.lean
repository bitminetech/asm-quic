import Proofs.QuicRecvPNX86Mutate

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr retPC)

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

structure ExitReady {os : OS} (l : Load os.profile) (g : Guest) (s : Cpu) : Prop where
  pc : s.rip = addr l.actualEntry 257
  live : s.ms = none
  image : HasImage s.mem l.actualEntry Linked.recvX86.bytes
  saved : SavedWords g s.mem
  stack : s.regs.rsp = bodyStack g
  link : s.mem.readSize .q g.machine.regs.rsp = retPC l

theorem loadReturnFits {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g) :
    ∀ j < 8, (stackRegion os.profile g.machine.regs.rsp).Contains (addr g.machine.regs.rsp j) ∧
      ¬ (⟨frame g.machine, 96⟩ : Region).Contains (addr g.machine.regs.rsp j) := by
  intro j hj
  have valid := loaded.geom.valid (stackRegion os.profile g.machine.regs.rsp) (by simp)
  have size : os.profile.stack = 8 := by cases os <;> rfl
  have sp : addr (frame g.machine) 96 = g.machine.regs.rsp := by
    unfold frame addr
    bv_omega
  have inside : (stackRegion os.profile g.machine.regs.rsp).Contains (addr g.machine.regs.rsp j) := by
    have h := regionAt valid (i := 96+j) (by
      change 96+j < privateStackSize os.profile + os.profile.stack
      rw [frameBytes, size]
      omega)
    have loc : (stackRegion os.profile g.machine.regs.rsp).base = frame g.machine := by
      simp [stackRegion, frame, frameBytes]
    rw [loc, ← address_add, sp] at h
    exact h
  refine ⟨inside, ?_⟩
  intro small
  have endLocal := frameNatural loaded
  have spVol := loaded.geom.stackBase
  rw [frameBytes] at spVol
  have wide : g.machine.regs.rsp.toNat + 8 ≤ 2^64 := by
    unfold stackRegion at valid
    rw [frameBytes, size] at valid
    change (frame g.machine).toNat + (96+8) ≤ 2^64 at valid
    omega
  have n := small.2
  change (addr g.machine.regs.rsp j).toNat < (frame g.machine).toNat + 96 at n
  rw [addrValue _ _ (by omega)] at n
  omega

theorem returnWordWorking {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {m : Mem} (working : WorkingMem g m) :
    m.readSize .q g.machine.regs.rsp = retPC l := by
  rw [← loaded.link]
  apply readN_eq
  intro j hj
  have h := loadReturnFits loaded j hj
  exact working _ h.2 (fun inSpace => (List.pairwise_cons.mp loaded.geom.separate).1
    _ (by simp) _ (spaceSubregion loaded _ inSpace) h.1)

theorem seenWordFits (g : Guest) :
    Fits g.layout.seenRegion g.layout.seen.base 8 :=
  ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem seenWordIn {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {j : Nat} (hj : j < 8) : g.layout.seen.Contains (addr g.layout.seen.base j) := by
  exact regionAt (loaded.geom.valid g.layout.seen (by simp)) (Nat.lt_of_lt_of_le hj loaded.geom.extent.2.2)

theorem seenStackApart {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g) :
    g.layout.seen.Disjoint (stackRegion os.profile g.machine.regs.rsp) :=
  (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp loaded.geom.separate).2).2).1 _
    (by simp)

theorem seenRetainsSaved {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {m : Mem} (saved : SavedWords g m) (value : Word) :
    SavedWords g (m.writeSize .q g.layout.seen.base value) := by
  have apart (i : Nat) (fits : i+8 ≤ 96) :
      ∀ j < 8, ∀ k < 8, addr (addr (frame g.machine) i) j ≠ addr g.layout.seen.base k := by
    intro j hj k hk eq
    exact seenStackApart loaded _ (seenWordIn loaded hk) (eq ▸ (by
      have v := loaded.geom.valid (stackRegion os.profile g.machine.regs.rsp) (by simp)
      rw [address_add]
      have h := regionAt v (i := i+j) (by
        change i+j < privateStackSize os.profile + os.profile.stack
        rw [frameBytes]
        omega)
      have loc : (stackRegion os.profile g.machine.regs.rsp).base = frame g.machine := by
        simp [stackRegion, frame, frameBytes]
      rwa [loc] at h))
  refine ⟨?_, ?_⟩
  · rw [wordOutside _ _ _ _ (apart _ (by decide))]
    exact saved.1
  · intro j hj
    rw [spillLocation _ (by omega), wordOutside _ _ _ _ (apart _ (by omega)), ← spillLocation _ (by omega)]
    exact saved.2 j hj

theorem seenRetainsImage {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {m : Mem} (img : HasImage m l.actualEntry Linked.recvX86.bytes) (value : Word) :
    HasImage (m.writeSize .q g.layout.seen.base value) l.actualEntry Linked.recvX86.bytes := by
  intro i hi
  rw [← img i hi]
  apply writeNOutside
  intro j hj eq
  have split := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp loaded.geom.separate).2).2).1
  exact split (receiverRegion l) (by simp [x86CodeRegions]) _ (seenWordIn loaded hj)
    (eq ▸ receiverContains loaded hi)

theorem seenRetainsLink {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {m : Mem} (link : m.readSize .q g.machine.regs.rsp = retPC l) (value : Word) :
    (m.writeSize .q g.layout.seen.base value).readSize .q g.machine.regs.rsp = retPC l := by
  rw [wordOutside _ _ _ _ ?_, link]
  intro i hi j hj eq
  exact seenStackApart loaded _ (seenWordIn loaded hj) (eq ▸ (loadReturnFits loaded i hi).1)

def putStatus (s : Cpu) (n : Nat) (v : Word) : Cpu := move s .rax v n

theorem movStatus (s : Cpu) (n : Nat) (v : Word) (live : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm v), n⟩ s = putStatus s n (v &&& 4294967295#64) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.trunc, Value.writeView, Size.mask, putStatus, move, addr, BitVec.and_assoc]

def zeroStatus (s : Cpu) : Cpu :=
  let (af, t) := s.undefBit
  putStatus (statusAt t (Flags.logic .d 0 af s.flags) 0) 2 0

theorem xorStatus (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = zeroStatus s := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw,
    Value.trunc, Value.writeView, Size.mask, zeroStatus, putStatus, move, statusAt, addr]

def rejectedEvents (base : Address) : List Access := [instruction base 252 5]

theorem rejectReady {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (ready : BodyReady g s) (pc : s.rip = addr l.actualEntry 252) :
    ∃ es t, Fragment l s es [] t ∧ ExitReady l g t ∧ t.regs.rax = 2 ∧ t.mem = s.mem ∧ es.length = 1 ∧ es = rejectedEvents l.actualEntry := by
  let t := putStatus s 5 2
  have ran : Fragment l s [observe (row ⟨70, by decide⟩) s] [] t := by
    apply one loaded ⟨70, by decide⟩ (workingRecv loaded ready.working) ready.live pc
    exact movStatus _ _ _ ready.live
  refine ⟨_, t, ran, ⟨offsetPC pc rfl, ready.live, workingRecv loaded ready.working, ready.saved,
    ready.stack, returnWordWorking loaded ready.working⟩, rfl, rfl, rfl, ?_⟩
  unfold rejectedEvents
  observe_word
  rw [pc]

def resultEvents (base : Address) (seen : Bool) : List Access :=
  if seen then [instruction base 235 5] else [instruction base 231 2, instruction base 233 2]

theorem prepareSeen {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (seen : Bool) (ready : BodyReady g s)
    (pc : s.rip = addr l.actualEntry (if seen then 235 else 231)) :
    ∃ es t, Fragment l s es [] t ∧ BodyReady g t ∧ t.rip = addr l.actualEntry 240 ∧
      t.regs.rax = (if seen then 1 else 0) ∧ t.mem = s.mem ∧ es.length ≤ 2 ∧ es = resultEvents l.actualEntry seen := by
  cases seen
  · let a := zeroStatus s
    have f0 : Fragment l s [observe (row ⟨63, by decide⟩) s] [] a :=
      one loaded ⟨63, by decide⟩ (workingRecv loaded ready.working) ready.live pc (xorStatus s ready.live)
    have apc : a.rip = addr l.actualEntry 233 := by
      change addr (addr s.rip 0) 2 = _
      rw [pc, address_add, address_add]
      rfl
    obtain ⟨f1, tr⟩ := jumpTo loaded (ready.transport (t := a) rfl rfl rfl)
      (i := ⟨64, by decide⟩) (d := 5) (n := 2) rfl apc (directPC apc rfl)
      (by decide : 240 < Linked.recvX86.bytes.length)
    refine ⟨_, _, f0.append f1, tr, rfl, rfl, rfl, by simp, ?_⟩
    have src : s.rip = addr l.actualEntry 231 := pc
    simp only [resultEvents, Bool.false_eq_true, if_false]
    observe_word
    rw [src, apc]
    rfl
  · let t := putStatus s 5 1
    have ran : Fragment l s [observe (row ⟨65, by decide⟩) s] [] t := by
      apply one loaded ⟨65, by decide⟩ (workingRecv loaded ready.working) ready.live pc
      exact movStatus _ _ _ ready.live
    refine ⟨_, t, ran, ready.transport rfl rfl rfl, offsetPC pc rfl, rfl, rfl, by simp, ?_⟩
    have src : s.rip = addr l.actualEntry 235 := pc
    simp only [resultEvents, if_true]
    observe_word
    rw [src]

def publishEvents (base sp p : Address) (seen : Bool) : List Access :=
  resultEvents base seen ++ [readWordEvent base 240 5 (addr sp 32), writeWordEvent base 245 3 p,
    instruction base 248 2, instruction base 250 2]

theorem publishSeen {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (seen : Bool) (ready : BodyReady g s)
    (pc : s.rip = addr l.actualEntry (if seen then 235 else 231)) :
    ∃ es t, Fragment l s es [] t ∧ ExitReady l g t ∧ t.regs.rax = 0 ∧
      t.mem = s.mem.writeSize .q g.layout.seen.base (if seen then 1 else 0) ∧ es.length ≤ 6 ∧
        es = publishEvents l.actualEntry (bodyStack g) g.layout.seen.base seen := by
  obtain ⟨_, a, prelude, ar, apc, status, mem, preLength, preTrace⟩ := prepareSeen loaded seen ready pc
  let b := move a .rcx g.layout.seen.base 5
  let c := storeWord b g.layout.seen.base (if seen then 1 else 0) 3
  let d := zeroStatus c
  have addrSeen : a.mem.readSize .q (a.regs.rsp + 32#64) = g.layout.seen.base := by
    rw [ar.stack]
    change a.mem.readSize .q (addr (bodyStack g) 32) = _
    rw [bodyStack, address_add]
    exact ar.saved.1
  have f0 : Fragment l a [observe (row ⟨66, by decide⟩) a] [] b := by
    have h := loadBody loaded ar (i := ⟨66, by decide⟩) (dst := .rcx) (src := .rsp) (d := 32) (n := 5) rfl apc
    change Fragment l a [_] [] (move a .rcx (a.mem.readSize .q (a.regs.rsp + 32#64)) 5) at h
    rwa [addrSeen] at h
  have bpc : b.rip = addr l.actualEntry 245 := offsetPC apc rfl
  have f1 : Fragment l b [observe (row ⟨67, by decide⟩) b] [] c := by
    apply one loaded (q := b) ⟨67, by decide⟩ (workingRecv loaded ar.working) (show b.ms = none from ar.live) bpc
    change step ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩ b = _
    rw [storeReg _ _ _ _ _ (show b.ms = none from ar.live)]
    change storeWord b (g.layout.seen.base + 0#64) a.regs.rax 3 = c
    rw [BitVec.add_zero, status]
  have cpc : c.rip = addr l.actualEntry 248 := offsetPC bpc rfl
  have img := seenRetainsImage loaded (workingRecv loaded ar.working) (if seen then 1 else 0)
  have f2 : Fragment l c [observe (row ⟨68, by decide⟩) c] [] d :=
    one loaded ⟨68, by decide⟩ img ar.live cpc (xorStatus c ar.live)
  have dpc : d.rip = addr l.actualEntry 250 := by
    change addr (addr c.rip 0) 2 = _
    rw [cpc, address_add, address_add]
  let u := {d with rip := addr l.actualEntry 257}
  have dst : addr d.rip 2 + (5 : Word) = addr l.actualEntry 257 := directPC dpc rfl
  have f3 : Fragment l d [observe (row ⟨69, by decide⟩) d] [] u := by
    apply one loaded (q := d) ⟨69, by decide⟩ img (show d.ms = none from ar.live) dpc
    change step ⟨.jmp (.rel 5), 2⟩ d = u
    rw [jumpAt d _ _ (show d.ms = none from ar.live) (dst.symm ▸ receiverCanonical loaded (off := 257) (by decide)), dst]
  refine ⟨_, u, (((prelude.append f0).append f1).append f2).append f3,
    ⟨rfl, ar.live, img, seenRetainsSaved loaded ar.saved _, ar.stack,
      seenRetainsLink loaded (returnWordWorking loaded ar.working) _⟩, rfl, ?_, ?_, ?_⟩
  · change a.mem.writeSize .q _ _ = _
    rw [mem]
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · have ptr : b.regs.rcx = g.layout.seen.base := rfl
    unfold publishEvents
    rw [preTrace]
    observe_word
    rw [apc, bpc, cpc, dpc, ar.stack, ptr]
    simp [addr, List.append_assoc]

end Quic.RecvPN.X86_64
