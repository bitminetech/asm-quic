import Proofs.QuicRecvPNX86Start

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def nextBlock (s : Cpu) (base : Address) (cond : Prop) [Decidable cond] (yes no : Nat) : Cpu :=
  {s with rip := addr base (if cond then yes else no)}

theorem branchAt {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {q : Cpu} {i : Fin receiverEncodings.length} {cond : Prop} [Decidable cond]
    {old yes no n : Nat} {c : Cc} {disp : Word}
    (encoding : row i = ⟨.jcc c disp, n⟩) (offset : receiverEncodings[i].1 = old)
    (pc : q.rip = addr l.actualEntry old)
    (live : q.ms = none) (img : HasImage q.mem l.actualEntry Linked.recvX86.bytes)
    (eval : c.eval q.flags = decide cond)
    (taken : addr (addr l.actualEntry old) n + disp = addr l.actualEntry yes)
    (skipped : old + n = no) (valid : yes < Linked.recvX86.bytes.length) :
    Fragment l q [observe (row i) q] [] (nextBlock q l.actualEntry cond yes no) := by
  have dst := receiverCanonical loaded valid
  have addrDst : addr q.rip n + disp = addr l.actualEntry yes := by rw [pc, taken]
  have effect : step (row i) q = nextBlock q l.actualEntry cond yes no := by
    rw [encoding, jccAt q c disp n live (addrDst.symm ▸ dst), eval, addrDst, pc, address_add, skipped]
    by_cases h : cond <;> simp [nextBlock, h]
  have fragment := one loaded i img live (offset.symm ▸ pc) effect
  simpa only [encoding, callsAt] using fragment

def shiftedReg (s : Cpu) (dst : GPR) (n : Nat) : Cpu :=
  let (cf, u) := s.undefBit
  let (ofl, v) := u.undefBit
  let (af, w) := v.undefBit
  let value := s.regs.get dst <<< (4 : Nat)
  move (statusAt w (Flags.shiftFlags .shl .q (s.regs.get dst) value 4 cf ofl af s.flags) 0) dst value n

theorem shiftWord (s : Cpu) (dst : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.shift .shl .q (.reg dst) (.imm8 4), n⟩ s = shiftedReg s dst n := by
  have wordMask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [shiftedReg, move, statusAt, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw,
    Value.writeView, Regs.get, Regs.set, Value.trunc, Size.mask, wordMask, Flags.shiftCount, addr]

def addedWord (s : Cpu) (dst : GPR) (rhs : Word) (n : Nat) : Cpu :=
  move (statusAt s (Flags.add .q (s.regs.get dst) rhs s.flags) 0) dst (s.regs.get dst + rhs) n

theorem addWord (s : Cpu) (dst src : GPR) (disp : Word) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg dst) (.mem {base := some src, disp := disp}), n⟩ s =
      addedWord s dst (s.mem.readSize .q (s.regs.get src + disp)) n := by
  have wordMask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [addedWord, move, statusAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.setReg, Cpu.getReg,
    Cpu.setFlags, Cpu.setRip, Value.writeView, Value.trunc, Size.mask, wordMask, addr, Flags.addResult]

def slot (g : Guest) (i : Nat) : Address := addr (addr g.layout.space.base 80) (16*i)

theorem slotsDisjointStack {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {i h : Nat} (active : i < 12) (half : h ≤ 8) :
    ∀ k < 8, ¬ (⟨frame g.machine, 96⟩ : Region).Contains (addr (addr (slot g i) h) k) := by
  have extent := loaded.geom.extent.1
  change 496 ≤ g.layout.space.size at extent
  have valid := loaded.geom.valid g.layout.space (by simp)
  have v : g.layout.space.base.toNat + g.layout.space.size ≤ 2^64 := valid
  apply frameDataApart loaded valid ((List.pairwise_cons.mp loaded.geom.separate).1 _ (by simp))
  unfold slot
  rw [address_add, address_add, ← Nat.add_assoc]
  change g.layout.space.base.toNat ≤ (addr g.layout.space.base (80 + 16*i + h)).toNat ∧
    (addr g.layout.space.base (80 + 16*i + h)).toNat + 8 ≤ g.layout.space.base.toNat + g.layout.space.size
  rw [addrValue _ _ (by omega)]
  omega

def indexTest (s : Cpu) (g : Guest) (i : Nat) : Cpu :=
  let a := move s .rcx (BitVec.ofNat 64 i) 5
  statusAt a (Flags.sub .q (BitVec.ofNat 64 i) (machineCount g) a.flags) 5

def guardEvents (base sp : Address) : List Access :=
  [readWordEvent base 63 5 (addr sp 16), readWordEvent base 68 5 (addr sp 8),
    instruction base 73 2]

theorem scanIndex {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {i : Nat} {s : Cpu} (head : ScanHead l g i s) (fits : i ≤ 12) :
    ∃ es, Fragment l s es []
      (nextBlock (indexTest s g i) l.actualEntry ((machineCount g).toNat ≤ i) 198 75) ∧ es.length = 3 ∧ es = guardEvents l.actualEntry (bodyStack g) := by
  let a := move s .rcx (BitVec.ofNat 64 i) 5
  let b := indexTest s g i
  have img := frameImage loaded head.bounded
  have e0 : step (row ⟨17, by decide⟩) s = a := by
    change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}),5⟩ s = _
    rw [loadWord _ _ _ _ _ head.live]
    change move s .rcx (s.mem.readSize .q (addr s.regs.rsp 16)) 5 = _
    rw [head.stack, head.index]
  have f0 : Fragment l s [observe (row ⟨17, by decide⟩) s] [] a :=
    one loaded ⟨17, by decide⟩ img head.live head.pc e0
  have apc : a.rip = addr l.actualEntry 68 := by
    change addr s.rip 5 = _
    rw [head.pc, address_add]
  have e1 : step (row ⟨18, by decide⟩) a = b := by
    change step ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}),5⟩ a = _
    rw [cmpWord a _ _ _ _ (show a.ms = none from head.live)]
    change statusAt a (Flags.sub .q (BitVec.ofNat 64 i) (s.mem.readSize .q (addr s.regs.rsp 8)) a.flags) 5 = _
    rw [head.stack, head.count]
    rfl
  have f1 : Fragment l a [observe (row ⟨18, by decide⟩) a] [] b :=
    one loaded ⟨18, by decide⟩ img head.live apc e1
  have bpc : b.rip = addr l.actualEntry 73 := by
    change addr a.rip 5 = _
    rw [apc, address_add]
  have decideBranch : Cc.eval .ae b.flags = decide ((machineCount g).toNat ≤ i) := by
    change Cc.eval .ae (Flags.sub .q (BitVec.ofNat 64 i) _ a.flags) = _
    rw [notBelow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have f2 := branchAt loaded (i := ⟨19, by decide⟩) rfl rfl bpc head.live img decideBranch
    (show addr (addr l.actualEntry 73) 2 + (123 : Word) = addr l.actualEntry 198 by
      change addr (addr (addr l.actualEntry 73) 2) 123 = _
      rw [address_add, address_add])
    (show 73+2 = 75 by decide) (by decide)
  refine ⟨_, (f0.append f1).append f2, rfl, ?_⟩
  have stackA : a.regs.rsp = bodyStack g := head.stack
  unfold guardEvents
  observe_word
  rw [head.pc, apc, bpc, head.stack, stackA]
  simp [addr]

def endpointEvents (base sp p : Address) : List Access :=
  [instruction base 75 3, instruction base 78 4, readWordEvent base 82 4 sp,
    readWordEvent base 86 3 p, readWordEvent base 89 4 (addr p 8)]

theorem readEndpoints {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {i : Nat} {q : Cpu} (head : ScanHead l g i q) (legal : (machineCount g).toNat ≤ 12)
    (active : i < (machineCount g).toNat) :
    let s := nextBlock (indexTest q g i) l.actualEntry ((machineCount g).toNat ≤ i) 198 75
    ∃ es t, Fragment l s es [] t ∧ es.length = 5 ∧ t.rip = addr l.actualEntry 93 ∧ t.ms = none ∧
      t.mem = q.mem ∧ t.regs.rsp = bodyStack g ∧ t.regs.r12 = g.layout.space.base ∧
      t.regs.r13 = machinePacket g ∧ t.regs.rcx = BitVec.ofNat 64 i ∧ t.regs.r8 = slot g i ∧
      t.regs.r9 = g.machine.mem.readSize .q (slot g i) ∧
      t.regs.r10 = g.machine.mem.readSize .q (addr (slot g i) 8) ∧
      es = endpointEvents l.actualEntry (bodyStack g) (slot g i) := by
  let s := nextBlock (indexTest q g i) l.actualEntry ((machineCount g).toNat ≤ i) 198 75
  let a := move s .r8 s.regs.rcx 3
  let b := shiftedReg a .r8 4
  let c := addedWord b .r8 (b.mem.readSize .q b.regs.rsp) 4
  let d := move c .r9 (c.mem.readSize .q c.regs.r8) 3
  let t := move d .r10 (d.mem.readSize .q (addr d.regs.r8 8)) 4
  have spc : s.rip = addr l.actualEntry 75 := by
    change addr l.actualEntry (if (machineCount g).toNat ≤ i then 198 else 75) = _
    rw [if_neg (by omega)]
  have live : s.ms = none := head.live
  have bLive : b.ms = none := head.live
  have img := frameImage loaded head.bounded
  have apc : a.rip = addr l.actualEntry 78 := by
    change addr s.rip 3 = _
    rw [spc, address_add]
  have bpc : b.rip = addr l.actualEntry 82 := by
    change addr (addr a.rip 0) 4 = _
    rw [apc, address_add, address_add]
  have cpc : c.rip = addr l.actualEntry 86 := by
    change addr (addr b.rip 0) 4 = _
    rw [bpc, address_add, address_add]
  have dpc : d.rip = addr l.actualEntry 89 := by
    change addr c.rip 3 = _
    rw [cpc, address_add]
  have tpc : t.rip = addr l.actualEntry 93 := by
    change addr d.rip 4 = _
    rw [dpc, address_add]
  have f0 : Fragment l s [observe (row ⟨20, by decide⟩) s] [] a :=
    one loaded ⟨20, by decide⟩ img live spc (moveReg _ _ _ _ live)
  have f1 : Fragment l a [observe (row ⟨21, by decide⟩) a] [] b :=
    one loaded ⟨21, by decide⟩ img live apc (shiftWord a _ _ live)
  have f2 : Fragment l b [observe (row ⟨22, by decide⟩) b] [] c := by
    have eq := addWord b .r8 .rsp 0 4 bLive
    rw [show b.regs.get .rsp = b.regs.rsp from rfl, show (0 : Word) = 0#64 from rfl, BitVec.add_zero] at eq
    exact one loaded ⟨22, by decide⟩ img bLive bpc eq
  have f3 : Fragment l c [observe (row ⟨23, by decide⟩) c] [] d := by
    have eq := loadWord c .r9 .r8 0 3 (show c.ms = none from live)
    rw [show c.regs.get .r8 = c.regs.r8 from rfl, show (0 : Word) = 0#64 from rfl, BitVec.add_zero] at eq
    exact one loaded ⟨23, by decide⟩ img live cpc eq
  have f4 : Fragment l d [observe (row ⟨24, by decide⟩) d] [] t :=
    one loaded ⟨24, by decide⟩ img live dpc (loadWord d _ _ _ _ live)
  have atSlot : c.regs.r8 = slot g i := by
    change (BitVec.ofNat 64 i <<< (4 : Nat)) + q.mem.readSize .q q.regs.rsp = _
    rw [head.stack, head.slotBase, slot, addr, addr, BitVec.shiftLeft_eq_mul_twoPow]
    rw [BitVec.add_comm, BitVec.mul_comm, show BitVec.twoPow 64 4 = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_mul]
    rfl
  have low : t.regs.r9 = g.machine.mem.readSize .q (slot g i) := by
    change q.mem.readSize .q c.regs.r8 = _
    rw [atSlot]
    exact frameRead head.bounded _ (by simpa [addr] using slotsDisjointStack loaded (i := i) (h := 0) (by omega) (by decide))
  have high : t.regs.r10 = g.machine.mem.readSize .q (addr (slot g i) 8) := by
    change q.mem.readSize .q (addr c.regs.r8 8) = _
    rw [atSlot]
    exact frameRead head.bounded _ (slotsDisjointStack loaded (i := i) (h := 8) (by omega) (by decide))
  refine ⟨_, t, (((f0.append f1).append f2).append f3).append f4, rfl, tpc, live,
    rfl, head.stack, head.space, head.packet, rfl, atSlot, low, high, ?_⟩
  have bs : b.regs.rsp = bodyStack g := head.stack
  have ds : d.regs.r8 = slot g i := atSlot
  unfold endpointEvents
  observe_word
  rw [spc, apc, bpc, cpc, dpc, bs, atSlot, ds]
  simp [addr]

end Quic.RecvPN.X86_64
