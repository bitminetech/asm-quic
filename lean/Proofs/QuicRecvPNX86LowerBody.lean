import Proofs.QuicRecvPNX86InsertBody

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def localLower (g : Guest) (i : Nat) (s : Cpu) : Cpu :=
  storeWord s (slot g i) (machinePacket g) 3

theorem slotFits {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {i : Nat} (inside : i < 12) {h : Nat} (part : h ≤ 8) :
    Fits g.layout.spaceRegion (addr (slot g i) h) 8 := by
  unfold slot
  rw [address_add, address_add]
  apply spaceWordFits loaded
  change 80 + (16*i + h) + 8 ≤ 496
  omega

theorem lowerFirst {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {i : Nat} {s : Cpu} (head : ScanExit l g (i, 116) s)
    (active : i < (machineCount g).toNat) (legal : (machineCount g).toNat ≤ 12) :
    let a := localLower g i s
    Fragment l s [observe (row ⟨32, by decide⟩) s] [] a ∧ BodyReady g a ∧
      a.rip = addr l.actualEntry 119 := by
  have range := (head.active (by change 116 ≠ 198; exact of_decide_eq_true rfl)).1
  have ptr : s.regs.get .r8 + (0 : Word) = slot g i := by
    change s.regs.r8 + 0#64 = _
    rw [BitVec.add_zero, range]
  have val : s.regs.get .r13 = machinePacket g := head.packet
  have fit : Fits g.layout.spaceRegion (s.regs.get .r8 + (0 : Word)) 8 := by
    rw [ptr, ← zeroAddress (slot g i)]
    exact slotFits loaded (by omega) (by decide)
  obtain ⟨ran, ready⟩ := storeSpaceAt loaded head.ready (i := ⟨32, by decide⟩) (n := 3)
    (dst := .r8) (src := .r13) (disp := 0) rfl head.pc fit
  rw [ptr, val] at ran ready
  exact ⟨ran, ready, offsetPC head.pc rfl⟩

def lowerNext (g : Guest) (i : Nat) (s : Cpu) : Cpu :=
  let a := localLower g i s
  let b := move a .rdx (BitVec.ofNat 64 (i+1)) 4
  statusAt b (Flags.sub .q b.regs.rdx (machineCount g) b.flags) 5

def lowerEvents (base sp cell : Address) : List Access :=
  [writeWordEvent base 116 3 cell, instruction base 119 4,
    readWordEvent base 123 5 (addr sp 8), instruction base 128 2]

theorem lowerNextGuard {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {i : Nat} {s : Cpu} (head : ScanExit l g (i, 116) s)
    (active : i < (machineCount g).toNat) (legal : (machineCount g).toNat ≤ 12) :
    let t := nextBlock (lowerNext g i s) l.actualEntry ((machineCount g).toNat ≤ i+1) 231 130
    ∃ es, Fragment l s es [] t ∧ BodyReady g t ∧
      t.rip = addr l.actualEntry (if (machineCount g).toNat ≤ i+1 then 231 else 130) ∧ es.length = 4 ∧
      es = lowerEvents l.actualEntry (bodyStack g) (slot g i) := by
  let a := localLower g i s
  let b := move a .rdx (BitVec.ofNat 64 (i+1)) 4
  let q := lowerNext g i s
  obtain ⟨f0, ar, apc⟩ := lowerFirst loaded head active legal
  have f1 : Fragment l a [observe (row ⟨33, by decide⟩) a] [] b := by
    have h := leaBody loaded ar (i := ⟨33, by decide⟩) (dst := .rdx) (src := .rcx) (d := 1) (n := 4) rfl apc
    change Fragment l a [_] [] (move a .rdx (s.regs.rcx + 1#64) 4) at h
    rw [head.cursor, ← show BitVec.ofNat 64 (i+1) = BitVec.ofNat 64 i + 1#64 from BitVec.ofNat_add i 1] at h
    exact h
  have bpc : b.rip = addr l.actualEntry 123 := offsetPC apc rfl
  have br : BodyReady g b := ar.transport rfl rfl rfl
  have count : b.mem.readSize .q (addr (bodyStack g) 8) = machineCount g := by
    change (s.mem.writeSize .q (slot g i) _).readSize .q (addr (bodyStack g) 8) = _
    rw [wordOutside _ _ _ _ ?_, head.count]
    intro j hj k hk equal
    have onSpace := spaceWordIn loaded (a := slot g i) (by
      simpa only [zeroAddress] using slotFits loaded (i := i) (by omega) (h := 0) (by decide)) hk
    have onStack : (⟨frame g.machine, 96⟩ : Region).Contains (addr (addr (bodyStack g) 8) j) := by
      rw [bodyStack, address_add, address_add]
      exact regionAt (frameValid loaded) (by change 8+(8+j) < 96; omega)
    exact spaceStack loaded _ onSpace (equal ▸ onStack)
  have f2 : Fragment l b [observe (row ⟨34, by decide⟩) b] [] q := by
    apply one loaded ⟨34, by decide⟩ (workingRecv loaded br.working) br.live bpc
    change step ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .rsp, disp := 8}), 5⟩ b = _
    rw [cmpWord _ _ _ _ _ br.live]
    change statusAt b (Flags.sub .q b.regs.rdx (b.mem.readSize .q (addr b.regs.rsp 8)) b.flags) 5 = _
    rw [br.stack, count]
    rfl
  have qr : BodyReady g q := br.transport rfl rfl rfl
  have qpc : q.rip = addr l.actualEntry 128 := offsetPC bpc rfl
  have eval : Cc.eval .ae q.flags = decide ((machineCount g).toNat ≤ i+1) := by
    change Cc.eval .ae (Flags.sub .q (BitVec.ofNat 64 (i+1)) (machineCount g) b.flags) = _
    rw [notBelow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i+1 < 2^64)]
  have dst : addr (addr l.actualEntry 128) 2 + (101 : Word) = addr l.actualEntry 231 :=
    directPC (s := {q with rip := addr l.actualEntry 128}) rfl rfl
  have f3 := branchAt loaded (i := ⟨35, by decide⟩) rfl rfl qpc qr.live (workingRecv loaded qr.working)
    eval dst (show 128+2 = 130 from rfl) (by decide)
  refine ⟨_, ((f0.append f1).append f2).append f3, qr.transport rfl rfl rfl, rfl, rfl, ?_⟩
  have cell := (head.active (by decide : 116 ≠ 198)).1
  unfold lowerEvents
  observe_word
  rw [head.pc, apc, bpc, qpc, cell, br.stack]
  simp [addr]

theorem slotSuccessor (g : Guest) (i : Nat) : addr (slot g i) 16 = slot g (i+1) := by
  unfold slot
  rw [address_add, Nat.mul_add]

theorem nextRangeUnwritten {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {m : Mem} (same : FrameOnly g.machine m) {i : Nat} (hi : i+1 < 12) (half : Nat) (h : half ≤ 8) :
    (m.writeSize .q (slot g i) (machinePacket g)).readSize .q (addr (slot g (i+1)) half) =
      g.machine.mem.readSize .q (addr (slot g (i+1)) half) := by
  rw [wordOutside _ _ _ _ ?_, frameRead same _ (slotsDisjointStack loaded hi h)]
  intro j hj k hk eq
  have lim := spaceRegionValid loaded
  change g.layout.space.base.toNat + 496 ≤ 2^64 at lim
  unfold slot at eq
  simp only [address_add] at eq
  have words := congrArg BitVec.toNat eq
  rw [addrValue _ _ (by omega), addrValue _ _ (by omega)] at words
  omega

def lowerAtNext {os : OS} (l : Load os.profile) (g : Guest) (i : Nat) (s : Cpu) : Cpu :=
  nextBlock (lowerNext g i s) l.actualEntry ((machineCount g).toNat ≤ i+1) 231 130

def lowerBridgeCheck {os : OS} (l : Load os.profile) (g : Guest) (i : Nat) (s : Cpu) : Cpu :=
  let a := move (lowerAtNext l g i s) .r9 (lowerWord g (i+1)) 4
  let b := move a .r10 (upperWord g (i+1)) 4
  let c := move (statusAt b (Flags.inc .q b.regs.r10 b.flags) 0) .r10 (b.regs.r10 + 1) 3
  let d := compareRegisters c .r10 .r13 3
  nextBlock d l.actualEntry (upperWord g (i+1) + 1 ≠ machinePacket g) 231 146

theorem incRegWord (s : Cpu) (dst : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.un .inc .q (.reg dst), n⟩ s =
      move (statusAt s (Flags.inc .q (s.regs.get dst) s.flags) 0) dst (s.regs.get dst + 1) n := by
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Value.writeView, Size.mask, mask, addr, move, statusAt, Flags.addResult]

def checkEvents (base nextCell : Address) : List Access :=
  [readWordEvent base 130 4 nextCell, readWordEvent base 134 4 (addr nextCell 8),
    instruction base 138 3, instruction base 141 3, instruction base 144 2]

theorem checkBridge {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {i : Nat} {s : Cpu} (head : ScanExit l g (i, 116) s)
    (active : i+1 < (machineCount g).toNat) (legal : (machineCount g).toNat ≤ 12)
    (ready : BodyReady g (lowerAtNext l g i s)) :
    let t := lowerBridgeCheck l g i s
    ∃ es, Fragment l (lowerAtNext l g i s) es [] t ∧ BodyReady g t ∧
      t.rip = addr l.actualEntry (if upperWord g (i+1) + 1 = machinePacket g then 146 else 231) ∧ es.length = 5 ∧
      es = checkEvents l.actualEntry (slot g (i+1)) := by
  let q := lowerAtNext l g i s
  let a := move q .r9 (lowerWord g (i+1)) 4
  let b := move a .r10 (upperWord g (i+1)) 4
  let c := move (statusAt b (Flags.inc .q b.regs.r10 b.flags) 0) .r10 (b.regs.r10 + 1) 3
  let d := compareRegisters c .r10 .r13 3
  let t := lowerBridgeCheck l g i s
  have qpc : q.rip = addr l.actualEntry 130 := by
    change addr l.actualEntry (if (machineCount g).toNat ≤ i+1 then 231 else 130) = _
    rw [if_neg (Nat.not_le_of_gt active)]
  have range := (head.active (by change 116 ≠ 198; exact of_decide_eq_true rfl)).1
  have lowEq : q.mem.readSize .q (q.regs.r8 + 16#64) = lowerWord g (i+1) := by
    change (s.mem.writeSize .q (slot g i) _).readSize .q (addr s.regs.r8 16) = _
    rw [range, slotSuccessor]
    have found := nextRangeUnwritten loaded head.bounded (i := i) (by omega) 0 (by decide)
    rw [zeroAddress] at found
    exact found
  have highEq : a.mem.readSize .q (a.regs.r8 + 24#64) = upperWord g (i+1) := by
    change (s.mem.writeSize .q (slot g i) _).readSize .q (addr s.regs.r8 24) = _
    rw [range, ← show addr (addr (slot g i) 16) 8 = addr (slot g i) 24 from address_add _ _ _, slotSuccessor]
    exact nextRangeUnwritten loaded head.bounded (i := i) (by omega) 8 (by decide)
  have f0 : Fragment l q [observe (row ⟨36, by decide⟩) q] [] a := by
    have f := loadBody loaded ready (i := ⟨36, by decide⟩) (dst := .r9) (src := .r8) (d := 16) (n := 4) rfl qpc
    change Fragment l q [_] [] (move q .r9 (q.mem.readSize .q (q.regs.r8 + 16#64)) 4) at f
    rwa [lowEq] at f
  have apc : a.rip = addr l.actualEntry 134 := offsetPC qpc rfl
  have ar : BodyReady g a := ready.transport rfl rfl rfl
  have f1 : Fragment l a [observe (row ⟨37, by decide⟩) a] [] b := by
    have f := loadBody loaded ar (i := ⟨37, by decide⟩) (dst := .r10) (src := .r8) (d := 24) (n := 4) rfl apc
    change Fragment l a [_] [] (move a .r10 (a.mem.readSize .q (a.regs.r8 + 24#64)) 4) at f
    rwa [highEq] at f
  have bpc : b.rip = addr l.actualEntry 138 := offsetPC apc rfl
  have f2 : Fragment l b [observe (row ⟨38, by decide⟩) b] [] c :=
    one loaded ⟨38, by decide⟩ (workingRecv loaded ar.working) ar.live bpc (incRegWord _ _ _ ar.live)
  have cpc : c.rip = addr l.actualEntry 141 := by
    change addr (addr b.rip 0) 3 = _
    rw [bpc, address_add, address_add]
  have f3 : Fragment l c [observe (row ⟨39, by decide⟩) c] [] d :=
    one loaded ⟨39, by decide⟩ (workingRecv loaded ar.working) ar.live cpc (cmpReg _ _ _ _ ar.live)
  have dpc : d.rip = addr l.actualEntry 144 := offsetPC cpc rfl
  have eval : Cc.eval .ne d.flags = decide (upperWord g (i+1) + 1 ≠ machinePacket g) := by
    change (!(Flags.sub .q (upperWord g (i+1) + 1) s.regs.r13 c.flags).zf) = _
    rw [head.packet, zeroEqual, decide_not]
    congr 1
  have dst : addr (addr l.actualEntry 144) 2 + (85 : Word) = addr l.actualEntry 231 :=
    directPC (s := {d with rip := addr l.actualEntry 144}) rfl rfl
  have f4 := branchAt loaded (i := ⟨40, by decide⟩) rfl rfl dpc ar.live (workingRecv loaded ar.working)
    eval dst (show 144+2 = 146 from rfl) (by decide)
  refine ⟨_, (((f0.append f1).append f2).append f3).append f4, ready.transport rfl rfl rfl, ?_, rfl, ?_⟩
  · change addr l.actualEntry (if upperWord g (i+1) + 1 ≠ machinePacket g then 231 else 146) = _
    simp
  · have cells : q.regs.r8 = slot g i := range
    have cells' : a.regs.r8 = slot g i := range
    unfold checkEvents
    observe_word
    rw [qpc, apc, bpc, cpc, dpc, cells, cells', ← slotSuccessor]
    simp [addr, BitVec.add_assoc]

end Quic.RecvPN.X86_64
