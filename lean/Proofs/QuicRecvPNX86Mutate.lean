import Proofs.QuicRecvPNX86LowerBody

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

def bridgeArguments (g : Guest) (i : Nat) (s : Cpu) : Cpu :=
  let a := storeWord s (slot g i) (lowerWord g (i+1)) 3
  let b := move a .rdi g.layout.space.base 3
  let c := storeWord b (addr (frame g.machine) 32) (BitVec.ofNat 64 (i+1)) 5
  move c .rsi (addr (frame g.machine) 32) 5

theorem marshalBridge {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {i : Nat} {s : Cpu} (head : ScanExit l g (i, 116) s) (within : i < 12)
    (ready : BodyReady g (lowerBridgeCheck l g i s))
    (pc : (lowerBridgeCheck l g i s).rip = addr l.actualEntry 146) :
    let q := lowerBridgeCheck l g i s
    let t := bridgeArguments g i q
    ∃ es, Fragment l q es [] t ∧ BodyReady g t ∧ t.rip = addr l.actualEntry 162 ∧
      t.regs.rdi = g.layout.space.base ∧ t.regs.rsi = addr (frame g.machine) 32 ∧
      t.mem.readSize .q t.regs.rsi = BitVec.ofNat 64 (i+1) ∧ es.length = 4 := by
  let q := lowerBridgeCheck l g i s
  let a := storeWord q (slot g i) (lowerWord g (i+1)) 3
  let b := move a .rdi g.layout.space.base 3
  let c := storeWord b (addr (frame g.machine) 32) (BitVec.ofNat 64 (i+1)) 5
  let t := bridgeArguments g i q
  have range := (head.active (by change 116 ≠ 198; exact of_decide_eq_true rfl)).1
  have target : q.regs.get .r8 + (0 : Word) = slot g i := by
    change s.regs.r8 + 0#64 = _
    rw [BitVec.add_zero, range]
  have val : q.regs.get .r9 = lowerWord g (i+1) := rfl
  have inSpace : Fits g.layout.spaceRegion (q.regs.get .r8 + (0 : Word)) 8 := by
    rw [target]
    simpa only [zeroAddress] using slotFits loaded (i := i) within (h := 0) (by decide)
  obtain ⟨f0, ar⟩ := storeSpaceAt loaded ready (i := ⟨41, by decide⟩) (dst := .r8) (src := .r9)
    (disp := 0) (n := 3) rfl pc inSpace
  rw [target, val] at f0 ar
  have apc : a.rip = addr l.actualEntry 149 := offsetPC pc rfl
  have f1 : Fragment l a [observe (row ⟨42, by decide⟩) a] [] b := by
    have f := moveBody loaded ar (i := ⟨42, by decide⟩) (dst := .rdi) (src := .r12) (n := 3) rfl apc
    change Fragment l a [_] [] (move a .rdi s.regs.r12 3) at f
    rwa [head.space] at f
  have bpc : b.rip = addr l.actualEntry 152 := offsetPC apc rfl
  have br : BodyReady g b := ar.transport rfl rfl rfl
  obtain ⟨f2, cr⟩ := storeFrameAt loaded br (i := ⟨43, by decide⟩) (disp := 24) (src := .rdx) (n := 5)
    rfl (by decide) rfl bpc
  have cpc : c.rip = addr l.actualEntry 157 := offsetPC bpc rfl
  have p : c.regs.rsp + 24#64 = addr (frame g.machine) 32 := by
    rw [show c.regs.rsp = bodyStack g from cr.stack, bodyStack]
    exact address_add _ _ _
  have f3 : Fragment l c [observe (row ⟨44, by decide⟩) c] [] t := by
    have f := leaBody loaded cr (i := ⟨44, by decide⟩) (dst := .rsi) (src := .rsp) (d := 24) (n := 5) rfl cpc
    change Fragment l c [_] [] (move c .rsi (c.regs.rsp + 24#64) 5) at f
    rwa [p] at f
  exact ⟨_, ((f0.append f1).append f2).append f3, cr.transport rfl rfl rfl, offsetPC cpc rfl, rfl, rfl, wordOn _ _ _, rfl⟩

def removeLinked (g : Guest) {os : OS} (l : Load os.profile) (i : Nat) (s : Cpu) : Cpu :=
  callEntered (bridgeArguments g i (lowerBridgeCheck l g i s)) (Linked.removeEntry l)

theorem performBridge {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {i : Nat} {s : Cpu} (head : ScanExit l g (i, 116) s) (within : i < 12)
    (ready : BodyReady g (lowerBridgeCheck l g i s))
    (pc : (lowerBridgeCheck l g i s).rip = addr l.actualEntry 146) :
    let q := lowerBridgeCheck l g i s
    let c := removeLinked g l i s
    ∃ es cs t, Fragment l q es cs t ∧ BodyReady g t ∧ t.rip = addr l.actualEntry 231 ∧
      t.mem = Quic.RangeRemove.X86_64.callMemory c ∧
      cs = callsAt l (row ⟨45, by decide⟩) (bridgeArguments g i q) c ∧
      c.regs.rdi = g.layout.space.base ∧ c.regs.rsi = addr (frame g.machine) 32 ∧
      Quic.RangeRemove.X86_64.index c = BitVec.ofNat 64 (i+1) ∧ es.length ≤ 152 ∧ cs.length = 1 := by
  let q := lowerBridgeCheck l g i s
  let a := bridgeArguments g i q
  let c := removeLinked g l i s
  obtain ⟨_, args, ar, aPC, aSpace, aIdx, idx, argLength⟩ := marshalBridge loaded head within ready pc
  obtain ⟨jump, working, saved, stack, link⟩ := linkedRemoveCall loaded aPC ar.live ar.working ar.saved ar.stack
  obtain ⟨u, helper, uPC, uStack, uLive, _, memory, uWorking, uSaved, _, helperBound⟩ :=
    Remove.run loaded (s := c) rfl ar.live working saved stack aSpace link
  have idxFrame : c.mem.readSize .q c.regs.rsi = a.mem.readSize .q a.regs.rsi := by
    change (a.mem.writeSize .q (a.regs.rsp - 8) _).readSize .q a.regs.rsi = _
    rw [aIdx, ar.stack, bodyStackBottom]
    exact wordOutside _ _ _ _ (by
      simpa only [zeroAddress] using frameWordsApart loaded (a := 32) (b := 0) (by decide) (by decide) (by decide))
  have target : addr u.rip 2 + (62 : Word) = addr l.actualEntry 231 := directPC uPC rfl
  obtain ⟨cont, vr⟩ := jumpTo loaded ⟨uLive, uWorking, uSaved, uStack⟩
    (i := ⟨46, by decide⟩) (d := 62) (n := 2) rfl uPC target (by decide)
  have ran := ((args.append jump).append helper).append cont
  rw [List.nil_append, List.append_nil, List.append_nil] at ran
  refine ⟨_, _, _, ran, vr, rfl, memory, rfl, aSpace, aIdx, idxFrame.trans idx, ?_, rfl⟩
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, argLength]
  omega

theorem raiseEndpoint {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {i : Nat} {s : Cpu} (head : ScanExit l g (i, 185) s) (within : i < 12) :
    ∃ es t, Fragment l s es [] t ∧ BodyReady g t ∧ t.rip = addr l.actualEntry 231 ∧
      t.mem = s.mem.writeSize .q (addr (slot g i) 8) (machinePacket g) ∧ es.length = 2 := by
  have range := (head.active (by change 185 ≠ 198; exact of_decide_eq_true rfl)).1
  have target : s.regs.get .r8 + (8 : Word) = addr (slot g i) 8 := by
    change addr s.regs.r8 8 = _
    rw [range]
  have value : s.regs.get .r13 = machinePacket g := head.packet
  obtain ⟨write, wr⟩ := storeSpaceAt loaded head.ready (i := ⟨52, by decide⟩) (dst := .r8) (src := .r13)
    (disp := 8) (n := 4) rfl head.pc (target.symm ▸ slotFits loaded within (h := 8) (by decide))
  rw [target, value] at write wr
  let u := storeWord s (addr (slot g i) 8) (machinePacket g) 4
  have upc : u.rip = addr l.actualEntry 189 := offsetPC head.pc rfl
  obtain ⟨cont, vr⟩ := jumpTo loaded wr (i := ⟨53, by decide⟩) (d := 40) (n := 2) rfl upc
    (directPC upc rfl) (by decide : 231 < Linked.recvX86.bytes.length)
  exact ⟨_, _, write.append cont, vr, rfl, rfl, rfl⟩

end Quic.RecvPN.X86_64
