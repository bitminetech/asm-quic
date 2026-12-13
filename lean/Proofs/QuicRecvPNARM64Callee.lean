import Proofs.QuicRecvPNARM64CallWords

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

private theorem resultCount (os : OS) (s : Guest) :
    (view (model os) s).count = (machineCount s).toNat :=
  (readCountBytes s).symm

private theorem alignedFrameSlot {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) (o : Nat) (aligned : o % 8 = 0) (bounds : o + 8 ≤ 112) :
    (addr (localStack os.profile s.machine.sp).base o).toNat % 8 = 0 ∧
      Fits (localStack os.profile s.machine.sp) (addr (localStack os.profile s.machine.sp).base o) 8 := by
  let frame := localStack os.profile s.machine.sp
  have stackValid := loaded.geom.valid (stackRegion os.profile s.machine.sp) (by simp)
  have localValid : frame.Valid := by
    change (stackRegion os.profile s.machine.sp).base.toNat + privateStackSize os.profile ≤ 2^64
    have h : (stackRegion os.profile s.machine.sp).base.toNat + (privateStackSize os.profile +
        os.profile.stack) ≤ 2^64 := stackValid
    omega
  have bl : o + 8 ≤ frame.size := by
    change o + 8 ≤ privateStackSize os.profile
    rw [frameBytes]
    exact bounds
  have natAddr := addrNat (r := frame) (i := o) localValid (by omega)
  have start := frameAligned loaded
  have multiple : frame.base.toNat % 8 = 0 := by
    change frame.base.toNat % 16 = 0 at start
    omega
  refine ⟨?_, fitsAt localValid (by decide) bl⟩
  change (addr frame.base o).toNat % 8 = 0
  rw [natAddr, Nat.add_mod, multiple, aligned]

private theorem profileCallShape (os : OS) :
    os.profile.callLength = 4 ∧ x86Profile os.profile = false := by
  cases os <;> exact ⟨rfl, rfl⟩

theorem insertCallReady {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    {q a : State} (args : InsertArguments l s q a)
    (countWord : q.mem.read64 (s.layout.space.base + 72) = machineCount s)
    (packetWord : w q 22 = machinePacket s) (legal : (machineCount s).toNat ≤ 12)
    (index : (w q 13).toNat ≤ (machineCount s).toNat) :
    ∀ c ∈ callsAt l (.bl 68) a (branchLink a (Linked.insertEntry l)),
      CallReady l s.layout s.machine.sp (view (model os) s) c := by
  let link := branchLink a (Linked.insertEntry l)
  let fp := (localStack os.profile s.machine.sp).base
  have words := insertMarshalledWords loaded args.space args.index args.packet args.memory
  rcases words with ⟨count, slot, packet⟩
  change link.mem.read64 (w link 0 + 72) = _ at count
  change link.mem.read64 (w link 1) = _ at slot
  change link.mem.read64 (w link 2) = _ at packet
  have offset : Linked.insertOffset os.profile = 220 := by cases os <;> rfl
  have actualCall : a.pc = Linked.insertCall l :=
    args.callPC.trans (by rw [Linked.insertCallAt l loaded.identity, offset])
  have returnAt : link.readReg64 .lr = addr (Linked.insertCall l) os.profile.callLength := by
    change a.pc + 4#64 = _
    rw [actualCall, (profileCallShape os).1]
    rfl
  have temp : link.sp = fp := args.stack
  have iArg : w link 1 = addr fp 96 := args.index
  have pArg : w link 2 = addr fp 104 := args.packet
  have sArg : w link 0 = s.layout.space.base := args.space
  have packetPublic : (view (model os) s).pn = (machinePacket s).toNat := (readPacketBytes s).symm
  have iFit := alignedFrameSlot loaded 96 (by decide) (by decide)
  have pFit := alignedFrameSlot loaded 104 (by decide) (by decide)
  intro c member
  simp only [callsAt] at member
  change c ∈ [⟨if Linked.insertEntry l == Linked.insertEntry l then .insert else .remove,
    Linked.insertEntry l, a.pc, link.readReg64 .lr, link.sp, w link 0, w link 1,
    (if Linked.insertEntry l == Linked.insertEntry l then w link 2 else 0),
    (link.mem.read64 (addr (w link 0) countOffset)).toNat, (link.mem.read64 (w link 1)).toNat,
    (if Linked.insertEntry l == Linked.insertEntry l then (link.mem.read64 (if Linked.insertEntry l == Linked.insertEntry l then w link 2 else 0)).toNat else 0)⟩] at member
  simp only [BEq.rfl, if_true, List.mem_singleton] at member
  subst c
  rw [iArg] at slot
  rw [pArg, packetWord] at packet
  rw [sArg, countWord] at count
  simp only [CallReady, resultCount, packetPublic, temp, iArg, pArg, sArg, actualCall, returnAt,
    (profileCallShape os).2, countOffset, addr]
  change link.mem.read64 (s.layout.space.base + 72#64) = _ at count
  change link.mem.read64 (fp + 96#64) = _ at slot
  change link.mem.read64 (fp + 104#64) = _ at packet
  rw [count, slot, packet]
  exact ⟨trivial, rfl, legal, frameAligned loaded, iFit.1, iFit.2, trivial,
    trivial, trivial, index, pFit.1, pFit.2, rfl⟩

theorem removeCallReady {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    {q a : State} (args : RemoveArguments l s q a)
    (countWord : q.mem.read64 (s.layout.space.base + 72) = machineCount s)
    (legal : (machineCount s).toNat ≤ 12)
    (index : (w q 13).toNat < (machineCount s).toNat) :
    ∀ c ∈ callsAt l (.bl 264) a (branchLink a (Linked.removeEntry l)),
      CallReady l s.layout s.machine.sp (view (model os) s) c := by
  let link := branchLink a (Linked.removeEntry l)
  let fp := (localStack os.profile s.machine.sp).base
  obtain ⟨count, slot⟩ := removeMarshalledWords loaded args.space args.index args.memory
  change link.mem.read64 (w link 0 + 72) = _ at count
  change link.mem.read64 (w link 1) = _ at slot
  have offset : Linked.removeOffset os.profile = 152 := by cases os <;> rfl
  have actualCall : a.pc = Linked.removeCall l :=
    args.callPC.trans (by rw [Linked.removeCallAt l loaded.identity, offset])
  have returnAt : link.readReg64 .lr = addr (Linked.removeCall l) os.profile.callLength := by
    change a.pc + 4#64 = _
    rw [actualCall, (profileCallShape os).1]
    rfl
  have temp : link.sp = fp := args.stack
  have iArg : w link 1 = addr fp 96 := args.index
  have sArg : w link 0 = s.layout.space.base := args.space
  have iFit := alignedFrameSlot loaded 96 (by decide) (by decide)
  have target : Linked.removeEntry l ≠ Linked.insertEntry l := by
    unfold Linked.removeEntry Linked.insertEntry
    intro equal
    have same := congrArg (· - l.slide) equal
    simp only [BitVec.add_sub_cancel] at same
    exact (show (Linked.binding os.profile).removeEntry ≠ (Linked.binding os.profile).insertEntry from
      by cases os <;> decide) same
  have unequal : (Linked.removeEntry l == Linked.insertEntry l) = false := beq_eq_false_iff_ne.mpr target
  intro c member
  simp only [callsAt] at member
  change c ∈ [⟨if Linked.removeEntry l == Linked.insertEntry l then .insert else .remove,
    Linked.removeEntry l, a.pc, link.readReg64 .lr, link.sp, w link 0, w link 1,
    (if Linked.removeEntry l == Linked.insertEntry l then w link 2 else 0),
    (link.mem.read64 (addr (w link 0) countOffset)).toNat, (link.mem.read64 (w link 1)).toNat,
    (if Linked.removeEntry l == Linked.insertEntry l then (link.mem.read64 (if Linked.removeEntry l == Linked.insertEntry l then w link 2 else 0)).toNat else 0)⟩] at member
  simp only [unequal, Bool.false_eq_true, if_false, List.mem_singleton] at member
  subst c
  rw [iArg] at slot
  rw [sArg, countWord] at count
  simp only [CallReady, resultCount, temp, iArg, sArg, actualCall, returnAt,
    (profileCallShape os).2, countOffset, addr]
  change link.mem.read64 (s.layout.space.base + 72#64) = _ at count
  change link.mem.read64 (fp + 96#64) = _ at slot
  rw [count, slot]
  exact ⟨trivial, rfl, legal, frameAligned loaded, iFit.1, iFit.2, trivial, trivial, trivial, index⟩

end Quic.RecvPN.ARM64
