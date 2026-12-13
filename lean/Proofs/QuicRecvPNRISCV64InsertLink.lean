import Proofs.QuicRecvPNRISCV64InsertSetup

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 200000

theorem afterLinkedOther (r : GPR) {s : RAMMachine} {v pc target : Address} {width : Nat}
    (notPC : r.reg ≠ .PC) (notNext : r.reg ≠ .nextPC) (notLink : r.reg ≠ .x1) (known : r.has s v) :
    r.has (afterLinked s pc target width) v := by
  unfold GPR.has afterLinked
  rw [read_put_other _ _ _ _ notPC, read_put_other _ _ _ _ notLink, read_put_other _ _ _ _ notNext]
  exact r.stageKnown known notNext

theorem afterLinkedReturn {s : RAMMachine} {pc target : Address} {width : Nat} :
    x1.has (afterLinked s pc target width) (addr pc width) :=
  (read_put_other _ _ _ _ (by decide : Register.x1 ≠ .PC)).trans (read_put _ _ _)

structure InsertEntry (l : Load .linuxRV) (g : Guest) (i : Nat) (s : RAMMachine) : Prop where
  site : AtSite l g .insert 0 s
  link : x1.has s (addr l.actualEntry 166)
  stack : x2.has s (frameBase g)
  seen : x24.has s g.layout.seen.base
  saved : ∀ j < 13, wordSaved g s j
  space : x10.has s g.layout.space.base
  index : x11.has s (frameSlot g 112)
  packet : x12.has s (frameSlot g 120)
  indexWord : liveWord g s (frameSlot g 112) = BitVec.ofNat 64 i
  packetWord : liveWord g s (frameSlot g 120) = machinePacket g
  outside : outsideFrame g s

def insertCall (l : Load .linuxRV) (g : Guest) (i : Nat) : Call :=
  ⟨.insert, Linked.insertEntry l, addr l.actualEntry 162, addr l.actualEntry 166, frameBase g,
    g.layout.space.base,frameSlot g 112,frameSlot g 120,(machineCount g).toNat,i,(machinePacket g).toNat⟩

theorem enterInsert {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} {s : RAMMachine} (head : InsertCallHead l g i s) (bound : i ≤ 12) :
    ∃ t, Fragment l g s [event (addr l.actualEntry 162) 4] [insertCall l g i] t ∧ InsertEntry l g i t := by
  let pc := addr l.actualEntry 162
  let target := Linked.insertEntry l
  let t := afterLinked s pc target 4
  have siteEq : addr (Image.base l .insert) 0 = target := by simp [target, Image.base, addr]
  have aligned := siteAligned loaded .insert 0 (by decide)
  rw [siteEq] at aligned
  have targetEq : pc + sign_extend (m := 64) (62 : BitVec 21) = target := by
    rw [show target = _ from (helperEntryOffsets loaded).1]
    exact immediateJump l.actualEntry 162 224 62 (by decide)
  have step := linkedAt (width := 4) loaded head.ready.site 62 target targetEq aligned (by decide) rfl
  have site := afterLinkedSite (callee := .insert) (dst := 0) (width := 4) head.ready.site
  rw [siteEq] at site
  have ownSite : AtSite l g .insert 0 t := site
  have link : x1.has t (addr l.actualEntry 166) := by
    rw [show addr l.actualEntry 166 = addr pc 4 from (addrPlus l.actualEntry 162 4).symm]
    exact afterLinkedReturn
  have sp : x2.has t (frameBase g) := afterLinkedOther _ (by decide) (by decide) (by decide) head.ready.stack
  have seen : x24.has t g.layout.seen.base := afterLinkedOther _ (by decide) (by decide) (by decide) head.ready.seen
  have space : x10.has t g.layout.space.base := afterLinkedOther _ (by decide) (by decide) (by decide) head.space
  have index : x11.has t (frameSlot g 112) := afterLinkedOther _ (by decide) (by decide) (by decide) head.index
  have packet : x12.has t (frameSlot g 120) := afterLinkedOther _ (by decide) (by decide) (by decide) head.packet
  have count : liveWord g t (addr g.layout.space.base countOffset) = machineCount g := by
    apply liveWordCongr
    intro j lane
    have fit := (spaceWord loaded 72 (by decide) (by decide)).2
    exact head.outside _ (outsideDataWord loaded (widenSpaceFits loaded fit) (by simp) j lane)
  have indexRead : liveWord g t (frameSlot g 112) = BitVec.ofNat 64 i := head.indexWord
  have packetRead : liveWord g t (frameSlot g 120) = machinePacket g := head.packetWord
  have idxNat : (BitVec.ofNat 64 i).toNat = i := by simp [Nat.mod_eq_of_lt (show i < 2^64 by omega)]
  have nsp : t.regs.get? .x2 = some (frameBase g) := sp
  have nlink : t.regs.get? .x1 = some (addr l.actualEntry 166) := link
  have nspace : t.regs.get? .x10 = some g.layout.space.base := space
  have nidx : t.regs.get? .x11 = some (frameSlot g 112) := index
  have npn : t.regs.get? .x12 = some (frameSlot g 120) := packet
  have ntarget : t.regs.get? .PC = some target := read_put _ _ _
  have witnessed : callsAt l g (.JAL (62,.Regidx 1)) (event pc 4) t = [insertCall l g i] := by
    simp only [callsAt, ntarget, nspace, nidx, npn, nsp, nlink, Option.getD_some, target, beq_self_eq_true,
      if_true, insertCall, count, indexRead, packetRead, idxNat]
    rfl
  change Fragment l g s [event pc 4] (callsAt l g (.JAL (62,.Regidx 1)) (event pc 4) t) t at step
  rw [witnessed] at step
  exact ⟨t, step, ⟨ownSite,link,sp,seen,head.ready.saved,space,index,packet,indexRead,packetRead,head.outside⟩⟩

end Quic.RecvPN.RISCV64
