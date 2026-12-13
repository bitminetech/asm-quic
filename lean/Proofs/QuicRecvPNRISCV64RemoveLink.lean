import Proofs.QuicRecvPNRISCV64RemoveSetup

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 200000

structure RemoveEntry (l : Load .linuxRV) (g : Guest) (i : Nat) (s : RAMMachine) : Prop where
  site : AtSite l g .remove 0 s
  link : x1.has s (addr l.actualEntry 126)
  stack : x2.has s (frameBase g)
  seen : x24.has s g.layout.seen.base
  saved : ∀ j < 13, wordSaved g s j
  space : x10.has s g.layout.space.base
  index : x11.has s (frameSlot g 112)
  indexWord : liveWord g s (frameSlot g 112) = BitVec.ofNat 64 i
  countWord : liveWord g s (addr g.layout.space.base countOffset) = machineCount g

def removeCall (l : Load .linuxRV) (g : Guest) (i : Nat) : Call :=
  ⟨.remove, Linked.removeEntry l, addr l.actualEntry 122, addr l.actualEntry 126, frameBase g,
    g.layout.space.base,frameSlot g 112,0,(machineCount g).toNat,i,0⟩

theorem enterRemove {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} {s : RAMMachine} (head : RemoveCallHead l g i s) (bound : i ≤ 12) :
    ∃ t, Fragment l g s [event (addr l.actualEntry 122) 4] [removeCall l g i] t ∧ RemoveEntry l g i t ∧ bytesAt g t = bytesAt g s := by
  let pc := addr l.actualEntry 122
  let target := Linked.removeEntry l
  let t := afterLinked s pc target 4
  have siteEq : addr (Image.base l .remove) 0 = target := by simp [target, Image.base, addr]
  have aligned := siteAligned loaded .remove 0 (by decide)
  rw [siteEq] at aligned
  have targetEq : pc + sign_extend (m := 64) (198 : BitVec 21) = target := by
    rw [show target = _ from (helperEntryOffsets loaded).2]
    exact immediateJump l.actualEntry 122 320 198 (by decide)
  have step := linkedAt (width := 4) loaded head.ready.site 198 target targetEq aligned (by decide) rfl
  have site := afterLinkedSite (callee := .remove) (dst := 0) (width := 4) head.ready.site
  rw [siteEq] at site
  have ownSite : AtSite l g .remove 0 t := site
  have link : x1.has t (addr l.actualEntry 126) := by
    rw [show addr l.actualEntry 126 = addr pc 4 from (addrPlus l.actualEntry 122 4).symm]
    exact afterLinkedReturn
  have sp : x2.has t (frameBase g) := afterLinkedOther _ (by decide) (by decide) (by decide) head.ready.stack
  have seen : x24.has t g.layout.seen.base := afterLinkedOther _ (by decide) (by decide) (by decide) head.ready.seen
  have space : x10.has t g.layout.space.base := afterLinkedOther _ (by decide) (by decide) (by decide) head.space
  have index : x11.has t (frameSlot g 112) := afterLinkedOther _ (by decide) (by decide) (by decide) head.index
  have count : liveWord g t (addr g.layout.space.base countOffset) = machineCount g := head.countWord
  have indexRead : liveWord g t (frameSlot g 112) = BitVec.ofNat 64 i := head.indexWord
  have idxNat : (BitVec.ofNat 64 i).toNat = i := by simp [Nat.mod_eq_of_lt (show i < 2^64 by omega)]
  have nsp : t.regs.get? .x2 = some (frameBase g) := sp
  have nlink : t.regs.get? .x1 = some (addr l.actualEntry 126) := link
  have nspace : t.regs.get? .x10 = some g.layout.space.base := space
  have nidx : t.regs.get? .x11 = some (frameSlot g 112) := index
  have ntarget : t.regs.get? .PC = some target := read_put _ _ _
  have distinct : (Linked.removeEntry l == Linked.insertEntry l) = false := by
    rw [beq_eq_false_iff_ne, (helperEntryOffsets loaded).1, (helperEntryOffsets loaded).2]
    unfold addr
    bv_omega
  have witnessed : callsAt l g (.JAL (198,.Regidx 1)) (event pc 4) t = [removeCall l g i] := by
    simp only [callsAt, ntarget, nspace, nidx, nsp, nlink, Option.getD_some, target, distinct,
      removeCall, count, indexRead, idxNat]
    rfl
  change Fragment l g s [event pc 4] (callsAt l g (.JAL (198,.Regidx 1)) (event pc 4) t) t at step
  rw [witnessed] at step
  exact ⟨t, step, ⟨ownSite,link,sp,seen,head.ready.saved,space,index,indexRead,count⟩,rfl⟩

end Quic.RecvPN.RISCV64
