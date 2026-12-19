import Proofs.QuicTPWriteRISCV64Publish

noncomputable section
namespace Quic.TPWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Baseline (Region)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.TPInt.RISCV64.RegisteredTarget (body width writer)
open EthLib.Networking.Quic (Varint)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : Varint}

open Quic.TPInt.RISCV64

theorem Loaded.contEven (e : Loaded l a) (k : Fin 6) :
    Sail.BitVec.access (continuation (a.calls k)) 0 = 0#1 := by
  rw [continuation,(a.calls k).callIdentity,(a.calls k).elfFixed (by simp),(e.link k).2.1]
  have check : ∀ k : Fin 6,
      Sail.BitVec.access ((callSite .linuxRV k).edge.site + 0 + BitVec.ofNat 64 4) 0 = 0#1 := by
    decide +kernel
  exact check k

structure RestoreReady (a : Invocation) (s t : RAMMachine) : Prop where
  frame : PlatformFrame a t
  sp : t.regs.get? .x2 = some (frameBase a.b)
  pc : t.regs.get? .PC = some (restorePC (a.b.child .integer) 0)
  spilled : Spilled a s t

theorem RestoreReady.loaded (r : RestoreReady a s t) (n : Nat) (hn : n ≤ 13) :
    let u := restoreState t (a.b.child .integer) (savedWords s) n
    PlatformFrame a u ∧ u.regs.get? .x2 = some (frameBase a.b) ∧
    u.regs.get? .PC = some (restorePC (a.b.child .integer) n) ∧ Spilled a s u := by
  induction n with
  | zero => exact ⟨r.frame,r.sp,r.pc,r.spilled⟩
  | succ n ih =>
    obtain ⟨f,sp,_,mem⟩ := ih (by omega)
    have ok : ∀ i : Fin 13, restoreRegister i ∈
        [.x1,.x2,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27] ∧
        Register.x2 ≠ restoreRegister i := by decide +kernel
    have good := ok ⟨n,hn⟩
    simp only [restoreState,dif_pos (show n < 13 from hn)]
    refine ⟨((f.next _).change _ _ (.inr good.1)).pc _,?_,read_put _ _ _,mem⟩
    rw [read_put_other _ _ _ _ (by decide : Register.x2 ≠ .PC),restoreWord,
      read_put_other _ _ _ _ good.2,restoreBefore,read_put_other _ _ _ _ (by decide)]
    exact sp

theorem PlatformFrame.restoreFetch (f : PlatformFrame a t) (e : Loaded l a) (z : Environment a)
    {n : Nat} (hn : n ≤ 14) (pc : t.regs.get? .PC = some (restorePC (a.b.child .integer) n)) :
    RestoreFetch t (a.b.child .integer) n := by
  have fit : restoreOffset n < 368 := by unfold restoreOffset; omega
  have al : restoreOffset n % 2 = 0 := by unfold restoreOffset; omega
  obtain ⟨_,_,_,_,zc,la⟩ := e.live _ f
  exact ⟨pc,z.even al,zc,la,z.fetch f fit al⟩

theorem RestoreReady.restore (r : RestoreReady a s t) (e : Loaded l a) (z : Environment a)
    (h : Prepared a k key v s) :
    RestoreEntry t (a.b.child .integer) (frameBase a.b) (continuation (a.calls k)) (savedWords s) := by
  let b := a.b.child .integer
  let u := restoreState t b (savedWords s)
  obtain ⟨f,_,pc,_⟩ := r.loaded 13 (by decide)
  have endFrame : PlatformFrame a (restoredStack (u 13) b (frameBase a.b)) :=
    ((f.next _).change .x2 _ (by simp [platformReg])).pc _
  refine ⟨r.sp,h.savedLink,e.contEven k,?_,?_,f.restoreFetch e z (by decide) pc,
    endFrame.restoreFetch e z (by decide) (read_put _ _ _),(e.live _ (endFrame.next _)).2.2.2.2.1,
    (e.live _ (endFrame.next _)).2.2.2.2.2⟩
  · intro i
    obtain ⟨g,_,atPc,_⟩ := r.loaded i.val (by omega)
    exact g.restoreFetch e z (by omega) atPc
  · intro i
    obtain ⟨g,sp,_,mem⟩ := r.loaded i.val (by omega)
    let q := restoreBefore (u i.val) b i.val
    have src : q.regs.get? .x2 = some (frameBase a.b) :=
      (read_put_other _ _ _ _ (by decide : Register.x2 ≠ .nextPC)).trans sp
    have slotAt := e.localSlot (j := 8 * i.val) (by omega) (by omega)
    refine slotAt.load e (g.next _) (xregRead q 2 (by simp [ValidReg]) _ src)
      (off := BitVec.ofNat 64 (8 * i.val)) rfl ?_
    refine TPInt.RISCV64.mappedWord (mapping a q) (temp a.b (8 * i.val)) (savedWords s i.val) ?_
    intro j hj
    change (q.mem[(a.physical (temp a.b (8 * i.val) + BitVec.ofNat 64 j)).toNat]?).getD 0 = _
    rw [← temp_step]
    exact congrArg (fun x : Option (BitVec 8) => x.getD 0) (mem _ i.isLt j hj)

end Quic.TPWrite.RISCV64
