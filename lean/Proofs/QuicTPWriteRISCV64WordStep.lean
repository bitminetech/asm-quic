import Proofs.QuicTPWriteRISCV64Result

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

variable {j : Fin 4} {q : WordCopyData}

structure WordReady (a : Invocation) (j : Fin 4) (s : RAMMachine) (q : WordCopyData) : Prop where
  frame : PlatformFrame a s
  pc : s.regs.get? .PC = some (wordPC (a.b.child .integer) j 0)
  dst : s.regs.get? .x10 = some q.dst
  src : s.regs.get? .x11 = some q.src
  count : s.regs.get? .x12 = some q.count
  limit : s.regs.get? .x14 = some 8
  enough : 8 ≤ q.count.toNat
  read : LocalWord a.b q.src
  write : LocalWord a.b q.dst
  physical : q.physical = a.physical q.dst
  contents : arguments a s q.src = q.word

theorem WordReady.states (h : WordReady a j s q) (e : Loaded l a) (i : Nat) :
    PlatformFrame a (wordState s (a.b.child .integer) j q i) := by
  let u := wordState s (a.b.child .integer) j q
  have f1 : PlatformFrame a (u 1) := (h.frame.next _).pc _
  have f2 : PlatformFrame a (u 2) :=
    ((f1.next _).change .x15 _ (by simp [platformReg,volatileReg,ScratchRegister])).pc _
  have f3 : PlatformFrame a (u 3) := by
    change PlatformFrame a (put (patchWord (wordBefore (u 2) (a.b.child .integer) j 2)
      q.physical q.word) .PC _)
    rw [h.physical]
    exact ((f2.next _).word e h.write _).pc _
  have f4 : PlatformFrame a (u 4) :=
    ((f3.next _).change .x10 _ (by simp [platformReg,volatileReg,ScratchRegister])).pc _
  have f5 : PlatformFrame a (u 5) :=
    ((f4.next _).change .x11 _ (by simp [platformReg,volatileReg,ScratchRegister])).pc _
  have f6 : PlatformFrame a (u 6) :=
    ((f5.next _).change .x12 _ (by simp [platformReg,volatileReg,ScratchRegister])).pc _
  match i with
  | 0 => exact h.frame
  | 1 => exact f1
  | 2 => exact f2
  | 3 => exact f3
  | 4 => exact f4
  | 5 => exact f5
  | 6 => exact f6
  | k+7 => exact ((f6.next _).next _).pc _

theorem wordSites (j : Fin 4) (i : Fin 8) :
    wordOffset j i.val < 368 ∧ wordOffset j i.val % 2 = 0 := by
  revert j i
  decide +kernel

theorem WordReady.entryConditions (h : WordReady a j s q) (e : Loaded l a) (z : Environment a) :
    WordCopyEntry s (a.b.child .integer) j q := by
  refine ⟨h.pc,h.count,h.src,h.dst,h.limit,h.enough,h.write.aligned,?_,?_,z.even (wordSites j 0).2,
    (e.live _ ((h.states e 6).next _)).2.2.2.2.1,?_⟩
  · let u := wordBefore (wordState s (a.b.child .integer) j q 1) (a.b.child .integer) j 1
    have ptr : u.regs.get? .x11 = some q.src := by
      simp (disch := decide) only [u,wordState,wordBefore,wordFinish,read_put_other,h.src]
    have src := xregRead u 11 (by simp [ValidReg]) q.src ptr
    exact h.read.load e ((h.states e 1).next _) src (off := 0) (BitVec.add_zero _)
      ((arguments_mem (s := s) rfl).trans h.contents)
  · rw [h.physical]
    exact e.words _ ((h.states e 2).next _) _ h.write.write
  · intro i
    have good := wordSites j ⟨i.val,by omega⟩
    have f := h.states e i.val
    obtain ⟨_,_,_,_,enabled,land⟩ := e.live _ f
    exact ⟨z.even good.2,enabled,land,z.fetch f good.1 good.2⟩

theorem PlatformFrame.wordExit (f : PlatformFrame a s) (e : Loaded l a) (z : Environment a)
    (pc : s.regs.get? .PC = some (wordPC (a.b.child .integer) j 0))
    {count : Address} (h : s.regs.get? .x12 = some count) (limit : s.regs.get? .x14 = some 8) (short : count.toNat < 8) :
    WordExitEntry s (a.b.child .integer) j count :=
  ⟨pc,h,limit,short,z.even (wordSites j 0).2,z.even (wordSites j 7).2,
    (e.live _ f).2.2.2.2.1,(e.live _ f).2.2.2.2.2,(e.live _ (f.next _)).2.2.2.2.1,
    z.fetch f (wordSites j 0).1 (wordSites j 0).2⟩

end Quic.TPWrite.RISCV64
