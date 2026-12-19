import Proofs.QuicTPWriteRISCV64WriterReturn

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
variable {i : Fin 3}

theorem PlatformFrame.image (f : PlatformFrame a s) (e : Loaded l a) (z : Environment a)
    {off : Nat} (bound : off < 368) (even : off % 2 = 0)
    (pc : s.regs.get? .PC = some (linkedAddress (a.b.child .integer) off)) :
    PublishFetch s (a.b.child .integer) off :=
  ⟨pc,z.even even,(e.live _ f).2.2.2.2.1,(e.live _ f).2.2.2.2.2,z.fetch f bound even⟩

theorem PlatformFrame.stackLoad (f : PlatformFrame a s) (e : Loaded l a)
    (sp : s.regs.get? .x2 = some (frameBase a.b))
    {off : Nat} (fit : off + 8 ≤ 192) (al : off % 8 = 0) :
    StackLoad s (BitVec.ofNat 64 off) (a.physical (temp a.b off)) := by
  intro data known
  have loc := e.localSlot fit al
  refine loc.load e f (xregRead s 2 (by simp [ValidReg]) _ sp) rfl ?_
  unfold arguments
  apply TPInt.RISCV64.mappedWord
  intro j hj
  change (s.mem[(a.physical (temp a.b off + BitVec.ofNat 64 j)).toNat]?).getD 0 = _
  rw [e.writeLinear _ _ loc.write _ hj,known _ hj]
  rfl

def resultState (a : Invocation) (i : Fin 3) (s : RAMMachine) (d : WriterResultData) (n : Nat) :=
  writerResultState s (a.b.child .integer) i d n

theorem WriterReturn.result (h : WriterReturn a i s) (d : WriterResultData) (n : Nat) :
    PlatformFrame a (resultState a i s d n) := by
  have f1 : PlatformFrame a (resultState a i s d 1) := ((h.frame.next _).next _).pc _
  have f2 : PlatformFrame a (resultState a i s d 2) :=
    ((f1.next _).change .x10 _ (by simp [platformReg,volatileReg,ScratchRegister])).pc _
  have f3 : PlatformFrame a (resultState a i s d 3) :=
    ((f2.next _).change .x11 _ (by simp [platformReg,volatileReg,ScratchRegister])).pc _
  have f4 : PlatformFrame a (resultState a i s d 4) :=
    ((f3.next _).change .x12 _ (by simp [platformReg,volatileReg,ScratchRegister])).pc _
  match n with
  | 0 => exact h.frame
  | 1 => exact f1
  | 2 => exact f2
  | 3 => exact f3
  | n+4 => exact f4

theorem WriterReturn.ram (h : WriterReturn a i s) (e : Loaded l a) (z : Environment a)
    (d : WriterResultData) :
    ResultRAM s (a.b.child .integer) i d (a.physical (temp a.b 176)) (a.physical (temp a.b 160)) := by
  have offsets : ∀ i : Fin 3, ∀ j : Fin 4,
      writerResultOffset i j.val < 368 ∧ writerResultOffset i j.val % 2 = 0 := by decide +kernel
  refine ⟨z.even (offsets i 1).2,(e.live _ (h.frame.next _)).2.2.2.2.1,?_,?_,?_⟩
  · intro j
    apply (h.result d j.val).image e z (offsets i j).1 (offsets i j).2
    rcases j with ⟨n,hn⟩
    have hits : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hits with rfl|rfl|rfl|rfl
    · exact h.pc
    all_goals exact read_put _ _ _
  · apply ((h.result d 1).next _).stackLoad e _ (off := 176) (by decide) (by decide)
    simp (disch := decide) only [resultState,writerResultState,read_put_other,h.sp]
  · apply ((h.result d 3).next _).stackLoad e _ (off := 160) (by decide) (by decide)
    simp (disch := decide) only [resultState,writerResultState,writerResultBefore,read_put_other,h.sp]

end Quic.TPWrite.RISCV64
