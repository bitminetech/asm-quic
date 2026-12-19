import Proofs.QuicTPWriteRISCV64WidthResult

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

def operands (a : Invocation) (x dst : Address) : WriterSetupData where
  sp := frameBase a.b
  value := x
  cursor := dst
  valuePhysical := a.physical (temp a.b 144)
  capacityPhysical := a.physical (temp a.b 152)
  cursorPhysical := a.physical (temp a.b 176)

variable {i : Fin 3} {x dst : Address}

/-- Live registers and the width word at a writer stage. -/
structure StageStart (a : Invocation) (i : Fin 3) (s : RAMMachine) (x dst : Address) : Prop where
  frame : PlatformFrame a s
  pc : s.regs.get? .PC = some (bridgePC (a.b.child .integer) i)
  sp : s.regs.get? .x2 = some (frameBase a.b)
  first : i = 0 → s.regs.get? .x18 = some x
  start : i = 0 → dst = temp a.b 112
  length : i = 1 → arguments a s (temp a.b 136) = x
  value : i = 2 → s.regs.get? .x9 = some x
  cursor : i ≠ 0 → s.regs.get? .x10 = some dst

theorem AfterLength.start (h : AfterLength a s key v t) :
    StageStart a 0 t (smallWord key) (temp a.b 112) :=
  ⟨h.frame,h.pc,h.sp,fun _ => h.id,fun _ => rfl,by simp,by simp,by simp⟩

theorem PlatformFrame.first (h : PlatformFrame a s) (b v : Address) :
    PlatformFrame a (firstBridge s b v) :=
  ((h.next _).change .x11 _ (by simp [platformReg,volatileReg,ScratchRegister])).pc _

theorem PlatformFrame.bridge (h : PlatformFrame a s) (base : Address) (j : Fin 3)
    (q : WriterSetupData) : PlatformFrame a (bridgeFinish s base j q) := by
  unfold bridgeFinish
  dsimp only
  split
  · exact (((h.first _ _).next _).change .x10 _ (by simp [platformReg,volatileReg,ScratchRegister])).pc _
  · exact ((h.next _).change .x11 _ (by simp [platformReg,volatileReg,ScratchRegister])).pc _

theorem StageStart.bridge (h : StageStart a i s x dst) (e : Loaded l a) (z : Environment a) :
    WriterBridgeEntry s (a.b.child .integer) i (operands a x dst) := by
  obtain ⟨_,_,_,_,zca,land⟩ := e.live _ h.frame
  have ok : ∀ i : Fin 3, bridgeOffset i < 368 ∧ bridgeOffset i % 2 = 0 := by decide +kernel
  refine ⟨⟨h.pc,z.even (ok i).2,zca,land,z.fetch h.frame (ok i).1 (ok i).2⟩,h.sp,h.first,h.start,
    ?_,?_,h.value,h.cursor⟩
  · intro _
    have f := h.frame.first (a.b.child .integer) x
    obtain ⟨_,_,_,_,enabled,disabled⟩ := e.live _ f
    exact ⟨read_put _ _ _,z.even (off := 50) (by decide),enabled,disabled,
      z.fetch (off := 50) f (by decide) (by decide)⟩
  · intro isOne
    let q := put s .nextPC (writerPC (a.b.child .integer) i 0)
    have sp : q.regs.get? .x2 = some (frameBase a.b) :=
      (read_put_other _ _ _ _ (by decide : Register.x2 ≠ .nextPC)).trans h.sp
    exact (e.localSlot (j := 136) (by decide) (by decide)).load e (h.frame.next _)
      (xregRead q 2 (by simp [ValidReg]) _ sp) (off := 136) rfl
      ((arguments_mem (s := s) rfl).trans (h.length isOne))

def writing (a : Invocation) (s : RAMMachine) (i : Fin 3) (x dst : Address) (n : Nat) :=
  writerState s (a.b.child .integer) i (operands a x dst) n

theorem PlatformFrame.writingFrame (h : PlatformFrame a s) (e : Loaded l a) (i : Fin 3)
    (x dst : Address) (n : Nat) : PlatformFrame a (writing a s i x dst n) := by
  have f0 : PlatformFrame a (writing a s i x dst 0) := h
  have f1 : PlatformFrame a (writing a s i x dst 1) :=
    ((f0.next _).word e (e.localSlot (j := 144) (by decide) (by decide)) _).pc _
  have f2 : PlatformFrame a (writing a s i x dst 2) :=
    ((f1.next _).change .x12 _ (by simp [platformReg,volatileReg,ScratchRegister])).pc _
  have f3 : PlatformFrame a (writing a s i x dst 3) :=
    ((f2.next _).word e (e.localSlot (j := 152) (by decide) (by decide)) _).pc _
  have f4 : PlatformFrame a (writing a s i x dst 4) :=
    ((f3.next _).word e (e.localSlot (j := 176) (by decide) (by decide)) _).pc _
  have f5 : PlatformFrame a (writing a s i x dst 5) :=
    ((f4.next _).change .x10 _ (by simp [platformReg,volatileReg,ScratchRegister])).pc _
  have f6 : PlatformFrame a (writing a s i x dst 6) :=
    ((f5.next _).change .x11 _ (by simp [platformReg,volatileReg,ScratchRegister])).pc _
  have f7 : PlatformFrame a (writing a s i x dst 7) :=
    ((f6.next _).change .x12 _ (by simp [platformReg,volatileReg,ScratchRegister])).pc _
  match n with
  | 0 => exact f0
  | 1 => exact f1
  | 2 => exact f2
  | 3 => exact f3
  | 4 => exact f4
  | 5 => exact f5
  | 6 => exact f6
  | n+7 => exact f7

theorem PlatformFrame.writerSetup (h : PlatformFrame a s) (e : Loaded l a) (z : Environment a)
    (i : Fin 3) (x dst : Address) :
    SetupRAM s (a.b.child .integer) i (operands a x dst) := by
  have f := h.writingFrame e i x dst
  refine ⟨?_,e.words _ (h.next _) _ (e.localSlot (j := 144) (by decide) (by decide)).write,
    e.words _ ((f 2).next _) _ (e.localSlot (j := 152) (by decide) (by decide)).write,
    e.words _ ((f 3).next _) _ (e.localSlot (j := 176) (by decide) (by decide)).write,?_⟩
  · change (frameBase a.b).toNat % 8 = 0
    have := e.baseAlign
    omega
  · intro j
    have ok : ∀ i : Fin 3, ∀ j : Fin 7, writerOffset i + 2 * j.val < 368 ∧
        (writerOffset i + 2 * j.val) % 2 = 0 := by decide +kernel
    obtain ⟨_,_,_,_,enabled,disabled⟩ := e.live _ (f j.val)
    exact ⟨z.even (ok i j).2,enabled,disabled,z.fetch (f j.val) (ok i j).1 (ok i j).2⟩

end Quic.TPWrite.RISCV64
