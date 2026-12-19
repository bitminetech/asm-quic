import Proofs.QuicTPWriteRISCV64CopyLoans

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
variable {j : Fin 4} {c : CopyMaterial}

structure CopyStart (a : Invocation) (j : Fin 4) (c : CopyMaterial) (s : RAMMachine) : Prop where
  frame : PlatformFrame a s
  pc : s.regs.get? .PC = some (selectPC (a.b.child .integer) j 0)
  dst : s.regs.get? .x10 = some c.pointers.dst
  src : s.regs.get? .x11 = some c.pointers.src
  count : s.regs.get? .x12 = some (BitVec.ofNat 64 c.wire.length)
  live : Holds a c s

theorem PlatformFrame.select (f : PlatformFrame a s) (b : Address) (j : Fin 4)
    (p : CopyPointers) (n : Nat) : PlatformFrame a (selectState s b j p n) := by
  let u := selectState s b j p
  have f1 : PlatformFrame a (u 1) :=
    ((f.next _).change .x13 _ (by simp [platformReg,volatileReg,ScratchRegister])).pc _
  have f2 : PlatformFrame a (u 2) :=
    ((f1.next _).change .x13 _ (by simp [platformReg,volatileReg,ScratchRegister])).pc _
  have f3 : PlatformFrame a (u 3) := by
    by_cases eq : copyMask p = 0
    · simp only [u,selectState,if_pos eq]
      exact (f2.next _).pc _
    · simp only [u,selectState,if_neg eq]
      exact ((f2.next _).next _).pc _
  have f4 : PlatformFrame a (u 4) :=
    ((f3.next _).change .x14 _ (by simp [platformReg,volatileReg,ScratchRegister])).pc _
  match n with
  | 0 => exact f
  | 1 => exact f1
  | 2 => exact f2
  | 3 => exact f3
  | n+4 => exact f4

theorem CopyStart.selector (h : CopyStart a j c s) (e : Loaded l a) (z : Environment a) :
    CopySelectEntry s (a.b.child .integer) j c.pointers := by
  have f := h.frame.select (a.b.child .integer) j c.pointers
  refine ⟨h.pc,h.dst,h.src,z.even (byteSites j 0).2,(e.live _ ((f 2).next _)).2.2.2.2.1,?_⟩
  intro i _
  have ok : ∀ k i : Fin 4, selectOffset k i.val < 368 ∧ selectOffset k i.val % 2 = 0 := by
    decide +kernel
  obtain ⟨_,_,_,_,enabled,land⟩ := e.live _ (f i.val)
  exact ⟨z.even (ok j i).2,enabled,land,z.fetch (f i.val) (ok j i).1 (ok j i).2⟩

def selected (a : Invocation) (j : Fin 4) (c : CopyMaterial) (s : RAMMachine) :=
  copySelected s (a.b.child .integer) j c

theorem addrZero (x : Address) : x + BitVec.ofNat 64 0 = x := BitVec.add_zero _

theorem CopyStart.ready (h : CopyStart a j c s) (e : Loaded l a) (z : Environment a) :
    let u := selected a j c s
    (copyMask c.pointers = 0 → WordProgress a j (copyWordData c) (keepSource a c) u 0 u) ∧
    (copyMask c.pointers ≠ 0 → ByteProgress a j (copyByteData c) (keepSource a c) u 0 u) ∧
    Holds a c u := by
  let u := selected a j c s
  have frame : PlatformFrame a u := h.frame.select _ _ _ _
  obtain ⟨_,pc,limit,regs,memory⟩ := copy_select_equal _ _ _ _ (h.selector e z)
  change u.regs.get? .PC = some (if copyMask c.pointers = 0 then wordPC (a.b.child .integer) j 0 else bytePC (a.b.child .integer) j 0) at pc
  have dst := (regs .x10 (by decide) (by decide) (by decide) (by decide)).trans h.dst
  have src := (regs .x11 (by decide) (by decide) (by decide) (by decide)).trans h.src
  have count := (regs .x12 (by decide) (by decide) (by decide) (by decide)).trans h.count
  refine ⟨?_,?_,?_⟩
  · intro al
    rw [if_pos al] at pc
    refine ⟨frame,pc,?_,?_,?_,limit al,fun _ _ => rfl⟩
    · simpa only [copyWordData,Nat.mul_zero,addrZero] using dst
    · simpa only [copyWordData,Nat.mul_zero,addrZero] using src
    · have eq := Nat.add_sub_of_le (copyBound c)
      simp only [copyWordData,List.length_map,List.length_range,Nat.sub_zero,eq]
      exact count
  · intro al
    rw [if_neg al] at pc
    refine ⟨frame,pc,?_,?_,?_,fun _ _ => rfl⟩ <;>
      simp only [copyByteData,copyWords,if_neg al,Nat.mul_zero,addrZero,
        List.drop_zero,Nat.sub_zero] <;> assumption
  · intro n hn
    change u.mem[_]? = _
    have eq : u.mem = s.mem := memory
    rw [eq];exact h.live n hn

end Quic.TPWrite.RISCV64
