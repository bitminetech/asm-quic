import Proofs.QuicTPWriteRISCV64Save
import Proofs.QuicCloseTimerRISCV64Call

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
open Quic.CloseTimer.RISCV64 (mappedCongr)
open Quic.HeapAlloc.Registered (offset_in inside_offset)
open Quic.StreamFree.Registered (submem subvalid)

def setupData (b : Buffers) (key v : Varint) : SetupData where
  id := BitVec.ofNat 64 key.val
  value := BitVec.ofNat 64 v.val
  capacity := 17
  output := field .linuxRV b 32
  valuePointer := field .linuxRV b 8
  frame := frameBase b

theorem LocalWord.access {p : Address} (w : LocalWord a.b p) (e : Loaded l a)
    (f : PlatformFrame a s) : OrdinaryRead (mapping a s) s p 8 (.Load .Data) := by
  obtain ⟨tr,rd,_⟩ := e.reads s f _ _ w.read
  exact ⟨⟨_,tr,rd⟩⟩

theorem LocalWord.load {addr base off value : Address} {rn : regidx}
    (w : LocalWord a.b addr) (e : Loaded l a) (f : PlatformFrame a s)
    (src : (rX_bits rn).run s = .ok base s)
    (ptr : base + off = addr)
    (contents : arguments a s addr = value) :
    (vmem_read rn off 8 (.Load .Data) false false false).run s = .ok (.Ok value) s := by
  subst addr
  obtain ⟨status,mode,sr,mp,tm⟩ := e.translation s f.regs
  have unmasked := (e.reads _ f _ _ w.read).2.2.1
  have user := (e.live s f).2.2.2.1
  rw [← contents]
  exact registerWordRead rn src unmasked status mode sr mp user tm (w.access e f) w.aligned

theorem arguments_mem {p : Address} (same : t.mem = s.mem) :
    arguments a t p = arguments a s p := by
  apply mappedCongr
  intro i hi
  simp only [mapping,mappedRead,same]

theorem Loaded.slotIn (e : Loaded l a) {j i : Nat} (hj : j+8 ≤ 192) (hi : i < 8) :
    (childStack .linuxRV a.b).Contains (temp a.b j + BitVec.ofNat 64 i) := by
  have valid := subvalid e.geometry.scratch e.geometry.stackLoan
  have loc := inside_offset valid (d := j) (w := 8) hj (by decide)
  rw [temp,frameBase,← e.geometry.stackLayout.1]
  exact offset_in valid loc hi

theorem Prepared.afterSaveRead (h : Prepared a k key v s) (e : Loaded l a) (z : Environment a)
    {d : Nat} (fit : d+8 ≤ 64) (al : d % 8 = 0) :
    arguments a (savedState a s 13) (field .linuxRV a.b d) =
      arguments a s (field .linuxRV a.b d) := by
  have preserved := (save_chain_equal _ _ _ _ _ (h.prologue e z)).2.2.2
  have apart := e.geometry.loanAway fit (by decide) al
  have good := (e.localField fit al).valid e
  apply mappedCongr
  intro i hi
  change ((savedState a s 13).mem[(a.physical (field .linuxRV a.b d + BitVec.ofNat 64 i)).toNat]?).getD 0 =
    (s.mem[(a.physical (field .linuxRV a.b d + BitVec.ofNat 64 i)).toNat]?).getD 0
  apply congrArg (fun x : Option (BitVec 8) => x.getD 0)
  apply preserved
  intro j hj m hm same
  have localAt := e.localSlot (j := 8*j) (by omega) (by omega)
  have alias : a.physical (temp a.b (8*j) + BitVec.ofNat 64 m) =
      a.physical (field .linuxRV a.b d + BitVec.ofNat 64 i) := by
    rw [e.writeLinear _ _ localAt.write _ hm]
    exact BitVec.eq_of_toNat_eq same.symm
  have clash := e.writeInjective _ _ _ localAt.write m hm alias
  apply apart _ (e.slotIn (j := 8*j) (by omega) hm)
  rw [clash]
  exact offset_in good ⟨Nat.le_refl _,Nat.le_refl _⟩ hi

end Quic.TPWrite.RISCV64
