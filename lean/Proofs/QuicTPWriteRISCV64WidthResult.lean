import Proofs.QuicTPWriteRISCV64Width
import Proofs.QuicTPIntRISCV64Width
import Proofs.QuicTPIntRISCV64Grants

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

def smallWord (v : Varint) : Address := BitVec.ofNat 64 v.val
theorem smallWord_valid (v : Varint) : (smallWord v).toNat < 2^62 := by
  have h := v.isLt
  simp only [smallWord,BitVec.toNat_ofNat]
  omega

def lengthWord (v : Varint) : Address :=
  WidthExpected.entryWidth (smallWord v) (smallWord_valid v)

structure AfterLength (a : Invocation) (s : RAMMachine) (key v : Varint) (t : RAMMachine) : Prop where
  frame : PlatformFrame a t
  pc : t.regs.get? .PC = some (bridgePC (a.b.child .integer) 0)
  sp : t.regs.get? .x2 = some (frameBase a.b)
  id : t.regs.get? .x18 = some (smallWord key)
  value : t.regs.get? .x9 = some (smallWord v)
  cap : t.regs.get? .x19 = some 17
  out : t.regs.get? .x20 = some (field .linuxRV a.b 32)
  mem : t.mem = (patchWord (savedState a s 13) (a.physical (temp a.b 136)) (lengthWord v)).mem

theorem Prepared.widthResult (h : Prepared a k key v s) (e : Loaded l a) (z : Environment a)
    {st mode} (grant : WidthGrant (savedState a s 13) (a.b.child .integer) (setupData a.b key v)
      (widthContext a (widthStart a s key v) st mode)) :
    AfterLength a s key v (widthReturn (widthContext a (widthStart a s key v) st mode)) := by
  let c := widthContext a (widthStart a s key v) st mode
  let setup := h.setup e z
  have place := admitWidth _ _ _ c grant setup (smallWord_valid v)
  obtain ⟨atPC,even,zca,land,staged,mapping,fetch⟩ :=
    (h.preparingFrame e 6).nestedFetch e z 0
  obtain ⟨t,pcs,_,_,run,_,_,_,_,_,_,pc,_,sp,id,val,cap,out,mem⟩ :=
    width_equal _ _ _ mapping setup atPC even zca land staged fetch c place
  have resumed : widthReturn c = t := by rw [widthReturn,run]
  change AfterLength a s key v (widthReturn c)
  rw [resumed]
  have ram : t.mem =
      (patchWord (savedState a s 13) (a.physical (temp a.b 136)) (lengthWord v)).mem := mem
  have dest (base : Address) : callResume base 0 = bridgePC base 0 := by
    change base + 44 + 4 = base + 48
    rw [BitVec.add_assoc];rfl
  rw [dest] at pc
  refine ⟨?_,pc,sp,id,val,cap,out,ram⟩
  have input : PlatformFrame a c.initial := (h.preparingFrame e 6).nested _ _
  have slot := e.localSlot (j := 136) (by decide) (by decide)
  have stored := (h.savedFrame e 13 (by decide)).word e slot (lengthWord v)
  have preserve := (Vlen.RISCV64.equal.callingConvention c place.entry t pcs run).2.2
  refine ⟨?_,?_,?_⟩
  · intro r hr
    refine (input.regs r hr).trans (preserve r ?_ ?_ ?_ ?_ ?_).symm
    all_goals intro eq; subst r; exact hr (by simp [platformReg,volatileReg,ScratchRegister])
  · intro i hi
    rw [ram]
    exact stored.ram _ hi
  · intro i live
    rw [ram]
    exact stored.retains i live

theorem LocalWord.written {ptr value : Address} (w : LocalWord a.b ptr) (e : Loaded l a)
    (m : t.mem = (patchWord s (a.physical ptr) value).mem) :
    arguments a t ptr = value := by
  unfold arguments
  apply TPInt.RISCV64.mappedWord
  intro j hj
  change (t.mem[(a.physical (ptr+BitVec.ofNat 64 j)).toNat]?).getD 0 = _
  rw [m,e.writeLinear _ _ w.write _ hj,patchWord_byte _ _ _ _ hj]
  rfl

theorem AfterLength.read (f : AfterLength a s key v t) (e : Loaded l a) :
    arguments a t (temp a.b 136) = lengthWord v :=
  (e.localSlot (j := 136) (by decide) (by decide)).written e f.mem

end Quic.TPWrite.RISCV64
