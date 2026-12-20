import Expected.QuicStreamOutRISCV64RemoveCall
import Proofs.QuicStreamOutRISCV64DeleteSetup

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {m : Bytes} {n : Nat}
open Quic.Put24.Contract (Profile)

open Quic.StreamFree.Registered (wordAt)

structure AtDelete (a : Invocation) (m : Bytes) (s : RAMMachine) : Prop where
  frame : CallFrame a s
  bank : Installed .linuxRV a.b m (bytes a s) (deleteSlots a)
  pc : s.regs.get? .PC = some (a.b.child .remove)
  sp : HasWord s 2 (childSP .linuxRV a.b)
  list : HasWord s 10 (listBase a.b)
  arg : HasWord s 11 (cell .linuxRV a.b 112)
  link : s.regs.get? .x1 = some (resume a.b .remove)

theorem enterDelete (e : Loaded l a) (z : RemoveImage a) (h : BeforeDelete l a m n s) :
    let t := callStep l.actualEntry (callOffset .remove) (a.b.child (Call.remove).kind) s
    Path engine .linuxRV a.b [callEvent a.b .remove] s t ∧ AtDelete a m t := by
  intro t
  have act := h.active
  obtain ⟨path,pc,f,ret⟩ := invokePath .remove e act.atSite
    (z.aligned)
  have sp : HasWord s 2 (childSP .linuxRV a.b) := by
    simpa [childSP,Profile.stack] using act.sp
  have target : t.regs.get? .PC = some (a.b.child .remove) :=
    pc.trans (congrArg some (rfl))
  exact ⟨path,f,h.bank,target,sp.callKeep (by decide),h.list.callKeep (by decide),h.arg.callKeep (by decide),ret⟩

theorem AtDelete.inputs (h : AtDelete a m s) :
    wordAt (bytes a s) (cell .linuxRV a.b 112) = 0 ∧
    wordAt (bytes a s) (cell .linuxRV a.b 112+8) = 4 := by
  have upper : cell .linuxRV a.b 112+8 = cell .linuxRV a.b 120 := by
    unfold cell; rw [BitVec.add_assoc]; rfl
  rw [upper]
  exact ⟨h.bank.value _ _ (List.mem_cons_of_mem _ List.mem_cons_self),
    h.bank.value _ _ List.mem_cons_self⟩

theorem AtDelete.saved (h : AtDelete a m s) :
    Installed .linuxRV a.b m (bytes a s) (dataSlots a) :=
  h.bank.drop.drop

end Quic.StreamOut.RISCV64
