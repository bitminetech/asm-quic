import Expected.QuicAppFramesRISCV64IndexCall
import Proofs.QuicAppFramesIndexLink
import Proofs.QuicAppFramesRISCV64FirstIndex
noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.AppFrames.Registered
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

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {x : Slot} {m : Bytes} {n : Nat}

def lookupSlots (a : Invocation) (x : Slot) :=
  (indexOffset .linuxRV,BitVec.ofNat 64 x.index.toNat) :: dataSlots a

structure BeforeLookup (l : Load .linuxRV) (a : Invocation) (m : Bytes) (n : Nat)
    (x : Slot) (s : RAMMachine) : Prop where
  active : Active l a s (callOffset .lookup) n
  bank : Installed .linuxRV a.b m (bytes a s) (lookupSlots a x)
  table : HasWord s 10 (tablePtr a.b)
  input : HasWord s 11 (indexInput .linuxRV a.b)
  output : HasWord s 12 (indexOutput .linuxRV a.b)

structure AtLookup (a : Invocation) (m : Bytes) (x : Slot) (s : RAMMachine) : Prop where
  frame : CallFrame a s
  bank : Installed .linuxRV a.b m (bytes a s) (lookupSlots a x)
  pc : s.regs.get? .PC = some (a.b.child .index)
  sp : HasWord s 2 (childSP .linuxRV a.b)
  table : HasWord s 10 (tablePtr a.b)
  input : HasWord s 11 (indexInput .linuxRV a.b)
  output : HasWord s 12 (indexOutput .linuxRV a.b)
  arena : HasWord s 25 a.b.arena
  link : s.regs.get? .x1 = some (resume a.b Call.lookup)

theorem enterLookup (e : Loaded l a) (z : IndexImage a) (h : BeforeLookup l a m n x s) :
    let t := callStep l.actualEntry (callOffset Call.lookup) (a.b.child Call.lookup.kind) s
    Path engine .linuxRV a.b [callEvent a.b Call.lookup] s t ∧ AtLookup a m x t := by
  intro t
  have act := h.active
  obtain ⟨path,pc,f,ret⟩ := invokePath Call.lookup e act.atSite
    (by exact z.aligned)
  have sp : HasWord s 2 (childSP .linuxRV a.b) := by
    simpa [childSP,Profile.stack] using act.sp
  have target : t.regs.get? .PC = some (a.b.child .index) :=
    pc.trans (congrArg some ((rfl : a.b.child Call.lookup.kind = a.b.child .index)))
  exact ⟨path,f,h.bank,target,sp.callKeep (by decide),h.table.callKeep (by decide),h.input.callKeep (by decide),h.output.callKeep (by decide),act.arena.callKeep (by decide),ret⟩

theorem AtLookup.values (h : AtLookup a m x s) (e : Loaded l a)
    (table : wordAt m (tablePtr a.b) = BitVec.ofNat 64 a.b.table) :
    mappedBytes (mapping a s) (tablePtr a.b) 8 = BitVec.ofNat 64 a.b.table ∧
    mappedBytes (mapping a s) (indexInput .linuxRV a.b) 8 = BitVec.ofNat 64 x.index.toNat := by
  have g := e.geometry
  have tab : (tablePtr a.b).toNat+8 ≤ 2^64 := subvalid g.state (indexTable g)
  have inp : (indexInput .linuxRV a.b).toNat+8 ≤ 2^64 := subvalid g.scratch (indexIn g)
  rw [mappedWord tab rfl,mappedWord inp rfl]
  exact ⟨(sameWord g.state (indexTable g) (fun _ => h.bank.state g)).trans table,
    h.bank.value (indexOffset .linuxRV) _ List.mem_cons_self⟩

end Quic.AppFrames.RISCV64
