import Proofs.QuicStreamTellRISCV64ActionRun
import Proofs.QuicStreamTellRISCV64RoomReady
import Proofs.QuicStreamTellActionData
import Expected.QuicStreamTellRISCV64ActionImage
noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid submem)
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {i : Fin 5}
    {kind : Address} {count n : Nat}

structure AtAction (a : Invocation) (s : RAMMachine) (i : Fin 5) : Prop where
  frame : PlatformFrame a s
  pc : s.regs.get? .PC = some (a.b.child .action)
  actions : s.regs.get? .x10 = some a.b.actions
  request : s.regs.get? .x11 = some (cell .linuxRV a.b (actionArg .linuxRV))
  out : s.regs.get? .x12 = some (cell .linuxRV a.b (actionOut .linuxRV))
  sp : s.regs.get? .x2 = some (childSP .linuxRV a.b)
  link : s.regs.get? .x1 = some (continuation (a.calls (actionSite .linuxRV i)))

theorem AtAction.words (_k : AtAction a s i) (g : Geometry .linuxRV a.b)
    (data : ActionData .linuxRV a.b (bytes a s) kind count n) :
    (mappedBytes (mapping a s) a.b.actions 8).toNat = a.b.capacity ∧
    mappedBytes (mapping a s) (Action.Registered.address a.b.actions 8) 8 = 24 ∧
    (mappedBytes (mapping a s) (Action.Registered.address a.b.actions 16) 8).toNat = count ∧
    mappedBytes (mapping a s) (cell .linuxRV a.b (actionArg .linuxRV)) 8 = kind ∧
    (mappedBytes (mapping a s) (Action.Registered.address (cell .linuxRV a.b (actionArg .linuxRV)) 8) 8).toNat = n := by
  have h0 : a.b.actions.toNat+8 ≤ 2^64 :=
    subvalid g.list (by simpa using g.headerRead (d := 0) (by decide))
  have h8 : (a.b.actions+8).toNat+8 ≤ 2^64 := subvalid g.list (g.headerRead (d := 8) (by decide))
  have h16 : (a.b.actions+16).toNat+8 ≤ 2^64 := subvalid g.list (g.headerRead (d := 16) (by decide))
  have arg := subvalid g.stack (g.frameRead (argFits _) (by decide))
  have last : (cell .linuxRV a.b (actionArg .linuxRV)+8).toNat + 8 ≤ 2^64 :=
    subvalid arg (inside_offset (d := 8) arg (Nat.le_refl 16) (by decide))
  simp only [Action.Registered.address,show BitVec.ofNat 64 8 = 8 from rfl,show BitVec.ofNat 64 16 = 16 from rfl]
  rw [mappedWord h0 rfl,mappedWord h8 rfl,mappedWord h16 rfl,
    mappedWord (g.frameFit (d := actionArg .linuxRV) (by decide)) rfl,mappedWord last rfl]
  exact ⟨data.size,data.offset,data.used,data.tag,data.length⟩

theorem AtAction.key (k : AtAction a s i) (e : Loaded l a)
    (data : ActionData .linuxRV a.b (bytes a s) kind count n) :
    Action.RISCV64.key (a.calls (actionSite .linuxRV i)) (actionInput a s) =
      actionKey .linuxRV a.b a.calls i count n := by
  obtain ⟨_,_,used,_,length⟩ := k.words e.geometry data
  simp only [Action.RISCV64.key,Action.RISCV64.reg,actionInput,k.actions,k.request,k.sp,k.out,
    Option.getD_some,← e.located.action i]
  change Action.Registered.Public.mk _ _ _ _ _ _ _
    (mappedBytes (mapping a s) (Action.Registered.address a.b.actions 16) 8).toNat
    (mappedBytes (mapping a s) (Action.Registered.address (cell .linuxRV a.b (actionArg .linuxRV)) 8) 8).toNat = _
  rw [used,length]
  rfl

end Quic.StreamTell.RISCV64
