import Proofs.QuicDropSpaceRecordsRISCV64Config
import Proofs.QuicDropSpaceRecordsRISCV64Args

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

open Registered (w wn offset conn position)
variable {d : Bytes} {i : Nat}

structure SpaceArgs (g : Guest) (d : Bytes) (m : RAMMachine) : Prop extends Config g d m where
  entry : m.regs.get? .PC = some (g.base-2544)
  input : m.regs.get? .x10 = some (slot g 112)
  output : m.regs.get? .x11 = some (slot g 120)
  link : m.regs.get? .x1 = some (spot g 176)
  index : g.word m (slot g 112) = w g.a.q.space

def spaceState (g : Guest) (m : RAMMachine) : Quic.Space.RISCV64.CallState :=
  ⟨m,g.base-2544,slot g 112,slot g 120,savePhys g 15,w g.a.q.space,spot g 176⟩

def SpaceArgs.context (f : SpaceArgs g d m) (h : Platform g) : Quic.Space.RISCV64.Context :=
  let grant := inputGrant h.toGrants f.toFrame
  let text := h.spaceText
  ⟨spaceState g m,g.view m,protect g,leafScope g,h.leafRAM _ f.toFrame,h.leafWord _ f.toFrame,
   fun j hj no => no j hj rfl,f.entry,f.input,f.output,f.link,g.fp,f.sp,h.aligned,
   h.even 88 (by decide),(f.regs _ (by decide)).trans h.misa,(f.regs _ (by decide)).trans h.supervisor,
   (f.regs _ (by decide)).trans h.machine,(f.regs _ (by decide)).trans h.privilege,
   ⟨_,(f.regs _ (by decide)).trans h.statusReg,h.mp⟩,h.mode _ f.toFrame,
   h.align (i := 14) (by decide),h.align (i := 15) (by decide),
   (h.fs (j := 112) (by decide)).valid h.vs,
   (h.fs (j := 120) (by decide)).valid h.vs,text.valid,h.stackRead,text.executable,
   outputArg h.toGrants,text.separate,
   fun j hj => h.evenAt 2544 (by decide) j
     ((show ∀ u ∈ Quic.Space.RISCV64.offsets, u%2 = 0 by decide +kernel) j hj),
   fun j hj =>
    ⟨.inl ⟨rfl,.inr ⟨j,hj,.inl ⟨rfl,.inr rfl⟩⟩⟩,
     .inl ⟨rfl,.inr ⟨j,hj,.inl ⟨rfl,.inl rfl⟩⟩⟩,
     .inl ⟨rfl,.inr ⟨j,hj,.inr ⟨rfl,rfl⟩⟩⟩⟩,
   h.space _ f.toFrame,.inr ⟨rfl,rfl,.inl rfl⟩,grant.1,grant.2,f.index.symm,
   h.word _ f.toFrame _ (.inl ⟨15,by decide,rfl⟩)⟩


end Quic.DropSpaceRecords.RISCV64
