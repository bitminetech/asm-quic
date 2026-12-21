import Expected.QuicConnTellRISCV64LookupImage
import Proofs.QuicConnTellRISCV64LookupNested
import Proofs.QuicConnTellRISCV64Step
import Proofs.QuicConnTellLookupData
import Proofs.QuicConnTellRISCV64RoomAdmit

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid submem)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine}
    {idx : Nat} {state : Quic.ConnTell.Cursor}

open Quic.StreamFree (word)
open Quic.TPRead.Registered (readsImage)

structure AtLookup (a : Invocation) (s : RAMMachine) : Prop where
  frame : PlatformFrame a s
  pc : s.regs.get? .PC = some (a.b.child .streamAt)
  arena : s.regs.get? .x25 = some a.b.arena
  base : s.regs.get? .x10 = some (a.b.arena+928)
  slot : s.regs.get? .x11 = some (scratchAt .linuxRV a.b 16)
  output : s.regs.get? .x12 = some (scratchAt .linuxRV a.b 24)
  sp : s.regs.get? .x2 = some (childSP .linuxRV a.b)
  link : s.regs.get? .x1 = some (continuation (a.calls (lookupSite .linuxRV)))

def lookupState (a : Invocation) (s : RAMMachine) : StreamAt.RISCV64.CallState :=
  ⟨s,a.b.child .streamAt,a.b.arena+928,(scratchAt .linuxRV a.b 16),(scratchAt .linuxRV a.b 24),a.physical (scratchAt .linuxRV a.b 24),
    mappedBytes (mapping a s) (a.b.arena+928) 8,mappedBytes (mapping a s) (scratchAt .linuxRV a.b 16) 8,
    continuation (a.calls (lookupSite .linuxRV))⟩

theorem lookupEntry (e : Loaded l a) :
    (a.calls (lookupSite .linuxRV)).actualEntry = a.b.child .streamAt := by
  have h := e.located.child (lookupSite .linuxRV)
  rw [lookupSiteKind] at h
  exact h.symm

theorem lookupResume (e : Loaded l a) :
    Sail.BitVec.access (continuation (a.calls (lookupSite .linuxRV))) 0 = 0#1 := by
  rw [continuation,e.located.call e.link e.incoming.1]
  exact addEven _ _ e.aligned (by decide +kernel)

theorem PlatformFrame.lookupLinked (f : PlatformFrame a s) (e : Loaded l a) :
    readsImage (mapping a s).byteAt a.b.entry (fetchImage .linuxRV) := by
  intro i hi
  have hit : Executable .linuxRV a.b (a.b.entry + BitVec.ofNat 64 i) :=
    offset_in e.geometry.code (a := a.b.entry) (w := (fetchImage .linuxRV).length)
      (by simp [HeapAlloc.Registered.inside,Buffers.code]) hi
  have eq := f.ram _ (e.protectedCode _ (.inl hit))
  exact (congrArg (fun x => x.getD 0) eq.symm).trans (e.wrapper i hi)

theorem AtLookup.input (k : AtLookup a s) (g : Geometry .linuxRV a.b)
    (data : LookupData .linuxRV a.b (bytes a s) idx) {ctx : StreamAt.RISCV64.Context}
    (h : ctx.p = lookupState a s) (m : ctx.mapping = mapping a s) :
    StreamAt.Registered.Input.mk (mappedBytes ctx.mapping ctx.p.tablePtr 8) (mappedBytes ctx.mapping ctx.p.indexPtr 8) =
      ⟨StreamFree.word a.b.layout.table,StreamFree.word idx⟩ := by
  have table : (a.b.arena+928).toNat + 8 ≤ 2^64 := subvalid g.state (g.metadata (d := 928) (by decide))
  have index : (scratchAt .linuxRV a.b 16).toNat+8 ≤ 2^64 := g.frameFit (inputFit _)
  rw [h,m]
  dsimp only [lookupState]
  rw [mappedWord table rfl,mappedWord index rfl,data.table,data.index]

theorem lookupFetch (z : LookupImage a) (j : Nat) (h : j ∈ StreamAt.RISCV64.offsets) :
    Sail.BitVec.access (a.b.child .streamAt + BitVec.ofNat 64 j) 0 = 0#1 ∧
    (lookupText a.b).Contains (a.b.child .streamAt + BitVec.ofNat 64 j) := by
  have spec : ∀ i ∈ StreamAt.RISCV64.offsets, i%2 = 0 ∧ i < 20 := by
    simp [StreamAt.RISCV64.offsets]
  obtain ⟨even,fit⟩ := spec j h
  refine ⟨?_,offset_in z.valid (a := a.b.child .streamAt) (w := 20)
    (by simp [HeapAlloc.Registered.inside,lookupText]) fit⟩
  apply halfword_aligned_of_toNat
  have := z.aligned
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

end Quic.ConnTell.RISCV64
