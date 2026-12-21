import Expected.QuicConnTellRISCV64ConnImage
import Proofs.QuicConnTellRISCV64ConnNested
import Proofs.QuicConnTellRISCV64Step
import Proofs.QuicConnTellHandleData
import Proofs.QuicConnTellRISCV64RoomAdmit

noncomputable section
namespace Quic.ConnTell.RISCV64
variable {closing : Bool}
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

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {out : Address}
    {q : Request} {state : Quic.ConnTell.Cursor}

open Quic.StreamFree (word)
open Quic.TPRead.Registered (readsImage)

structure AtConn (closing : Bool) (a : Invocation) (s : RAMMachine) (out : Address) : Prop where
  frame : PlatformFrame a s
  pc : s.regs.get? .PC = some (a.b.child .connHandle)
  base : s.regs.get? .x10 = some a.b.arena
  slot : s.regs.get? .x11 = some a.b.connection
  output : s.regs.get? .x12 = some out
  sp : s.regs.get? .x2 = some (childSP .linuxRV a.b)
  link : s.regs.get? .x1 = some (continuation (a.calls (connSite .linuxRV closing)))
  dst : inside a.b.list out 8
  aligned : out.toNat % 8 = 0

def connState (closing : Bool) (a : Invocation) (s : RAMMachine) (out : Address) : ConnHandle.RISCV64.CallState :=
  ⟨s,a.b.child .connHandle,a.b.arena,a.b.connection,out,a.physical out,
    mappedBytes (mapping a s) (a.b.arena+912) 8,mappedBytes (mapping a s) a.b.connection 4,
    continuation (a.calls (connSite .linuxRV closing))⟩

theorem connEntry (e : Loaded l a) :
    (a.calls (connSite .linuxRV closing)).actualEntry = a.b.child .connHandle := by
  have h := e.located.child (connSite .linuxRV closing)
  rw [connSiteKind] at h
  exact h.symm

theorem connResume (e : Loaded l a) :
    Sail.BitVec.access (continuation (a.calls (connSite .linuxRV closing))) 0 = 0#1 := by
  rw [continuation,e.located.call e.link e.incoming.1]
  exact addEven _ _ e.aligned (by cases closing <;> decide +kernel)

theorem PlatformFrame.linked (f : PlatformFrame a s) (e : Loaded l a) :
    readsImage (mapping a s).byteAt a.b.entry (fetchImage .linuxRV) := by
  intro i hi
  have hit : Executable .linuxRV a.b (a.b.entry + BitVec.ofNat 64 i) :=
    offset_in e.geometry.code (a := a.b.entry) (w := (fetchImage .linuxRV).length)
      (by simp [HeapAlloc.Registered.inside,Buffers.code]) hi
  have eq := f.ram _ (e.protectedCode _ (.inl hit))
  exact (congrArg (fun x => x.getD 0) eq.symm).trans (e.wrapper i hi)

theorem AtConn.input (k : AtConn closing a s out) (g : Geometry .linuxRV a.b)
    (data : HandleData a.b (bytes a s) q) {ctx : ConnHandle.RISCV64.Context}
    (h : ctx.p = connState closing a s out) (m : ctx.mapping = mapping a s) :
    ConnHandle.RISCV64.input ctx = ⟨StreamFree.word ConnAt.tableOffset,StreamFree.word a.b.layout.conn,
      generation (bytes a s) a.b.connection⟩ := by
  have table : (a.b.arena+912).toNat + 8 ≤ 2^64 := subvalid g.state (g.metadata (d := 912) (by decide))
  have fit : a.b.connection.toNat + 4 ≤ 2^64 := subvalid g.state g.generationInside
  have off : a.b.connection - a.b.arena = StreamFree.word a.b.layout.conn := by
    rw [Buffers.connection,BitVec.add_comm,BitVec.add_sub_cancel]
  rw [ConnHandle.RISCV64.input,h,m]
  dsimp only [ConnHandle.RISCV64.CallState.tablePtr,ConnHandle.RISCV64.CallState.generationPtr,connState]
  rw [mappedWord table rfl,data.connTable,off,generation,← mapped_readLE _ _ _ _ fit]
  simp

theorem connFetch (z : ConnImage a) (j : Nat) (h : j ∈ ConnHandle.RISCV64.offsets) :
    Sail.BitVec.access (a.b.child .connHandle + BitVec.ofNat 64 j) 0 = 0#1 ∧
    inside (connText a.b) (a.b.child .connHandle + BitVec.ofNat 64 j) 4 ∧
    inside (connText a.b) (a.b.child .connHandle + BitVec.ofNat 64 j) 2 ∧
    inside (connText a.b) (a.b.child .connHandle + BitVec.ofNat 64 j + 2) 2 := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
  have bound := List.mem_range.mp hk
  have ok : 4*k+4 ≤ (connText a.b).size := by change 4*k+4 ≤ 52;omega
  refine ⟨?_,inside_offset z.valid ok (by decide),
    inside_offset z.valid (d := 4*k) (by omega) (by decide),?_⟩
  · apply halfword_aligned_of_toNat
    have := z.aligned
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · rw [BitVec.add_assoc,show BitVec.ofNat 64 (4*k)+2 = BitVec.ofNat 64 (4*k+2) from
      (BitVec.ofNat_add _ _).symm]
    exact inside_offset z.valid (d := 4*k+2) (by omega) (by decide)

end Quic.ConnTell.RISCV64
