import Proofs.QuicLookupARM64Invoke
import Proofs.QuicLookupBorrow
import Proofs.QuicStreamDropRxARM64Memory
import Proofs.QuicLookupARM64Decode

namespace Quic.Lookup.ARM64
open Arm64
open Quic.Slot (TableKind)
open Quic.Slot.Registered (Obs Agrees Inputs)
open Quic.Baseline (Region Address)
open Quic.StreamDropRx.ARM64 (MemoryFrame)
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
variable {os : OS} {k : TableKind} {c : Call os k} {s t : State}

abbrev Kept (c : Call os k) (s : State) :=
  MemoryFrame (mutableAt os.profile c.d.b) c.s.mem s.mem

theorem Kept.text (f : Kept c s) :
    Holds s.mem.read8 c.d.b.entry (Linked.image os.profile k) :=
  c.d.sameText _ _ f.outside c.loaded

theorem Kept.headerEq (f : Kept c s) (yes : c.d.v.valid) :
    header s.mem c.d.b.state c.d.v.offset = c.d.v.header c.d.v.offset := by
  rw [c.headers]
  have a : s.mem.read32 (c.d.b.state+c.d.v.offset) =
      c.s.mem.read32 (c.d.b.state+c.d.v.offset) := by
    apply f.read32
    simpa [atByte] using c.d.selected yes (j := 0) (by decide)
  have b : s.mem.read32 (c.d.b.state+c.d.v.offset+4) =
      c.s.mem.read32 (c.d.b.state+c.d.v.offset+4) :=
    f.read32 _ (c.d.selected yes (j := 4) (by decide))
  unfold header
  rw [a,b]

theorem Kept.agree (f : Kept c s)
    (ptr : Slot.ARM64.ptrs s = c.d.b.ptrs os.profile k)
    (word : s.mem.read64 (c.d.b.stride os.profile) = c.d.v.stride) :
    Agrees c.d.v (Slot.ARM64.values s) := by
  simp only [Slot.ARM64.ptrs,Buffers.ptrs,Slot.Registered.Pointers.mk.injEq] at ptr
  obtain ⟨state,table,count,stride,handle,out,sp⟩ := ptr
  have x := (f.read64 _ (c.d.quietWord c.d.tableWord.1)).trans c.table
  have y := (f.read64 _ (c.d.quietWord c.d.countWord.1)).trans c.count
  have z := (f.read64 _ c.d.quietHandle).trans c.handle
  have a : c.d.v.table = (Slot.ARM64.values s).table := by
    change _ = s.mem.read64 (s.readReg64 (.gpr 0))
    rw [table,x]
  have b : c.d.v.count = (Slot.ARM64.values s).count := by
    change _ = s.mem.read64 (s.readReg64 (.gpr 1))
    rw [count,y]
  have g : c.d.v.stride = (Slot.ARM64.values s).stride := by
    change _ = s.mem.read64 (s.readReg64 (.gpr 2))
    rw [stride,word]
  have h : c.d.v.handle = (Slot.ARM64.values s).handle := by
    change _ = s.mem.read64 (s.readReg64 (.gpr 3))
    rw [handle,z]
  have eq (yes : c.d.v.valid) :
      c.d.v.header c.d.v.offset = (Slot.ARM64.values s).header (Slot.ARM64.values s).offset := by
    have off : c.d.v.offset = (Slot.ARM64.values s).offset := by
      unfold Inputs.offset
      rw [a,g,h]
    rw [← off]
    change _ = header s.mem (s.readReg64 (.gpr 4)) _
    rw [state]
    exact (f.headerEq yes).symm
  exact ⟨a,b,g,h,fun v => congrArg Slot.Header.generation (eq v),
    fun v _ => congrArg Slot.Header.inUse (eq v)⟩

end Quic.Lookup.ARM64
