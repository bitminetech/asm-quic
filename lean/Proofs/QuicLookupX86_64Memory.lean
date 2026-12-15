import Proofs.QuicLookupX86_64Invoke
import Proofs.QuicLookupBorrow
import Proofs.QuicStreamDropRxX86Memory
import Proofs.QuicLookupX86_64Decode

namespace Quic.Lookup.X86_64
open X86
open Quic.Slot (TableKind)
open Quic.Slot.Registered (Obs Agrees Inputs)
open Quic.Baseline (Region Address)
open Quic.StreamDropRx.X86_64 (MemoryFrame)
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
variable {os : OS} {k : TableKind} {c : Call os k} {s t : Cpu}

abbrev Kept (c : Call os k) (s : Cpu) :=
  MemoryFrame (mutableAt os.profile c.d.b) c.s.mem s.mem

theorem Kept.text (f : Kept c s) :
    Holds s.mem.read c.d.b.entry (Linked.image os.profile k) :=
  c.d.sameText _ _ f c.loaded

theorem Kept.headerEq (f : Kept c s) (yes : c.d.v.valid) :
    header s.mem c.d.b.state c.d.v.offset = c.d.v.header c.d.v.offset := by
  rw [c.headers]
  have a : s.mem.readSize .d (c.d.b.state+c.d.v.offset) =
      c.s.mem.readSize .d (c.d.b.state+c.d.v.offset) := by
    apply f.readN
    simpa [atByte] using c.d.selected yes (j := 0) (by decide)
  have b : s.mem.readSize .d (c.d.b.state+c.d.v.offset+4) =
      c.s.mem.readSize .d (c.d.b.state+c.d.v.offset+4) :=
    f.readN _ 4 (c.d.selected yes (j := 4) (by decide))
  unfold header
  rw [a,b]

theorem Kept.agree (f : Kept c s)
    (ptr : Slot.X86_64.ptrs s = c.d.b.ptrs os.profile k)
    (word : s.mem.readSize .q (c.d.b.stride os.profile) = c.d.v.stride) :
    Agrees c.d.v (Slot.X86_64.values s) := by
  simp only [Slot.X86_64.ptrs,Buffers.ptrs,Slot.Registered.Pointers.mk.injEq] at ptr
  obtain ⟨state,table,count,stride,handle,out,sp⟩ := ptr
  have x := (f.read64 _ (c.d.quietWord c.d.tableWord.1)).trans c.table
  have y := (f.read64 _ (c.d.quietWord c.d.countWord.1)).trans c.count
  have z := (f.read64 _ c.d.quietHandle).trans c.handle
  have a : c.d.v.table = (Slot.X86_64.values s).table := by
    change _ = s.mem.readSize .q s.regs.rdi
    rw [table,x]
  have b : c.d.v.count = (Slot.X86_64.values s).count := by
    change _ = s.mem.readSize .q s.regs.rsi
    rw [count,y]
  have g : c.d.v.stride = (Slot.X86_64.values s).stride := by
    change _ = s.mem.readSize .q s.regs.rdx
    rw [stride,word]
  have h : c.d.v.handle = (Slot.X86_64.values s).handle := by
    change _ = s.mem.readSize .q s.regs.rcx
    rw [handle,z]
  have eq (yes : c.d.v.valid) :
      c.d.v.header c.d.v.offset = (Slot.X86_64.values s).header (Slot.X86_64.values s).offset := by
    have off : c.d.v.offset = (Slot.X86_64.values s).offset := by
      unfold Inputs.offset
      rw [a,g,h]
    rw [← off]
    change _ = header s.mem s.regs.r8 _
    rw [state]
    exact (f.headerEq yes).symm
  exact ⟨a,b,g,h,fun v => congrArg Slot.Header.generation (eq v),
    fun v _ => congrArg Slot.Header.inUse (eq v)⟩

end Quic.Lookup.X86_64
