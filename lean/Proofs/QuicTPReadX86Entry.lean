import Proofs.QuicTPReadSlots
import Proofs.QuicTPReadX86Vget

namespace Quic.TPRead.X86_64.Decoder
open X86
open Quic.Baseline (Region)
open Quic.Vget Quic.Vget.X86_64
open Quic.TPRead.Registered
open Quic.HeapAlloc.Registered (offset_in)
open Quic.HeapFree.Registered (inside)

theorem entry {p : Quic.Put24.Contract.Profile} {b : Buffers} {base : Word} {s : Cpu}
    (g : Geometry p b) (x86 : p.stack = 8)
    (pc : s.rip = base) (live : s.ms = none) (df : s.flags.df = false)
    (sp : s.regs.rsp = b.stackBase p) (ret : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (arg : input s = b.slot p) (count : availablePtr s = b.slot p + 8)
    (out : output s = b.slot p + 16) (bound : (available s).toNat ≤ 8)
    (image : memoryImage base s.mem = bytes) (code : (Region.mk base bytes.length).Valid)
    (sep : (b.stack p).Disjoint ⟨base,bytes.length⟩)
    (ex : ∀ i < bytes.length, canonical (relativeAddress base i) = true)
    (ram : ∀ v, (b.scratch p).Contains v → canonical v = true) : Entry base s := by
  obtain ⟨wire,capacity,result,_,_,io,co⟩ := g.decoder bound
  obtain ⟨slot,ro⟩ := g.decoderReturn x86
  have valid := (g.decoderCode code sep).1
  have argInside : inside (b.scratch p) (b.slot p) (available s).toNat := by
    have := g.slotWritable
    unfold inside at *
    omega
  have countInside : inside (b.scratch p) (b.slot p + 8) 8 :=
    (g.slot_part (i := 8) (n := 8) (by decide) (by decide)).1
  have retInside : inside (b.scratch p) (b.stackBase p) 8 := by
    simp only [inside,Buffers.scratch,writable,x86]; omega
  refine ⟨image,pc,live,by rw [sp,g.child_aligned,x86],code,
    by rw [arg]; exact wire,by rw [count]; exact capacity,by rw [out]; exact result,
    by rw [sp]; exact slot,by rw [out]; exact valid,by rw [arg,out]; exact io,
    by rw [out,count]; exact co,by rw [sp,out]; exact ro,ex,?_,?_,?_,?_,ret,df⟩
  · rw [arg]
    exact fun _ h => ram _ (offset_in g.scratch argInside h)
  · rw [count]
    exact fun _ h => ram _ (offset_in g.scratch countInside h)
  · rw [out]
    exact fun _ h => ram _ (offset_in g.scratch g.decoderOutput h)
  · rw [sp]
    exact fun _ h => ram _ (offset_in g.scratch retInside h)

end Quic.TPRead.X86_64.Decoder
