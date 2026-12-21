import Proofs.QuicConnTellX86Prologue
import Proofs.QuicConnTellX86Exit
import Proofs.QuicConnTellRestore
import Expected.QuicConnTellX86ABI

namespace Quic.ConnTell.X86_64
open X86
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

structure Ready (a : Invocation os) (s : Cpu) : Prop where
  frame : Framed a s
  live : s.ms = none
  pc : s.rip = a.b.entry + 671
  sp : s.regs.rsp = a.b.fp os.profile
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  bank : Saved os.profile a.b (bytes s.mem) (saved a.initial)

def restoreLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+671,4,[]⟩,
   ⟨b.entry+675,2,[(.read,cell p b 104,8)]⟩,
   ⟨b.entry+677,2,[(.read,cell p b 112,8)]⟩,
   ⟨b.entry+679,2,[(.read,cell p b 120,8)]⟩,
   ⟨b.entry+681,2,[(.read,cell p b 128,8)]⟩,
   ⟨b.entry+683,1,[(.read,cell p b 136,8)]⟩,
   ⟨b.entry+684,1,[(.read,cell p b 144,8)]⟩,
   ⟨b.entry+685,1,[(.read,b.sp,8)]⟩]

open Quic.HeapAlloc.Registered (offset_in)

theorem returnSlot (g : Geometry os.profile a.b) : inside (a.b.stack os.profile) a.b.sp 8 := by
  have := g.below
  have size : os.profile.stack = 8 := by cases os <;> rfl
  simp only [inside,Buffers.stack,g.stack_nat,size]
  omega

theorem returnValue (e : Loaded l a) (f : Framed a s) :
    s.mem.readSize .q a.b.sp = a.b.ret := by
  have g := e.geometry
  have fit : a.b.sp.toNat+8 ≤ 2^64 := subvalid g.stack (returnSlot g)
  rw [← e.returning,read_word _ _ fit,read_word _ _ fit]
  apply congrArg (BitVec.ofNat 64)
  apply Quic.StreamDropRx.readLE_agree
  intro i hi
  have pos : (a.b.sp + BitVec.ofNat 64 i).toNat = a.b.sp.toNat + i :=
    Quic.HeapAlloc.Registered.offset_nat (r := ⟨a.b.sp,8⟩) fit (d := i) (w := 1) hi (by decide)
  have atStack := offset_in g.stack (returnSlot g) hi
  rw [← pos]
  apply f.outside
  have rest := (List.pairwise_cons.mp g.apart).2
  refine ⟨fun hit => (List.pairwise_cons.mp g.apart).1 _ (by simp) _ hit atStack,
    fun hit => (List.pairwise_cons.mp rest).1 _ (by simp) _ hit atStack,?_⟩
  intro hit
  have hi' := g.below
  simp only [Region.Contains,Buffers.scratch,g.stack_nat] at hit
  omega

theorem restoreScope (e : Loaded l a) : Scoped os.profile a.b (restoreLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 671) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.restoreRead (off := 675) (d := 104) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 677) (d := 112) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 679) (d := 120) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 681) (d := 128) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 683) (d := 136) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 684) (d := 144) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 685) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.read,a.b.sp,8)) (show reads os.profile a.b a.b.sp 8 from
      .inr (.inr (.inr (.inr (returnSlot g))))))) ?_
  exact Scoped.empty

end Quic.ConnTell.X86_64
