import Proofs.QuicFramesOutX86Prologue
import Proofs.QuicFramesOutX86Exit
import Proofs.QuicFramesOutRestore
import Expected.QuicFramesOutX86ABI

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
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
  pc : s.rip = a.b.entry + 1257
  sp : s.regs.rsp = a.b.fp os.profile
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  bank : Saved os.profile a.b (bytes s.mem) (saved a.initial)

def restoreLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1257,7,[]⟩,
   ⟨b.entry+1264,2,[(.read,cell p b 168,8)]⟩,
   ⟨b.entry+1266,2,[(.read,cell p b 176,8)]⟩,
   ⟨b.entry+1268,2,[(.read,cell p b 184,8)]⟩,
   ⟨b.entry+1270,2,[(.read,cell p b 192,8)]⟩,
   ⟨b.entry+1272,1,[(.read,cell p b 200,8)]⟩,
   ⟨b.entry+1273,1,[(.read,cell p b 208,8)]⟩,
   ⟨b.entry+1274,1,[(.read,b.sp,8)]⟩]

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
  have rest' := (List.pairwise_cons.mp rest).2
  refine ⟨fun r hr hit => (List.pairwise_cons.mp g.apart).1 (a.b.stack os.profile) (by simp) _
      (Quic.StreamFree.Registered.submem (g.changedInside hr) hit) atStack,
    fun hit => (List.pairwise_cons.mp rest).1 _ (by simp) _ hit atStack,
    fun hit => (List.pairwise_cons.mp rest').1 _ (by simp) _ hit atStack,
    fun hit => (List.pairwise_cons.mp (List.pairwise_cons.mp rest').2).1 _ List.mem_cons_self _ hit atStack,?_⟩
  intro hit
  have hi' := g.below
  simp only [Region.Contains,Buffers.scratch,g.stack_nat] at hit
  omega

theorem restoreScope (e : Loaded l a) : Scoped os.profile a.b (restoreLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1257) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.restoreRead (off := 1264) (d := 168) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1266) (d := 176) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1268) (d := 184) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1270) (d := 192) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1272) (d := 200) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1273) (d := 208) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 1274) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.read,a.b.sp,8)) (show reads os.profile a.b a.b.sp 8 from
      .inr (.inr (.inr (returnSlot g)))))) ?_
  exact Scoped.empty

end Quic.FramesOut.X86_64
