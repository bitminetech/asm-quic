import Proofs.QuicTPReadX86Initial
import Proofs.QuicTPReadX86Exit
import Proofs.QuicTPReadRestore
import Expected.QuicTPReadX86ABI

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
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
  pc : s.rip = a.b.entry + 1446
  sp : s.regs.rsp = a.b.fp os.profile
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  bank : Saved os.profile a.b (bytes s.mem) (saved a.initial)

def restoreLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1446,7,[]⟩,
   ⟨b.entry+1453,2,[(.read,cell p b 200,8)]⟩,
   ⟨b.entry+1455,2,[(.read,cell p b 208,8)]⟩,
   ⟨b.entry+1457,2,[(.read,cell p b 216,8)]⟩,
   ⟨b.entry+1459,2,[(.read,cell p b 224,8)]⟩,
   ⟨b.entry+1461,1,[(.read,cell p b 232,8)]⟩,
   ⟨b.entry+1462,1,[(.read,cell p b 240,8)]⟩,
   ⟨b.entry+1463,1,[(.read,b.sp,8)]⟩]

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
  refine ⟨fun hit => g.recordApart (r := a.b.stack os.profile) (by simp) _ hit atStack,?_⟩
  intro hit
  have hi' := g.below
  simp only [Region.Contains,Buffers.scratch,g.stack_nat] at hit
  omega

theorem restoreScope (e : Loaded l a) : Scoped os.profile a.b (restoreLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1446) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.restoreRead (off := 1453) (d := 200) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1455) (d := 208) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1457) (d := 216) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1459) (d := 224) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1461) (d := 232) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1462) (d := 240) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 1463) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.read,a.b.sp,8)) (show reads os.profile a.b a.b.sp 8 from
      .inr (.inr (returnSlot g))))) ?_
  exact Scoped.empty

def errorEvent (b : Buffers) : Event := ⟨b.entry + 1441,5,[]⟩

theorem failStatus {cur : Address} {wire : Wire} {q : Pending} (e : Loaded l a)
    (h : LoopAt a s 1441 cur wire q) (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c [.step (errorEvent a.b)] s t ∧
      Ready a t ∧ t.regs.rax = 8 ∧ t.mem = s.mem := by
  have r := atExit0 e h.frame h.live h.pc
  have scope : Scoped os.profile a.b [errorEvent a.b] :=
    .cons (e.geometry.observed (d := 1441) (by rw [size os];decide) (by decide) noAccess) .empty
  simp only [observe,h.pc] at r
  refine ⟨exit0 s,.block r scope,⟨h.frame.sameMem rfl,h.live,?_,h.sp,h.ambient,?_⟩,rfl,rfl⟩
  · change s.rip + 5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  · exact h.mem.words.saved.tail

end Quic.TPRead.X86_64
