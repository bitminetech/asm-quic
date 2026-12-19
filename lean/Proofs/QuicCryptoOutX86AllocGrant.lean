import Proofs.QuicCryptoOutX86Return
import Proofs.QuicCryptoOutHandoff

namespace Quic.CryptoOut.X86_64

open X86
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.StreamFree.Registered (subinside)
open Quic.HeapAlloc.Registered (offset_in)

structure AllocReady (a : Invocation os) (s : Cpu) : Prop where
  frame : Framed a s
  live : s.ms = none
  pc : s.rip = a.b.alloc
  link : s.mem.readSize .q (frameBase a.b - 8) = a.b.entry + 104
  state : s.regs.rdi = a.b.state
  request : s.regs.rsi = a.b.allocRequest os.profile
  output : s.regs.rdx = (a.b.allocRequest os.profile + 8)
  sp : s.regs.rsp = frameBase a.b - 8

def allocInvocation (a : Invocation os) (s : Cpu) : Quic.HeapAlloc.X86_64.Invocation :=
  ⟨s,a.b.extent,a.readable,a.writable⟩

theorem alloc_args (e : Loaded load a) (k : AllocReady a s) :
    Quic.HeapAlloc.X86_64.buffers a.calls.alloc.actualEntry (allocInvocation a s) =
      a.b.allocBuffers os.profile := by
  rw [← e.located.alloc]
  simp only [Quic.HeapAlloc.X86_64.buffers,allocInvocation,k.state,k.request,k.output,
    k.sp,k.link]
  cases os <;> rfl

theorem alloc_entry (e : Loaded load a) (k : AllocReady a s) {u : Bytes}
    (staged : Staged os.profile a.b (bytes s.mem) u) :
    Quic.HeapAlloc.X86_64.LoadedEntry a.calls.alloc (allocInvocation a s) := by
  have args := alloc_args e k
  have heap := staged.actual
  have code := Framed.text e k.frame
  have image : readsImage s.mem.read a.b.entry (fetchImage os.profile) := by
    cases os <;> exact code.wrapper
  have link := e.geometry.allocationLinked e.link e.located e.incoming.1 image
  have width : os.profile.stack = 8 := by cases os <;> rfl
  refine ⟨k.pc.trans e.located.alloc,k.live,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← e.located.alloc]; exact code.alloc
  · rw [args]; exact link
  · rw [args,show Quic.HeapAlloc.X86_64.image.length = allocatorSize os.profile by cases os <;> rfl,
      ← width]
    exact e.geometry.allocGeo
  · rw [args]; exact heap
  · rw [args,← width]
    rintro v (ram|rq|stack)
    · exact e.readable v (.inr (.inr (.inl ram)))
    · exact e.readable v (.inr (.inr (.inr (submem (Geometry.inStack e.geometry.request.1) rq))))
    · exact e.readable v (.inr (.inr (.inr (submem (Geometry.inStack e.geometry.nested) stack))))
  · rw [args]
    rintro v (ram|out)
    · exact e.writable v (.inl ram)
    · exact e.writable v (.inr (submem e.geometry.output.1 out))
  · change s.regs.rsp.toNat % 16 = 8
    have h := e.geometry.child_aligned
    rw [Buffers.childSP,width] at h
    rw [k.sp,frame_eq _ os]
    exact h
  · rw [← e.located.alloc]
    intro off ho
    have small : ∀ j ∈ Quic.HeapAlloc.X86_64.sites, j < 226 := by decide +kernel
    have bound : off < (a.b.allocCode os.profile).size := by cases os <;> exact small off ho
    have mem : a.b.allocCode os.profile ∈ a.b.images os.profile := by simp [Buffers.images]
    exact (e.executable _ ⟨_,mem,offset_in (e.geometry.executable mem)
      (show inside (a.b.allocCode os.profile) a.b.alloc (a.b.allocCode os.profile).size from
        ⟨Nat.le_refl _,Nat.le_refl _⟩) bound⟩).2
  · have eq : (a.b.allocBuffers os.profile).continuation = HeapAlloc.Registered.returnPC a.calls.alloc :=
      (Registered.resume e.link e.located e.incoming.1 .alloc).symm
    rw [← eq]
    exact (e.executable _ ⟨_,by simp [Buffers.images],e.geometry.allocReturn⟩).2

end Quic.CryptoOut.X86_64
