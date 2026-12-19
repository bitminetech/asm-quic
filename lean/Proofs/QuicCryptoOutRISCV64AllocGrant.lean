import Proofs.QuicCryptoOutRISCV64Return
import Proofs.QuicCryptoOutHandoff

noncomputable section
namespace Quic.CryptoOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.StreamFree.Registered (subinside)
open Quic.HeapAlloc.Registered (offset_in)

theorem immutable (e : Loaded load a) (f : CallFrame a s) :
    Immutable .linuxRV a.b (mappedRead a.physical s) (mappedRead a.physical a.initial) := by
  intro v hv
  unfold mappedRead
  rw [f.ram _ (e.protectedCode v (.inl hv))]

theorem alloc_aligned (e : Loaded load a) : a.b.alloc.toNat % 4 = 0 :=
  e.aligned (a.b.allocCode .linuxRV) (by simp [Buffers.images])

structure AllocReady (a : Invocation) (s : RAMMachine) : Prop where
  frame : Framed a s
  sp : HasWord s 2 (frameBase a.b)
  pc : s.regs.get? .PC = some a.b.alloc
  link : s.regs.get? .x1 = some (a.b.entry + 92)
  state : HasWord s 10 (a.b.state)
  request : HasWord s 11 (a.b.allocRequest .linuxRV)
  output : HasWord s 12 ((a.b.allocRequest .linuxRV + 8))

def allocInvocation (a : Invocation) (s : RAMMachine) : Quic.HeapAlloc.RISCV64.Invocation :=
  ⟨s,a.b.extent,a.physical,a.footprint⟩

theorem alloc_args (e : Loaded load a) (k : AllocReady a s) :
    Quic.HeapAlloc.RISCV64.buffers a.calls.alloc.actualEntry (allocInvocation a s) =
      a.b.allocBuffers .linuxRV := by
  rw [← e.located.alloc]
  have a0 : s.regs.get? .x10 = some a.b.state := k.state
  have a1 : s.regs.get? .x11 = some (a.b.allocRequest .linuxRV) := k.request
  have a2 : s.regs.get? .x12 = some ((a.b.allocRequest .linuxRV + 8)) := k.output
  have sp : s.regs.get? .x2 = some (frameBase a.b) := k.sp
  have st : frameBase a.b = a.b.childSP .linuxRV := by
    rw [frame_eq,Buffers.childSP,show Quic.Put24.Contract.Profile.linuxRV.stack = 0 by rfl]; bv_omega
  simp [Quic.HeapAlloc.RISCV64.buffers,allocInvocation,Quic.HeapAlloc.RISCV64.reg,
    a0,a1,a2,sp,k.link,st,Buffers.allocBuffers]
  rfl

theorem alloc_read (e : Loaded load a) {v n}
    (ok : Quic.HeapAlloc.RISCV64.siteRead (a.b.allocBuffers .linuxRV) v n) :
    canRead a.b v n := by
  rcases ok with ⟨rfl,align,hit⟩
  refine ⟨.inr (.inr rfl),align,?_⟩
  rcases hit with ram|stack
  · exact .inr (.inr (.inl ram))
  · exact .inr (.inr (.inr (Geometry.inStack (subinside e.geometry.request.1 stack))))

theorem alloc_write (e : Loaded load a) {v n}
    (ok : Quic.HeapAlloc.RISCV64.siteWrite (a.b.allocBuffers .linuxRV) v n) :
    canWrite a.b v n := by
  have whereAt : inside a.b.arena v n ∨ inside (a.b.scratch .linuxRV) v n :=
    ok.2.imp id (subinside e.geometry.output.1)
  rcases ok.1 with ⟨rfl,align⟩|⟨rfl,align⟩
  · exact ⟨.inr (.inl rfl),align,whereAt⟩
  · exact ⟨.inr (.inr rfl),align,whereAt⟩

theorem alloc_link (e : Loaded load a) (k : AllocReady a s) :
    HeapAlloc.Registered.Linked a.calls.alloc (a.b.allocBuffers .linuxRV)
      (Quic.HeapAlloc.RISCV64.read (allocInvocation a s) s) := by
  apply e.geometry.allocationLinked e.link e.located e.incoming.1
  intro i hi
  change mappedRead a.physical s _ = _
  rw [immutable e k.frame.1 _ ⟨a.b.code .linuxRV,by simp [Buffers.images],
    offset_in e.geometry.code (show inside (a.b.code .linuxRV) a.b.entry
      (fetchImage .linuxRV).length from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi⟩]
  exact e.wrapper i hi

theorem alloc_entry (e : Loaded load a) (k : AllocReady a s) {u : Bytes}
    (staged : Staged .linuxRV a.b (bytes a s) u) :
    Quic.HeapAlloc.RISCV64.LoadedEntry a.calls.alloc (allocInvocation a s) := by
  have args := alloc_args e k
  have heap := staged.actual
  have cont : a.b.entry + 92 = HeapAlloc.Registered.returnPC a.calls.alloc :=
    (Registered.resume e.link e.located e.incoming.1 .alloc).symm
  have stack : frameBase a.b = a.b.childSP .linuxRV := by
    rw [frame_eq,Buffers.childSP,show Quic.Put24.Contract.Profile.linuxRV.stack = 0 by rfl]; bv_omega
  have platform (u : RAMMachine) (fr : ResidentFrame a.footprint s u) :=
    (k.frame.1.trans fr).platform
  refine ⟨k.pc.trans (congrArg some e.located.alloc),?_,?_,?_,?_,?_,?_,?_,?_,?_,
    k.link.trans (congrArg some cont),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [args]; exact k.state
  · rw [args]; exact k.request
  · rw [args]; exact k.output
  · rw [args,← show a.b.childSP .linuxRV = (a.b.allocBuffers .linuxRV).stack from rfl,← stack]
    exact k.sp
  · rw [args]; exact alloc_link e k
  · rw [args]; exact e.geometry.allocGeo
  · rw [args]; exact heap
  · rw [← e.located.alloc]; exact alloc_aligned e
  · rw [args]; exact e.geometry.child_aligned
  · rw [← cont,e.entry]
    exact address_aligned e 92 (by decide)
  · rw [args]; exact fun v q n h => e.writeInjective v q n (alloc_write e h)
  · rw [args]; exact fun v n h => e.writeLinear v n (alloc_write e h)
  · rw [args]; exact fun v n h => e.writesApart v n (alloc_write e h)
  · exact fun u h => (e.live u (platform u h)).2.2.2
  · exact fun u h => e.translation u (platform u h).regs
  · rw [← e.located.alloc]
    exact fun u h off ho => e.allocFetch u (platform u h) off ho
  · rw [args]
    intro u h v n ok
    obtain ⟨tr,rd,eff,bd⟩ := e.reads u (platform u h) v n (alloc_read e ok)
    exact ⟨⟨a.physical v,tr,rd⟩,eff,bd⟩
  · rw [args]
    intro u h v n ok
    have g := e.stores u (platform u h) v n (alloc_write e ok)
    exact ⟨g.trans,g.permit,g.data,g.unmasked,g.page⟩

end Quic.CryptoOut.RISCV64
