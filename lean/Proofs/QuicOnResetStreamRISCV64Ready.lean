import Proofs.QuicOnResetStreamRISCV64Args


noncomputable section
namespace Quic.OnResetStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.StreamFree.Registered (subinside)

theorem dropReadGrant (g : Geometry .linuxRV a.b) {v : Address} {n : Nat}
    (h : Quic.StreamDropRx.RISCV64.canRead (a.b.drop .linuxRV) v n) :
    canRead a.b v n := by
  refine ⟨.inr h.1,h.2.1,?_⟩
  rcases h.2.2 with arena|out|stack
  · exact .inr (.inl arena)
  · exact .inr (.inr (.inr (subinside g.answerWords.2.1 out)))
  · exact .inr (.inr (.inl (subinside g.dropRead stack)))

theorem dropWriteGrant (g : Geometry .linuxRV a.b) {v : Address} {n : Nat}
    (h : Quic.StreamDropRx.RISCV64.canWrite (a.b.drop .linuxRV) v n) :
    canWrite a.b v n := by
  refine ⟨.inr h.1,h.2.1,?_⟩
  rcases h.2.2 with arena|stack
  · exact .inr (.inl arena)
  · exact .inr (.inr (subinside g.innerScratch (subinside g.dropWrite stack)))

theorem dropReady (e : Loaded load a) (lease : DropLease a)
    (k : Dropping a s) (q : InputAt a s) :
    Quic.StreamDropRx.RISCV64.Loaded (dropCall a s q).caller (dropCall a s q) := by
  obtain ⟨acc,incoming⟩ := dropFacts e lease k
  have coords := dropCoords e k q
  have back := dropReturn e.located e.link e.incoming.1
  have f := k.frame.1.platform
  have carry (u) (h : Quic.StreamDropRx.RISCV64.CallFrame (dropCall a s q) u) :
      PlatformFrame a u := by
    refine ⟨fun j hj => (f.regs j hj).trans (h.keep j ?_ ?_ ?_),
      fun i hi => (f.ram i hi).trans (h.2 i hi),fun i hi => h.retains i (f.retains i hi)⟩
    · exact fun x => hj (.inl (.inl x))
    · intro eq; subst j; exact hj (.inr (by simp))
    · intro eq; subst j; exact hj (.inr (by simp))
  have ret := k.link
  rw [back] at ret
  have g := e.geometry
  have geom := dropGeometry g
  have aligned : a.calls.drop.actualEntry.toNat % 4 = 0 ∧ a.calls.release.actualEntry.toNat % 4 = 0 := by
    rw [← e.located.drop,← e.located.heap]
    exact ⟨drop_aligned e,e.aligned ((a.b.drop .linuxRV).callee .linuxRV) (by simp [Buffers.images])⟩
  have backAligned : Sail.BitVec.access (StreamDropRx.Registered.continuation a.calls.drop) 0 = 0#1 := by
    rw [← back]
    have align := e.aligned (a.b.code .linuxRV) List.mem_cons_self
    change a.b.entry.toNat % 4 = 0 at align
    apply halfword_aligned_of_toNat
    change (a.b.entry + BitVec.ofNat 64 158).toNat % 2 = 0
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  refine ⟨rfl,k.pc.trans (congrArg some e.located.drop),ret,?_,e.link.release,?_,?_,?_,
    aligned,backAligned,acc.wrapperCode,acc.calleeCode,?_,
    fun u h => (e.live u (carry u h)).2.2.2,fun u h => e.translation u (carry u h).regs,
    acc.wrapperFetch,acc.calleeFetch,?_,?_,?_,?_,?_⟩
  · intro r hit
    change (s.regs.get? r).isSome
    have sp : s.regs.get? .x2 = some (a.b.childSP .linuxRV) := k.sp
    have st : s.regs.get? .x10 = some a.b.state := k.arg
    have off : s.regs.get? .x11 = some (a.b.output+8) := k.req
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl <;> simp [sp,st,off]
  · rw [coords]; exact incoming
  · rw [coords]; exact geom
  · rw [coords]; exact g.child_aligned
  · rw [coords]
    intro v hv
    apply e.protectedCode
    rcases hv with code|heap
    · exact .inl ⟨_,by simp [Buffers.images],code⟩
    · exact .inl ⟨_,by simp [Buffers.images],heap⟩
  · rw [coords]; exact fun v x n h => e.writeInjective v x n (dropWriteGrant g h)
  · rw [coords]; exact fun v n h => e.writeLinear v n (dropWriteGrant g h)
  · rw [coords]; exact fun v n h => e.writesApart v n (dropWriteGrant g h)
  · rw [coords]; exact fun u hu v n h => e.reads u (carry u hu) v n (dropReadGrant g h)
  · rw [coords]; exact fun u hu v n h => e.stores u (carry u hu) v n (dropWriteGrant g h)

end Quic.OnResetStream.RISCV64
