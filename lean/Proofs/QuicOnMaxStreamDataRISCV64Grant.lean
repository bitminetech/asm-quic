import Proofs.QuicOnMaxStreamDataRISCV64Issue
import Expected.QuicOnMaxStreamDataRISCV64Children


noncomputable section
namespace Quic.OnMaxStreamData.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnMaxStreamData.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.StreamFree.Registered (subinside)

def nested (e : Loaded load a) (k : Looking a s) :=
  invoke a s (borrow k.view e.geometry a.input)

theorem Looking.linked (e : Loaded load a) (k : Looking a s) :
    PeerStream.Registered.callerBinding a.calls.peer a.b.peer (mappedRead a.physical s)
      (fun v n => ∀ i < n, (mapping a s).executable (v + BitVec.ofNat 64 i)) := by
  apply peerBinding e.geometry e.located e.link e.incoming.1
  · intro i hi
    have hit : Executable .linuxRV a.b (a.b.entry + BitVec.ofNat 64 i) :=
      ⟨_,List.mem_cons_self,e.geometry.site hi⟩
    have frozen := k.frame.1.ram _ (e.protectedCode _ (.inl hit))
    rw [← e.wrapper i hi]
    unfold mappedRead
    rw [frozen]
  · exact fun _ _ _ _ _ => trivial

theorem ready (e : Loaded load a) (lease : Lease a) (k : Looking a s) :
    Quic.PeerStream.RISCV64.Loaded a.calls.peer (nested e k) ∧
    Quic.PeerStream.RISCV64.LookupLease (nested e k) ∧
    Quic.PeerStream.RISCV64.CreateLease (nested e k) := by
  have g := e.geometry
  have f := k.frame.1.platform
  have trans (u) (h : Quic.PeerStream.RISCV64.PlatformFrame (nested e k) u) :
      PlatformFrame a u :=
    ⟨fun j hj => (f.regs j hj).trans (h.regs j hj),
      fun i hi => (f.ram i hi).trans (h.ram i hi),fun i hi => h.retains i (f.retains i hi)⟩
  have writes {v n} (h : Quic.PeerStream.RISCV64.canWrite a.b.peer v n) :
      canWrite a.b v n :=
    ⟨h.1,h.2.1,h.2.2.imp id (fun w => w.imp id (fun st => subinside g.innerScratch st))⟩
  have stack : s.regs.get? .x2 = some a.b.peer.sp := by rw [g.peerStack]; exact k.sp
  refine ⟨?_,lease.lookup s f _,lease.create s f _⟩
  refine ⟨rfl,e.link.inner,e.located.peer,peerGeometry g e.located,k.pc,stack,k.link,
    k.arg,k.dest,k.req,?_,k.linked e,?_,?_,lease.code s f,?_,?_,
    fun u h => e.live u (trans u h),fun u h => e.multiply u (trans u h),?_,
    fun v q n w => e.writeInjective v q n (writes w),
    fun v n w => e.writeLinear v n (writes w),fun v n w => e.writesApart v n (writes w),
    ?_,fun u h v n w => e.stores u (trans u h) v n (writes w),
    fun u h v w => e.words u (trans u h) v (writes w),fun u h => lease.fetch u (trans u h)⟩
  · intro j hj
    change (s.regs.get? j).isSome = true
    by_cases h2 : j = .x2
    · subst j; rw [stack]; rfl
    by_cases h9 : j = .x9
    · subst j; rw [show s.regs.get? .x9 = some a.b.state from k.state]; rfl
    by_cases h18 : j = .x18
    · subst j; rw [show s.regs.get? .x18 = some a.b.output from k.output]; rfl
    by_cases h19 : j = .x19
    · subst j
      rw [show s.regs.get? .x19 = some (BitVec.ofNat 64 a.input.maximum.val) from k.maximum]
      rfl
    rw [k.initialized j (by intro he; subst j; contradiction) (by intro he; subst j; contradiction)
      (by intro he; subst j; contradiction) h2 h9 h18 h19]
    exact e.registers j hj
  · exact fun r h => e.aligned r (peerLive h)
  · change Sail.BitVec.access a.b.peer.ret 0 = 0#1
    rw [e.located.resume]
    have align := e.aligned (a.b.code .linuxRV) List.mem_cons_self
    change a.b.entry.toNat % 4 = 0 at align
    apply halfword_aligned_of_toNat
    change (a.b.entry + BitVec.ofNat 64 34).toNat % 2 = 0
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  · exact fun v h => f.retains _ (e.backed v h)
  · intro v h
    apply e.protectedCode
    rcases h with ⟨r,hr,hv⟩|inp
    · exact .inl ⟨_,peerLive hr,hv⟩
    · exact .inr (submem (inInput a.b) inp)
  · exact fun u h => e.translation u fun j hj => (f.regs j hj).trans (h j hj)
  · intro u h v n perm
    apply e.reads u (trans u h)
    refine ⟨perm.1,perm.2.1,?_⟩
    rcases perm.2.2 with inp|arena|stk
    · exact .inl (subinside (inInput a.b) inp)
    · exact .inr (.inl arena)
    · exact .inr (.inr (.inl (subinside g.innerStack stk)))

end Quic.OnMaxStreamData.RISCV64
