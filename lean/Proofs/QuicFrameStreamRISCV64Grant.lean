import Proofs.QuicOnStreamFrameSpace
import Proofs.QuicFrameStreamInner
import Proofs.QuicFrameStreamRISCV64SameRun

noncomputable section
namespace Quic.FrameStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.StreamFree.Registered (subinside)
variable {h : Header}

def snapshot (e : Loaded load a) (o : Owned a.input) (k : Looking a h s) :=
  staged e.geometry k.answer k.view k.words o

def nested (e : Loaded load a) (o : Owned a.input) (k : Looking a h s) :=
  invoke a s h (snapshot e o k).resources

theorem Looking.linked (e : Loaded load a) (k : Looking a h s) :
    OnStreamFrame.Registered.callerBinding a.calls.receiver a.b.inner (mappedRead a.physical s)
      (fun v n => ∀ i < n, (mapping a s).executable (v + BitVec.ofNat 64 i)) := by
  apply receiverBinding e.geometry e.located e.link e.incoming.1
  · intro i hi
    have hit : Executable .linuxRV a.b (a.b.entry + BitVec.ofNat 64 i) :=
      ⟨_,List.mem_cons_self,e.geometry.site hi⟩
    have frozen := k.frame.1.ram _ (e.protectedCode _ (.inl hit))
    rw [← e.wrapper i hi]
    unfold mappedRead
    rw [frozen]
  · exact fun _ _ _ _ _ => trivial

theorem ready (e : Loaded load a) (lease : Lease a) (o : Owned a.input) (k : Looking a h s) :
    Quic.OnStreamFrame.RISCV64.machine.loaded a.calls.receiver ⟨nested e o k,(snapshot e o k).owned⟩ := by
  have g := e.geometry
  have f := k.frame.1.platform
  have trans (u) (h : Quic.OnStreamFrame.RISCV64.PlatformFrame (nested e o k) u) :
      PlatformFrame a u :=
    ⟨fun j hj => (f.regs j hj).trans (h.regs j hj),
      fun i hi => (f.ram i hi).trans (h.ram i (.inl hi)),fun i hi => h.retains i (f.retains i hi)⟩
  have writes {v n} (h : Quic.OnStreamFrame.RISCV64.canWrite (a.b.receiver h) v n) :
      canWrite a.b v n :=
    ⟨h.1,h.2.1,h.2.2.imp id (fun w => w.imp id (fun st => subinside g.innerScratch st))⟩
  have stack : s.regs.get? .x2 = some a.b.inner.sp := by rw [g.receiverStack]; exact k.sp
  refine ⟨?_,lease.nested s f h (snapshot e o k).resources⟩
  refine ⟨rfl,e.link.inner,⟨e.located.receiver.entry,e.located.receiver.peer,
    e.located.receiver.segment,e.located.receiver.heap,e.located.receiver.limits,
    e.located.receiver.resume,e.located.receiver.returning⟩,receiverGeometry g k.answer,k.pc,stack,k.link,
    k.arg,k.payload,k.dest,k.req,k.init,k.linked e,?_,?_,lease.code s f,?_,?_,?_,
    fun u h => e.live u (trans u h),fun u h => e.multiply u (trans u h),?_,
    fun v q n w => e.writeInjective v q n (writes w),
    fun v n w => e.writeLinear v n (writes w),?_,
    ?_,fun u h v n w => e.stores u (trans u h) v n (writes w),
    fun u h v w => e.words u (trans u h) v (writes w),
    fun u h v w => e.byteStores u (trans u h) v (writes w),fun u h => lease.fetch u (trans u h)⟩
  · exact fun r hr => e.aligned r (receiverLive hr)
  · change Sail.BitVec.access a.b.inner.ret 0 = 0#1
    rw [g.receiverReturn]
    have align := e.aligned (a.b.code .linuxRV) List.mem_cons_self
    change a.b.entry.toNat % 4 = 0 at align
    apply halfword_aligned_of_toNat
    change (a.b.entry + BitVec.ofNat 64 190).toNat % 2 = 0
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  · exact fun v hv => f.retains _ (e.backed v hv)
  · rintro v (⟨r,hr,hv⟩|inp)
    · exact .inl (e.protectedCode _ (.inl ⟨_,receiverLive hr,hv⟩))
    · exact .inr ⟨v,inp,rfl⟩
  · exact fun v hv => .inl (e.protectedData v (dataMem g k.answer hv))
  · exact fun u hx => e.translation u fun j hj => (f.regs j hj).trans (hx j hj)
  · intro v n w i hi clash
    rcases clash with orig|⟨q,inp,eq⟩
    · exact e.writesApart v n (writes w) i hi orig
    · have same := e.writeInjective v q n (writes w) i hi (BitVec.eq_of_toNat_eq eq.symm)
      have geom := receiverGeometry g k.answer
      have bad := geom.eventProtected (v := q) inp
      rw [← same] at bad
      rcases w.2.2 with out|state|stk
      · exact bad.1 (HeapAlloc.Registered.offset_in geom.answer out hi)
      · exact bad.2.1 (HeapAlloc.Registered.offset_in geom.state state hi)
      · exact bad.2.2 (HeapAlloc.Registered.offset_in geom.scratch stk hi)
  · intro u hx v n perm
    apply e.reads u (trans u hx)
    refine ⟨perm.1,perm.2.1,?_⟩
    rcases perm.2.2 with inp|arena|stk|out|data
    · exact .inr (.inr (.inl (subinside (inInput g) inp)))
    · exact .inr (.inl arena)
    · exact .inr (.inr (.inl (subinside g.innerStack stk)))
    · exact .inr (.inr (.inr (.inl out)))
    · have len := perm.1
      change inside (Region.mk (a.b.receiver h).data (h.skip+h.count)) v n at data
      have pos : 0 < h.skip+h.count := by simp only [inside] at data; omega
      exact .inr (.inr (.inr (.inr (subinside (dataInside g k.answer pos) data))))

end Quic.FrameStream.RISCV64
