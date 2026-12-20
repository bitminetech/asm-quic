import Expected.QuicOnClientHelloRISCV64Reader
import Proofs.QuicOnClientHelloReaderSlice
import Proofs.QuicOnClientHelloRISCV64ReaderSites

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)

variable {r : ReaderPlan .linuxRV} {lo : Address} {xs : Wire}

structure Calling (a : Invocation) (r : ReaderPlan .linuxRV) (s : RAMMachine) (lo : Address) (xs : Wire) : Prop where
  frame : CallFrame a s
  outside : Unpublished .linuxRV a.b (bytes a a.initial) (bytes a s)
  bank : Saved .linuxRV a.b (bytes a s) (saved a.initial)
  address : liveReader a r s = readerAt a r s lo (endOf lo xs)
  admitted : TPRead.RISCV64.Admitted (a.calls (readerSite .linuxRV)) (readerAt a r s lo (endOf lo xs))
  payload : TPRead.Registered.incomingWire (r.buffers a.b lo (endOf lo xs)) (bytes a s) = xs

theorem certifyReader (e : Loaded l a) (z : ReaderImage a r)
    (f : CallFrame a s) (outside : Unpublished .linuxRV a.b (bytes a a.initial) (bytes a s))
    {tail : Wire} (span : Span a.b (bytes a s) lo (xs ++ tail))
    (pc : s.regs.get? .PC = some (a.b.child .params))
    (sp : HasWord s 2 (a.b.fp .linuxRV))
    (ret : HasWord s 1 (a.b.entry+1396))
    (arg : HasWord s 10 lo) (limit : HasWord s 11 (endOf lo xs))
    (conn : HasWord s 9 a.b.connection) :
    TPRead.RISCV64.Admitted (a.calls (readerSite .linuxRV)) (readerAt a r s lo (endOf lo xs)) := by
  let hi := endOf lo xs
  have g := e.geometry
  have valid := (outside.record g).valid e.valid
  have img := z.resources s f.platform lo hi
    span.readerInside.1 span.readerInside.2
  have stk := g.readerStack r lo hi
  have sub := span.readerInside.2
  have scratch := g.readerScratch r lo hi
  refine ⟨?_,img.decoder,img.comparison,img.token⟩
  let u := readerAt a r s lo hi
  have pf (t : RAMMachine) (h : TPRead.RISCV64.PlatformFrame u t) : PlatformFrame a t :=
    ⟨fun j hj => (f.platform.regs j hj).trans (h.regs j hj),
      fun i hit => (f.ram i hit).trans (h.ram i hit),
      fun i hit => h.retains i (f.retains i hit)⟩
  have rd (v : Address) (n : Nat) (h : TPRead.RISCV64.canRead u.b v n) : canRead a.b v n := by
    refine ⟨h.1,h.2.1,?_⟩
    rcases h.2.2 with h|h|h
    · exact .inl h
    · exact .inr (.inl (Quic.StreamFree.Registered.subinside sub h))
    · exact .inr (.inr (.inl (Quic.StreamFree.Registered.subinside stk h)))
  have wr (v : Address) (n : Nat) (h : TPRead.RISCV64.canWrite u.b v n) : canWrite a.b v n := by
    refine ⟨h.1,h.2.1,?_⟩
    rcases h.2.2 with h|h
    · exact .inl h
    · exact .inr (.inl (Quic.StreamFree.Registered.subinside scratch h))
  refine ⟨rfl,z.layout.link,z.layout.located e.located e.link e.incoming.1,
    z.layout.geometry g span,pc,?_,ret,arg,limit,conn,valid,?_,img.incoming,?_,?_,
    img.wrapper,z.executable,?_,?_,fun t h => e.live t (pf t h),?_,
    fun v q n h => e.writeInjective v q n (wr _ _ h),
    fun v n h => e.writeLinear v n (wr _ _ h),
    fun v n h => e.writesApart v n (wr _ _ h),
    fun t h v n hv => e.reads t (pf t h) v n (rd _ _ hv),
    fun t h v n hv => e.stores t (pf t h) v n (wr _ _ hv),
    fun t h v hv => e.words t (pf t h) v (wr _ _ hv),
    fun t h v hv => e.byteStores t (pf t h) v (wr _ _ hv),
    fun t h => z.fetch t (pf t h)⟩
  · change s.regs.get? .x2 = some (a.b.fp .linuxRV - 0)
    rw [show a.b.fp .linuxRV - (0 : Address) = a.b.fp .linuxRV by simp];exact sp
  · exact fun j hj => f.present j (e.registers j hj)
  · change (a.b.child .params).toNat % 4 = 0
    rw [readerBase e.located,(a.calls _).entryIdentity,(e.link _).1,(e.link _).2.2,l.elfFixed (by simp)]
    decide +kernel
  · apply halfword_aligned_of_toNat
    change (a.b.entry + 1396).toNat % 2 = 0
    have := e.aligned
    rw [BitVec.toNat_add,show (1396 : Address).toNat = 1396 by decide]
    omega
  · intro v hit
    apply e.readable
    rcases hit with h|h|h
    · exact .inl h
    · exact .inr (.inl (submem sub h))
    · exact .inr (.inr (.inl (submem stk h)))
  · intro v hit
    rcases hit with h|h
    · exact z.protectedCode _ h
    · exact e.protectedCode _ (.inr (submem sub h))
  · intro t h
    exact e.translation t fun j hj => (f.platform.regs j hj).trans (h j hj)

end Quic.OnClientHello.RISCV64
