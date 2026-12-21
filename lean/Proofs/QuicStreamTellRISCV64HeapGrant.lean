import Proofs.QuicStreamTellRISCV64HeapData
import Proofs.QuicStreamTellRISCV64HeapUnique
import Proofs.QuicHeapFreeRISCV64
import Proofs.QuicStreamTellHeapFacts

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load .linuxRV} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)
open Quic.TPRead.Registered (readsImage)

variable {off : Nat} {h : Heap (localBytes a.b m) a.b.extent} {block : Block}

namespace AtHeap

variable (k : AtHeap a m slots off s) (e : Loaded l a)

include k e

theorem platform {u : RAMMachine} (fr : ResidentFrame a.footprint s u) :
    PlatformFrame a u := by
  have f := k.launched.frame.platform
  exact ⟨fun j hj => (f.regs j hj).trans (fr.1 j fun bad => hj (.inl (.inl bad))),
    fun j hj => (f.ram j hj).trans (fr.2 j hj),fun j hj => fr.retains j (f.retains j hj)⟩

theorem write {v : Address} {w : Nat}
    (hit : HeapFree.RISCV64.siteWrite (HeapFree.RISCV64.buffers
      (a.calls (heapSite .linuxRV)).actualEntry (k.child e h)) v w) : canWrite a.b v w := by
  rw [k.args e] at hit
  obtain ⟨⟨rfl,al⟩|⟨rfl,al⟩,ok⟩ := hit
  · exact ⟨by decide,al,.inl ok⟩
  · exact ⟨by decide,al,.inl ok⟩

theorem read {v : Address} {w : Nat}
    (hit : HeapFree.RISCV64.siteRead (HeapFree.RISCV64.buffers
      (a.calls (heapSite .linuxRV)).actualEntry (k.child e h)) v w) : canRead a.b v w := by
  rw [k.args e] at hit
  refine ⟨.inr (.inr hit.1),hit.2.1,?_⟩
  rcases hit.2.2 with live|arg
  · exact .inl live
  · exact .inr (.inr (.inr (subinside (Geometry.scratchStack _ _)
      (subinside e.geometry.releaseCell arg))))

theorem granted (z : HeapImage a) (pick : allocatedBlock h off = some block) :
    Quic.HeapFree.RISCV64.LoadedEntry (a.calls (heapSite .linuxRV)) (k.child e h) := by
  have g := e.geometry
  have span := z.span
  have base := heapTarget e.located
  have lease := span.leases g e.incoming.1 e.located e.link
  have size : StreamFree.Registered.heapText .linuxRV = Quic.HeapFree.RISCV64.imageBytes.length := by rfl
  have stack : Profile.linuxRV.stack = 0 := by rfl
  rw [size,stack] at lease
  have frame := k.launched.frame
  have full : readsImage (mapping a s).byteAt a.b.entry (fetchImage .linuxRV) :=
    frame.platform.linked e
  have linked := e.located.heapLinked e.link e.incoming.1 g full
  have pc := k.launched.pc
  have link := k.launched.link
  rw [resume_eq e] at link
  refine ⟨pc.trans (congrArg some base.symm),?_,?_,?_,?_,?_,k.valid e pick,?_,?_,link,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [k.args e];exact k.arena
  · rw [k.args e];exact k.arg
  · rw [k.args e];exact k.launched.sp
  · rw [k.args e];exact linked
  · rw [k.args e];exact lease
  · rw [base];exact z.aligned
  · rw [k.args e];exact g.nested_aligned
  · rw [HeapFree.Registered.returnPC,e.located.call e.link e.incoming.1]
    exact addEven _ _ e.aligned (by decide +kernel)
  · exact fun v q w hit => e.writeInjective v q w (k.write e hit)
  · exact fun v w hit => e.writeLinear v w (k.write e hit)
  · exact fun v w hit => e.writesApart v w (k.write e hit)
  · exact fun u fr => (e.live u (k.platform e fr)).2.2.2
  · exact fun u fr => e.translation u (k.platform e fr).regs
  · intro i hi
    rw [base]
    exact z.protectedCode _ (offset_in span.valid
      (a := a.b.child .heapFree) (w := StreamFree.Registered.heapText .linuxRV)
      ⟨Nat.le_refl _,Nat.le_refl _⟩ (d := i) (by rw [size];exact hi))
  · intro i hi
    rw [base]
    have hit := offset_in span.valid
      (a := a.b.child .heapFree) (w := StreamFree.Registered.heapText .linuxRV)
      ⟨Nat.le_refl _,Nat.le_refl _⟩ (d := i) (by rw [size];exact hi)
    have eq := frame.platform.ram _ (z.protectedCode _ hit)
    exact (congrArg (fun x => x.getD 0) eq.symm).trans (z.image i hi)
  · intro u fr d hd
    rw [base]
    obtain ⟨word,low,high⟩ := z.fetch u (k.platform e fr) d hd
    exact ⟨fun a => ⟨⟨(word a).1.mapped⟩,(word a).2⟩,
      fun a => ⟨⟨(low a).1.mapped⟩,(low a).2⟩,
      fun a b => ⟨⟨(high a b).1.mapped⟩,(high a b).2⟩⟩
  · intro u fr v w hit
    have rd := e.reads u (k.platform e fr) v w (k.read e hit)
    rcases hit.1 with rfl|rfl <;> exact rd
  · exact fun u fr v w hit => e.stores u (k.platform e fr) v w (k.write e hit)

end AtHeap

end Quic.StreamTell.RISCV64
