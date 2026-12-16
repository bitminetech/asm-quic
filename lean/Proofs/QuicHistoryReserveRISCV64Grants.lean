import Proofs.RISCV64ResidentWord
import Proofs.QuicHistoryReserveTraces
import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64First
noncomputable section
namespace Quic.HistoryReserve.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)

theorem stable.extend {g : Guest} (h : stable g s) (more : ResidentFrame g.footprint s t) :
    stable g t := by
  refine ⟨fun r nr ns => (h.1 r nr ns).trans (more.1 r ?_),
    (fun i hi => (h.2 i hi).trans (more.2 i hi)), h.retains.trans more.retains⟩
  simp only [scratch,List.mem_cons,List.not_mem_nil,or_false] at nr
  unfold ScratchRegister
  simp only [not_or] at nr ⊢
  exact ⟨nr.1,nr.2.1,nr.2.2.1,nr.2.2.2.1,nr.2.2.2.2.1,nr.2.2.2.2.2.1,
    nr.2.2.2.2.2.2.1,nr.2.2.2.2.2.2.2.1,nr.2.2.2.2.2.2.2.2.1,nr.2.2.2.2.2.2.2.2.2.1,
    nr.2.2.2.2.2.2.2.2.2.2.1,nr.2.2.2.2.2.2.2.2.2.2.2.1,nr.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem codeRead (c : Call) (h : stable c.g s) {r : Region}
    (mem : r ∈ c.g.d.b.images .linuxRV) {v : Address} (hit : r.Contains v) :
    mappedRead c.g.physical s v = mappedRead c.g.physical c.g.s v :=
  congrArg (fun b : Option (BitVec 8) => b.getD 0) (h.2 _ (c.loaded.code _ mem v hit)).symm

theorem wrapperImage (c : Call) (h : stable c.g s) :
    Holds (mappedRead c.g.physical s) (c.g.d.b.code .linuxRV) (text .linuxRV) := by
  have image := c.loaded.entry.loaded.image
  have mem : c.g.d.b.code .linuxRV ∈ c.g.d.b.images .linuxRV := List.mem_cons_self
  refine ⟨image.1,fun i hi => ?_⟩
  exact (codeRead c h mem (contains (c.g.d.valid.loaded _ (List.mem_cons_of_mem _ mem)).1
    (by rwa [image.1]))).trans (image.2 i hi)

theorem narrow {r q : Region} {x n} (inR : inside r x n) (sub : Within r q) :
    inside q x n := ⟨Nat.le_trans sub.1 inR.1,Nat.le_trans inR.2 sub.2⟩

theorem allocRead (c : Call) (v : Address) (w : Nat)
    (h : HeapAlloc.RISCV64.siteRead c.g.d.allocBuffers v w) : canRead c.g.d.b v w := by
  obtain ⟨rfl,al,inside⟩ := h
  refine ⟨Or.inr rfl,al,inside.imp_right (fun h => Or.inr ?_)⟩
  exact narrow h (slotWithin c.g.d (i := 112) (by decide))

theorem allocWrite (c : Call) (v : Address) (w : Nat)
    (h : HeapAlloc.RISCV64.siteWrite c.g.d.allocBuffers v w) : canWrite c.g.d.b v w := by
  obtain ⟨al,inside⟩ := h
  refine ⟨?_,?_,inside.imp_right (fun h => narrow h (slotWithin c.g.d (i := 120) (by decide)))⟩
  · exact al.imp And.left And.left
  · rcases al with ⟨rfl,h⟩|⟨rfl,h⟩ <;> exact h

/-- Protect every physical byte outside the caller's writable frame and state,
including bytes without any virtual preimage. -/
def outside (g : Guest) (i : Nat) :=
  ∀ v, (g.d.b.ram.Contains v ∨ (frame g.d.b).Contains v) → i ≠ (g.physical v).toNat

def protectedBytes (g : Guest) (i : Nat) := g.footprint i ∨ outside g i

theorem restrictFrame {g : Guest} (h : ResidentFrame (protectedBytes g) s t) :
    ResidentFrame g.footprint s t :=
  ⟨h.1,(fun i h' => h.2 i (Or.inl h')),h.retains⟩

theorem protectedStore (c : Call) (v : Address) (w : Nat) (h : canWrite c.g.d.b v w) :
    ∀ i < w, ¬ protectedBytes c.g (c.g.physical (v + BitVec.ofNat 64 i)).toNat := by
  intro i hi bad
  rcases bad with code | apart
  · exact c.loaded.writesApart _ _ h i hi code
  · have frameOk : (frame c.g.d.b).Valid := c.g.d.valid.frame
    exact apart _ (h.2.2.imp (fun fit => HeapAlloc.Registered.offset_in c.g.d.valid.state fit hi)
      (fun fit => HeapAlloc.Registered.offset_in frameOk fit hi)) rfl

def allocInvocation (c : Call) (s : RAMMachine) : HeapAlloc.RISCV64.Invocation :=
  ⟨s,c.g.d.b.extent,c.g.physical,protectedBytes c.g⟩

theorem allocEntry (pc : s.regs.get? .PC = some c.g.d.b.allocator)
    (st : stable c.g s)
    (x10 : s.regs.get? .x10 = some c.g.d.allocBuffers.state)
    (x11 : s.regs.get? .x11 = some c.g.d.allocBuffers.requested)
    (x12 : s.regs.get? .x12 = some c.g.d.allocBuffers.payload)
    (x2 : s.regs.get? .x2 = some c.g.d.allocBuffers.stack)
    (x1 : s.regs.get? .x1 = some (HeapAlloc.Registered.returnPC c.g.d.allocLoad))
    (heap : Nonempty (Heap (HeapAlloc.Registered.stateBytes
      (mappedBytesView c.g.physical s) c.g.d.allocBuffers) c.g.d.allocBuffers.extent)) :
    HeapAlloc.RISCV64.LoadedEntry c.g.d.allocLoad (allocInvocation c s) := by
  have h := c.loaded.entry.loaded
  have link := allocLink (d := c.g.d) h (wrapperImage c st)
  have args : HeapAlloc.RISCV64.buffers c.g.d.allocLoad.actualEntry (allocInvocation c s) =
      c.g.d.allocBuffers := by
    simp only [HeapAlloc.RISCV64.buffers,allocInvocation,HeapAlloc.RISCV64.reg,x10,x11,x12,x2,x1,
      Option.getD_some,h.allocatorPC]
    rfl
  have slide := c.g.d.allocLoad.elfFixed (Or.inr (Or.inr rfl))
  have wr : ∀ v w, HeapAlloc.RISCV64.siteWrite
      (HeapAlloc.RISCV64.buffers c.g.d.allocLoad.actualEntry (allocInvocation c s)) v w →
      canWrite c.g.d.b v w := by rw [args];exact allocWrite c
  refine ⟨pc.trans (congrArg some h.allocatorPC.symm),?_,?_,?_,?_,?_,?_,?_,?_,?_,x1,?_,
    fun v q w z => c.loaded.writeInjective v q w (wr v w z),
    fun v w z => c.loaded.writeLinear v w (wr v w z),
    fun v w z => protectedStore c v w (wr v w z),?_,
    fun t f => c.loaded.translation t (st.extend (restrictFrame f)),?_,?_,?_⟩
  · rw [args];exact x10
  · rw [args];exact x11
  · rw [args];exact x12
  · rw [args];exact x2
  · rw [args];exact link.2
  · rw [args];exact link.1
  · rw [args];exact heap
  · rw [c.g.d.allocLoad.entryIdentity,h.allocation.2.1,slide];decide +kernel
  · rw [args];exact stackAlign c.g.d
  · unfold HeapAlloc.Registered.returnPC
    rw [c.g.d.allocLoad.callIdentity,h.allocation.1,slide];decide +kernel
  · intro t f
    obtain ⟨user,zca,lpad,_⟩ := c.loaded.live t (st.extend (restrictFrame f))
    exact ⟨user,zca,lpad⟩
  · intro t f off ho
    rw [h.allocatorPC]
    exact c.loaded.allocatorFetch t (st.extend (restrictFrame f)) off ho
  · rw [args]
    intro t f v w ok
    obtain ⟨trans,ram,xform,page⟩ := c.loaded.loads t (st.extend (restrictFrame f)) v w (allocRead c v w ok)
    exact ⟨⟨c.g.physical v,trans,ram⟩,xform,page⟩
  · intro t f v w ok
    have g := c.loaded.stores t (st.extend (restrictFrame f)) v w (wr v w ok)
    exact ⟨g.trans,g.permit,g.data,g.unmasked,g.page⟩

theorem freeRead (c : Call) (v : Address) (w : Nat)
    (h : HeapFree.RISCV64.siteRead c.g.d.freeBuffers v w) : canRead c.g.d.b v w := by
  refine ⟨h.1,h.2.1,h.2.2.imp_right (fun r => Or.inr ?_)⟩
  exact narrow r (slotWithin c.g.d (i := 128) (by decide))

theorem freeWrite (c : Call) (v : Address) (w : Nat)
    (h : HeapFree.RISCV64.siteWrite c.g.d.freeBuffers v w) : canWrite c.g.d.b v w := by
  refine ⟨h.1.imp And.left And.left,?_,Or.inl h.2⟩
  rcases h.1 with ⟨rfl,h4⟩|⟨rfl,h8⟩
  · exact h4
  · exact h8

def freeInvocation (c : Call) (s : RAMMachine)
    (heap : Heap (fun i => mappedBytesView c.g.physical s ((reg s .x10).toNat + i)) c.g.d.b.extent) :
    HeapFree.RISCV64.Invocation := ⟨s,c.g.d.b.extent,c.g.physical,protectedBytes c.g,heap⟩

theorem freeEntry (pc : s.regs.get? .PC = some c.g.d.b.release)
    (st : stable c.g s)
    (x10 : s.regs.get? .x10 = some c.g.d.freeBuffers.state)
    (x11 : s.regs.get? .x11 = some c.g.d.freeBuffers.offset)
    (x2 : s.regs.get? .x2 = some c.g.d.freeBuffers.stack)
    (x1 : s.regs.get? .x1 = some (HeapFree.Registered.returnPC c.g.d.freeLoad))
    (heap : Heap (fun i => mappedBytesView c.g.physical s ((reg s .x10).toNat + i)) c.g.d.b.extent)
    (valid : HeapFree.Registered.validOffset (mappedBytesView c.g.physical s)
      (HeapFree.RISCV64.buffers c.g.d.freeLoad.actualEntry (freeInvocation c s heap)) heap) :
    HeapFree.RISCV64.LoadedEntry c.g.d.freeLoad (freeInvocation c s heap) := by
  have h := c.loaded.entry.loaded
  have link := freeLink (d := c.g.d) h (wrapperImage c st)
  have args : HeapFree.RISCV64.buffers c.g.d.freeLoad.actualEntry (freeInvocation c s heap) =
      c.g.d.freeBuffers := by
    simp only [HeapFree.RISCV64.buffers,freeInvocation,HeapFree.RISCV64.reg,x10,x11,x2,x1,
      Option.getD_some,h.releasePC]
    rfl
  have slide := c.g.d.freeLoad.elfFixed (Or.inr (Or.inr rfl))
  have wr : ∀ v w, HeapFree.RISCV64.siteWrite
      (HeapFree.RISCV64.buffers c.g.d.freeLoad.actualEntry (freeInvocation c s heap)) v w →
      canWrite c.g.d.b v w := by rw [args];exact freeWrite c
  refine ⟨pc.trans (congrArg some h.releasePC.symm),?_,?_,?_,?_,?_,valid,?_,?_,x1,?_,
    fun v q w z => c.loaded.writeInjective v q w (wr v w z),
    fun v w z => c.loaded.writeLinear v w (wr v w z),
    fun v w z => protectedStore c v w (wr v w z),?_,
    fun t f => c.loaded.translation t (st.extend (restrictFrame f)),?_,?_,?_,?_,?_⟩
  · rw [args];exact x10
  · rw [args];exact x11
  · rw [args];exact x2
  · rw [args];exact link.2
  · rw [args];exact link.1
  · rw [c.g.d.freeLoad.entryIdentity,h.release.2.1,slide];decide +kernel
  · rw [args];exact stackAlign c.g.d
  · unfold HeapFree.Registered.returnPC
    rw [c.g.d.freeLoad.callIdentity,h.release.1,slide];decide +kernel
  · intro t f
    obtain ⟨user,zca,lpad,_⟩ := c.loaded.live t (st.extend (restrictFrame f))
    exact ⟨user,zca,lpad⟩
  · intro i hi
    have mem : c.g.d.b.freeText .linuxRV ∈ c.g.d.b.images .linuxRV :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [h.releasePC]
    apply Or.inl
    exact c.loaded.code _ mem _ (contains (c.g.d.valid.loaded _ (List.mem_cons_of_mem _ mem)).1 hi)
  · intro i hi
    have mem : c.g.d.b.freeText .linuxRV ∈ c.g.d.b.images .linuxRV :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [h.releasePC]
    exact (codeRead c st mem (contains (c.g.d.valid.loaded _ (List.mem_cons_of_mem _ mem)).1 hi)).trans
      (c.loaded.release i hi)
  · intro t f off ho
    rw [h.releasePC]
    exact c.loaded.releaseFetch t (st.extend (restrictFrame f)) off ho
  · rw [args]
    intro t f v w ok
    obtain ⟨trans,ram,xform,page⟩ := c.loaded.loads t (st.extend (restrictFrame f)) v w (freeRead c v w ok)
    exact ⟨trans,ram,xform,page⟩
  · intro t f v w ok
    have g := c.loaded.stores t (st.extend (restrictFrame f)) v w (wr v w ok)
    exact ⟨g.trans,g.permit,g.data,g.unmasked,g.page⟩

end Quic.HistoryReserve.RVBody
