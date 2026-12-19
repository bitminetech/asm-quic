import Proofs.QuicOnOpenStreamRISCV64Pack

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.StreamFree.Registered (subinside)
open Quic.HeapAlloc.Registered (offset_in)


theorem platform_child (e : Loaded load a) (k : CreationReady a s) (active : a.x.Active)
    (h : StreamNew.RISCV64.CallFrame (child e k active) t) : PlatformFrame a t := by
  have f := k.held.frame.1.platform
  refine ⟨fun r hr => (f.regs r hr).trans (h.regs r ?_),
    fun i hi => (f.ram i hi).trans (h.ram i hi),fun i hi => h.retains i (f.retains i hi)⟩
  intro bad
  apply hr
  rcases bad with vol|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl vol
  all_goals exact .inr (by decide)

theorem images_after (e : Loaded load a) (f : Framed a s)
    (r : Region) (hr : r ∈ a.b.images .linuxRV) (i : Nat) (hi : i < r.size) :
    mappedRead a.physical s (r.base + BitVec.ofNat 64 i) =
      mappedRead a.physical a.initial (r.base + BitVec.ofNat 64 i) :=
  immutable e f.1 _ ⟨r,hr,offset_in (e.geometry.executable hr) (a := r.base) (w := r.size)
    ⟨Nat.le_refl _,Nat.le_refl _⟩ hi⟩

theorem write_child (e : Loaded load a) {v : Address} {n : Nat}
    (h : StreamNew.RISCV64.canWrite (a.b.newBuffers .linuxRV) v n) :
    canWrite a.b v n := by
  refine ⟨h.1,h.2.1,?_⟩
  rcases h.2.2 with ram|st
  · exact .inl ram
  · exact .inr (.inr (subinside e.geometry.createWrite st))

theorem read_child (e : Loaded load a) {v : Address} {n : Nat}
    (h : StreamNew.RISCV64.canRead (a.b.newBuffers .linuxRV) v n) :
    canRead a.b v n := by
  refine ⟨h.1,h.2.1,?_⟩
  rcases e.geometry.createRead h.2.2 with ram|st
  · exact .inr (.inl ram)
  · exact .inr (.inr (.inr st))

theorem create_loaded (e : Loaded load a) (k : CreationReady a s) (active : a.x.Active) :
    Quic.StreamNew.RISCV64.Loaded a.calls.create (child e k active) := by
  let d := child e k active
  have g := e.geometry
  have f := k.held.frame
  have eq : Quic.StreamNew.RISCV64.buffers d = a.b.newBuffers .linuxRV := child_buffers e k active
  have geometry : StreamNew.Registered.Geometry .linuxRV (Quic.StreamNew.RISCV64.buffers d) := by
    rw [eq]; exact g.newGeo
  have ret := (return_sites e.link e.located e.incoming.1).2
  have alloc : d.calls.alloc.actualEntry = a.b.alloc := e.located.alloc.symm
  have conn : d.calls.conn.actualEntry = a.b.connIndex := e.located.connIndex.symm
  have idx : d.calls.index.actualEntry = a.b.streamIndex := e.located.streamIndex.symm
  have code := e.located.create.symm
  have stack := g.child_aligned
  have nested : StreamNew.Registered.Resolved a.calls.create d.calls := e.link.nested
  change Quic.StreamNew.RISCV64.Loaded a.calls.create d

  have lift (u : RAMMachine) (h : StreamNew.RISCV64.CallFrame d u) := platform_child e k active h
  have live := e.live s f.1.platform
  have returning : continuation a.calls.create = a.b.entry + 76 := ret.symm
  have pc : s.regs.get? .PC = some a.calls.create.actualEntry := by rw [code];exact k.pc
  have link : s.regs.get? .x1 = some (continuation a.calls.create) := by rw [returning];exact k.link
  refine ⟨rfl,pc,link,create_regs e k,nested,?_,geometry,?_,?_,?_,?_,?_,?_,
    fun u h => (e.live u (lift u h)).2.2.2, fun u h => e.translation u (lift u h).regs,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,live.1,live.2.1,live.2.2.1,?_,?_,?_,?_⟩
  · rw [eq]
    have wrapper : readsImage (mappedRead a.physical s) a.b.entry (fetchImage .linuxRV) :=
      fun i hi => (images_after e f (a.b.code .linuxRV) (by simp [Buffers.images]) i hi).trans
        (e.wrapper i hi)
    exact g.creation e.link e.located e.incoming.1 wrapper (fun _ _ _ _ _ => trivial)
  · rw [eq]; exact stack
  · rw [code,alloc]
    exact ⟨create_aligned e,e.aligned ((a.b.newBuffers .linuxRV).alloc .linuxRV)
      (new_live (by simp [StreamNew.Registered.Buffers.images]))⟩
  · change Sail.BitVec.access (continuation a.calls.create) 0 = 0#1
    rw [returning,e.located.entry]
    exact address_aligned e 76 (by decide)
  · rw [code]
    intro i hi
    exact (images_after e f ((a.b.newBuffers .linuxRV).code .linuxRV)
      (new_live (by simp [StreamNew.Registered.Buffers.images])) i hi).trans (e.create i hi)
  · rw [alloc]
    intro i hi
    exact (images_after e f ((a.b.newBuffers .linuxRV).alloc .linuxRV)
      (new_live (by simp [StreamNew.Registered.Buffers.images])) i hi).trans (e.alloc i hi)
  · rw [eq]
    exact fun r hr v hv => e.protectedCode v (.inl ⟨_,new_live hr,hv⟩)
  · rw [code]
    exact fun u hu => e.newFetch u (lift u hu)
  · rw [alloc]
    exact fun u hu => e.allocFetch u (lift u hu)
  · rw [eq]
    exact fun v q n h => e.writeInjective v q n (write_child e h)
  · rw [eq]
    exact fun v n h => e.writeLinear v n (write_child e h)
  · rw [eq]
    exact fun v n h => e.writesApart v n (write_child e h)
  · rw [eq]
    exact fun u hu v n h => e.reads u (lift u hu) v n (read_child e h)
  · rw [eq]
    exact fun u hu v n h => e.stores u (lift u hu) v n (write_child e h)
  · intro u hu
    unfold StreamNew.RISCV64.protectedExceptOutput StreamNew.RISCV64.lookupOutput StreamNew.RISCV64.lookupScope
    rw [eq]
    exact e.indexPlatform u (lift u hu)
  · unfold StreamNew.RISCV64.protectedExceptOutput StreamNew.RISCV64.lookupOutput
    rw [eq]; exact fun u hu => e.indexStore u (lift u hu)
  · intro u hu
    unfold StreamNew.RISCV64.lookupOutput
    rw [eq]
    apply e.words u (lift u hu)
    refine ⟨.inr rfl,?_,.inr (.inr ?_)⟩
    · change (a.b.childSP .linuxRV - 8).toNat % 8 = 0
      have := g.child_aligned
      change (a.b.childSP .linuxRV).toNat % 16 = 0 at this
      rw [BitVec.toNat_sub,show (8 : Address).toNat = 8 by rfl];omega
    · have bound := g.lookupStack
      have := g.low
      have := g.child_nat
      have := g.fp_nat
      have := g.below
      change inside _ (a.b.childSP .linuxRV - 8) 8
      have region := bound.1
      have low : (a.b.connBuffers .linuxRV).low.toNat + 16 = (a.b.childSP .linuxRV).toNat :=
        bound.2.1
      change inside _ _ 16 at region
      unfold inside at region ⊢
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,show (8 : Address).toNat = 8 by rfl];omega),
        show (8 : Address).toNat = 8 by rfl]
      omega
  · rw [conn]
    exact e.aligned ((a.b.newBuffers .linuxRV).conn .linuxRV)
      (new_live (by simp [StreamNew.Registered.Buffers.images]))
  · rw [conn]
    exact fun u hu => e.connFetch u (lift u hu)
  · rw [idx]
    exact e.aligned ((a.b.newBuffers .linuxRV).index .linuxRV)
      (new_live (by simp [StreamNew.Registered.Buffers.images]))
  · rw [idx]
    exact fun u hu => e.indexFetch u (lift u hu)

end Quic.OnOpenStream.RISCV64
