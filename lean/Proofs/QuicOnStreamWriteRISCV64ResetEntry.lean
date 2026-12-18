import Proofs.QuicOnStreamWriteRISCV64ResetGrant

noncomputable section
namespace Quic.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.HeapAlloc.Registered (offset_in)

theorem reset_platform (k : ResetReady a s) (i : ResetInput a s) (u : RAMMachine)
    (h : Quic.StreamResetLocal.RISCV64.CallFrame (resetCall a s i) u) : PlatformFrame a u := by
  have start := k.frame.1.platform
  refine ⟨?_,fun j hj => (start.ram _ hj).trans (h.ram j hj),fun j hj => h.retains j (start.retains j hj)⟩
  intro r hr
  have one : r ≠ .x1 := by rintro rfl;exact hr (.inr (by simp))
  have two : r ≠ .x2 := by rintro rfl;exact hr (.inr (by simp))
  have eq := h.regs r (fun bad => hr (.inl bad))
  rw [read_put_other _ _ _ _ two,read_put_other _ _ _ _ one] at eq
  exact (start.regs _ hr).trans eq

theorem reset_image (e : Loaded load a) (k : ResetReady a s) {base : Address} {ops : List UInt8}
    (hit : (⟨base,ops.length⟩ : Region) ∈ a.b.images .linuxRV)
    (h : readsImage (mappedRead a.physical a.initial) base ops) :
    readsImage (mappedRead a.physical s) base ops := by
  intro j hj
  rw [immutable e k.frame.1 _ ⟨_,hit,offset_in (e.geometry.executable hit)
    (a := base) (w := ops.length) ⟨Nat.le_refl _,Nat.le_refl _⟩ hj⟩]
  exact h j hj

theorem reset_entry (e : Loaded load a) (k : ResetReady a s) (i : ResetInput a s) :
    Quic.StreamResetLocal.RISCV64.Ready a.calls.reset (resetCall a s i) := by
  have ret : (a.b.resetBuffers .linuxRV).ret = StreamDrop.Registered.continuation a.calls.reset :=
    (return_sites e.link e.located e.incoming.1).2.2.1
  have g := e.geometry
  have dropSite : a.calls.drop.linkedEntry = (StreamDrop.Registered.linkMap .linuxRV).entry :=
    e.link.drop.dest.trans (by rfl)
  have receiver := e.link.nested.targets e.located.drop dropSite
  have same := immutable e k.frame.1
  have platform := reset_platform k i
  have resetSite : a.calls.reset.linkedEntry = (StreamResetLocal.Registered.linkMap .linuxRV).entry :=
    e.link.reset.1.trans rfl
  have child := e.link.drop.targets resetSite
  have aligned : a.b.drop.toNat % 4 = 0 := e.aligned _ g.dropCode
  have incoming := g.resetBinding e.link e.located e.incoming.1
    (reset_image e k (base := a.b.entry) (ops := fetchImage .linuxRV) (by simp [Buffers.images,Buffers.code]) e.wrapper)
  have site : StreamResetLocal.Registered.Site (a.b.resetBuffers .linuxRV) a.calls.drop
      (mappedRead a.physical s) := by
    obtain ⟨hd,edge,mem,link,all⟩ := e.site
    refine ⟨hd,edge,mem,link,?_⟩
    intro op ho
    obtain ⟨val,stk,rx,hit,img⟩ := all op ho
    refine ⟨val,stk,rx,hit,?_⟩
    intro j hj
    rw [same _ ⟨_,g.resetCode,hit j hj⟩]
    exact img j hj
  have window : StreamDrop.Registered.Window ((a.b.resetBuffers .linuxRV).drop .linuxRV)
      a.calls.nested.receiver (mappedRead a.physical s) := by
    obtain ⟨hd,edge,mem,link,val,ram,stk,hit,img⟩ := e.receiver
    refine ⟨hd,edge,mem,link,val,ram,stk,hit,?_⟩
    intro j hj
    rw [same _ ⟨_,g.dropCode,hit j hj⟩]
    exact img j hj
  refine ⟨⟨rfl,?_,k.state,k.offset,k.error,ret,k.pc.trans (congrArg some e.located.reset),?_,
    e.link.drop,incoming,g.resetGeo,g.child_aligned,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    a.calls.nested,site,⟨e.link.nested,g.resetGeo.room,window⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change s.regs.get? .x2 = some (payload a).stack
    rw [copy_sp];exact k.sp
  · rw [← ret];exact k.link
  · simp only [resetCall];rw [← e.located.reset,← e.located.drop];exact ⟨reset_aligned e,aligned⟩
  · rw [← ret]
    change Sail.BitVec.access (a.b.entry + 216) 0 = _
    rw [e.entry];exact address_aligned e 216 (by decide)
  · rw [← e.located.reset];exact reset_image e k g.resetCode e.reset
  · exact fun v h => e.protectedCode _ (.inl ⟨_,g.resetCode,h⟩)
  · exact fun u h => (e.live u (platform u h)).2.2.2
  · exact fun u h => e.translation u (platform u h).regs
  · rw [← e.located.reset];exact fun u h => e.resetFetch u (platform u h)
  · exact fun v q n h => e.writeInjective v q n (reset_write e h)
  · exact fun v n h => e.writeLinear v n (reset_write e h)
  · exact fun v n h => e.writesApart v n (reset_write e h)
  · exact fun u h v n ok => e.reads u (platform u h) v n (reset_read e ok)
  · exact fun u h v n ok => e.stores u (platform u h) v n (reset_write e ok)
  · change a.calls.drop.actualEntry.toNat % 4 = 0 ∧ a.calls.release.actualEntry.toNat % 4 = 0
    rw [← e.located.drop,← e.located.release];exact ⟨aligned,e.aligned _ g.freeCode⟩
  · change Sail.BitVec.access (StreamDrop.Registered.continuation a.calls.drop) 0 = _
    rw [child.2]
    apply halfword_aligned_of_toNat
    change (a.b.reset + (64 : Address)).toNat % 2 = 0
    have := reset_aligned e
    simp [BitVec.toNat_add];omega
  · exact e.located.drop ▸ reset_image e k g.dropCode e.drop
  · intro j hj
    simp only [resetCall,← e.located.release]
    rw [same _ ⟨_,g.freeCode,offset_in (g.executable g.freeCode) (a := a.b.release)
      (w := Quic.HeapFree.RISCV64.imageBytes.length) ⟨Nat.le_refl _,Nat.le_refl _⟩ hj⟩]
    exact e.release j hj
  · intro v h
    rcases h with d|f
    · exact e.protectedCode _ (.inl ⟨_,g.dropCode,d⟩)
    · exact e.protectedCode _ (.inl ⟨_,g.freeCode,f⟩)
  · intro u h off ho
    simpa only [resetCall,← e.located.drop] using e.dropFetch u (platform u h) off ho
  · intro u h off ho
    simpa only [resetCall,← e.located.release] using e.releaseFetch u (platform u h) off ho
  · exact fun v q n h => e.writeInjective v q n (drop_write e h)
  · exact fun v n h => e.writeLinear v n (drop_write e h)
  · exact fun v n h => e.writesApart v n (drop_write e h)
  · exact fun u h v n ok => e.reads u (platform u h) v n (drop_read e ok)
  · exact fun u h v n ok => e.stores u (platform u h) v n (drop_write e ok)
  · rw [receiver.1]; exact e.aligned _ g.recvCode
  · rw [receiver.2]
    apply halfword_aligned_of_toNat
    change (a.b.drop + (82 : Address)).toNat % 2 = 0
    simp [BitVec.toNat_add];omega
  · have image := e.receive
    rw [receiver.1] at image ⊢
    exact reset_image e k g.recvCode image
  · exact fun v h => e.protectedCode _ (.inl ⟨_,g.recvCode,h⟩)
  · exact fun u h => e.receiveFetch u (platform u h)
  · exact fun v q n h => e.writeInjective v q n (receive_write e h)
  · exact fun v n h => e.writeLinear v n (receive_write e h)
  · exact fun v n h => e.writesApart v n (receive_write e h)
  · exact fun u h v n ok => e.reads u (platform u h) v n (receive_read e ok)
  · exact fun u h v n ok => e.stores u (platform u h) v n (receive_write e ok)

end Quic.OnStreamWrite.RISCV64
