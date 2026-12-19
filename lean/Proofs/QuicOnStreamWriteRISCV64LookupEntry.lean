import Proofs.QuicOnStreamWriteRISCV64Grant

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
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.Lookup.RVBody (Guest Platform)
open Quic.HeapAlloc.Registered (offset_in)

theorem immutable (e : Loaded load a) (f : CallFrame a s) :
    Immutable .linuxRV a.b (mappedRead a.physical s) (mappedRead a.physical a.initial) := by
  intro v hv
  unfold mappedRead
  rw [f.ram _ (e.protectedCode v (.inl hv))]

theorem lookup_loaded (e : Loaded load a) (k : LookupReady a s) :
    Lookup.Loaded (guest e k).d (mappedRead a.physical s) := by
  have same := immutable e k.held.frame.1
  have part (r : Region) (h : r ∈ [(a.b.lookupBuffers .linuxRV).incoming .linuxRV (lookupSite .linuxRV),
      (a.b.lookupBuffers .linuxRV).code .linuxRV .stream,(a.b.lookupBuffers .linuxRV).callee .linuxRV])
      (bs : List UInt8) (sz : r.size = bs.length)
      (read : Lookup.Holds (mappedRead a.physical a.initial) r.base bs) :
      Lookup.Holds (mappedRead a.physical s) r.base bs := by
    obtain ⟨image,mem,fit⟩ := e.geometry.textRange h
    intro i hi
    rw [Lookup.atByte,same _ ⟨image,mem,offset_in (e.geometry.executable mem) fit (by omega : i < r.size)⟩]
    exact read i hi
  exact ⟨part ((a.b.lookupBuffers .linuxRV).incoming .linuxRV (lookupSite .linuxRV))
      (by simp) _ rfl e.lookup.1,
    part ((a.b.lookupBuffers .linuxRV).code .linuxRV .stream) (by simp) _ rfl e.lookup.2.1,
    part ((a.b.lookupBuffers .linuxRV).callee .linuxRV) (by simp) _ rfl e.lookup.2.2⟩

theorem lookup_platform (e : Loaded load a) (k : LookupReady a s) : Platform (guest e k) := by
  have words := lookup_words e k.held.view
  have same (u : RAMMachine) :
      (mapping a u).byteAt = (Lookup.RVBody.mapping (guest e k) u).byteAt := rfl
  have sp : s.regs.get? .x2 = some ((a.b.lookupBuffers .linuxRV).low+16) := by
    change s.regs.get? .x2 = some (frameBase a.b - 0 - 16 + 16)
    rw [BitVec.sub_add_cancel]
    have eq : frameBase a.b - 0 = frameBase a.b := by bv_omega
    rw [eq]
    exact k.held.sp
  refine ⟨k.pc,k.link,sp,k.state,k.handle,k.output,lookup_loaded e k,words.1,words.2.1,
    words.2.2,rfl,fun u hu => e.live u (stable_frame e k hu).platform,
    fun u hu => e.translation u (stable_frame e k hu).platform.regs,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    fun u hu => e.slotStore u (stable_frame e k hu).platform⟩
  · intro r hr v hv
    change r ∈ [(a.b.lookupBuffers .linuxRV).code .linuxRV .stream,
      (a.b.lookupBuffers .linuxRV).callee .linuxRV,a.b.arena,(a.b.lookupBuffers .linuxRV).input] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact .inl (e.protectedCode v (.inl ⟨_,by simp [Buffers.images],hv⟩))
    · exact .inl (e.protectedCode v (.inl ⟨_,by simp [Buffers.images],hv⟩))
    · exact .inr ⟨v,rfl,hv⟩
    · exact .inl (e.protectedCode v (.inr (submem (e.geometry.handle e.input.room) hv)))
  · exact fun u hu off ho => fetch_same (same u) (e.lookupFetch u (stable_frame e k hu).platform off ho)
  · exact fun u hu off ho => fetch_same (same u) (e.slotFetch u (stable_frame e k hu).platform off ho)
  · exact fun v ok q i hi => e.writeInjective v q 8 (lookup_write e ok).1 i hi
  · exact fun v ok i hi => e.writeLinear v 8 (lookup_write e ok).1 i hi
  · intro v ok i hi bad
    obtain ⟨legal,region⟩ := lookup_write e ok
    rcases bad with prot|⟨w,eq,ram⟩
    · exact e.writesApart v 8 legal i hi prot
    · have alias : v + BitVec.ofNat 64 i = w :=
        e.writeInjective v w 8 legal i hi (BitVec.eq_of_toNat_eq eq)
      subst w
      exact e.geometry.stateApart (by simp) _ ram
        (offset_in e.geometry.stack (Geometry.inStack region) hi)
  · intro u hu v n ok
    obtain ⟨tr,read,trans,split⟩ := e.reads u (stable_frame e k hu).platform v n (lookup_read e ok)
    exact ⟨read_same (same u) ⟨a.physical v,tr,read⟩,trans,split⟩
  · exact fun u hu v ok => e.words u (stable_frame e k hu).platform v (lookup_write e ok).1
  · exact fun u hu => stable_same (same u) (e.slotPlatform u (stable_frame e k hu).platform)

end Quic.OnStreamWrite.RISCV64
