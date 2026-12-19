import Proofs.QuicCryptoOutX86Leases
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.X86_64

open X86
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 600000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.TlsAppend (atOffset prefixSize imageLength)

theorem Transfer.body (e : Loaded load a) (k : Transfer a s) (sub : Load os.profile)
    (id : sub.linkedEntry = TlsAppend.linkedEntry os.profile)
    (mem : sub.linkedCall ∈ TlsAppend.linkedCalls os.profile)
    (entry : sub.actualEntry = atOffset a.calls.append.actualEntry (prefixSize os.profile))
    (call : sub.actualCall = a.calls.append.actualCall) :
    Quic.TlsAppend.X86_64.Loaded (tlsOS os) (tlsLoad os sub) (Quic.TlsAppend.X86_64.afterPrefix (guest a s)) := by
  have g := e.geometry
  have l := e.input.leases g
  have f := k.frame.text e
  have size : prefixSize os.profile = 4 := by cases os <;> rfl
  have link : TlsAppend.continuation (tlsLoad os sub) = a.b.entry + 179 := by
    rw [subResume e sub call];cases os <;> rfl
  have base : (tlsLoad os sub).actualEntry = atOffset a.b.append 4 := by
    rw [tlsEntry,entry,←e.located.append,size]
  have key := k.suffix e sub entry call
  refine ⟨?_,?_,?_,k.live,?_,?_,?_,⟨by simp [Quic.TlsAppend.X86_64.afterPrefix,guest],by simp [Quic.TlsAppend.X86_64.afterPrefix,guest]⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · cases os <;> exact id
  · cases os <;> exact mem
  · change atOffset s.rip 4 = _
    rw [k.pc,base]
  · change s.mem.readSize .q s.regs.rsp = _
    rw [k.sp,link];exact k.link
  · change s.regs.rsp.toNat % 16 = 8
    rw [k.sp]
    have h : (frameBase a.b-8).toNat+8 = (frameBase a.b).toNat := (nested_cell e).2
    have aligned : (frameBase a.b).toNat % 16 = 0 := by rw [frame_eq _ os];exact g.fp_aligned
    omega
  · rw [key,tlsProfile];exact l.body
  · rw [base]
    intro j hj
    have h : j < imageLength os.profile := by cases os <;> exact hj
    have a1 := g.bodyAt h
    rw [size] at a1
    exact ⟨by simpa only [getElem!_pos Quic.TlsAppend.X86_64.image j hj] using f.bodyCode j hj,(e.executable _ a1).1⟩
  · rw [link];exact (e.executable _ ⟨a.b.code os.profile,List.mem_cons_self,
      g.site (d := 179) (by rw [Quic.CryptoOut.X86_64.size];decide)⟩).1
  · rw [link];exact canonicalSite e 179 (by decide)
  · intro i hi
    change canonical (atOffset s.regs.rsp i) = true
    rw [k.sp]
    obtain ⟨cell,pos⟩ := nested_cell e
    rcases Nat.eq_or_lt_of_le hi with rfl|lt
    · rw [show atOffset (frameBase a.b-8) 8 = a.b.fp os.profile by
        unfold atOffset;rw [frame_eq _ os];exact BitVec.sub_add_cancel _ _]
      have atFP : Cell os.profile a.b (a.b.fp os.profile) :=
        g.cell (d := 0) (by simp) (by cases os <;> decide) (by decide)
      exact (e.readable _ (.inr (.inr (.inr (submem atFP.read (by
        simp [Region.Contains])))))).2
    · exact (e.readable _ (.inr (.inr (.inr (Quic.HeapAlloc.Registered.offset_in g.stack cell.read lt))))).2
  · rw [base]
    intro j hj
    have h : j < imageLength os.profile := by cases os <;> exact hj
    have a1 := g.bodyAt h
    rw [size] at a1
    exact (e.executable _ a1).2
  · rw [key,tlsProfile]
    intro r hr v hv
    apply e.readable
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact .inr (.inr (.inl (submem l.count hv)))
    · exact .inr (.inl hv)
    · exact .inr (.inr (.inr (submem g.descriptorCells.1.read hv)))
    · exact .inr (.inr (.inr (submem (Geometry.inStack g.nested) hv)))
  · rw [key]
    exact fun _ hv => e.writable _ (.inl (submem l.tls hv))

theorem Transfer.loaded (e : Loaded load a) (k : Transfer a s) :
    Quic.TlsAppend.X86_64.AlignedLoaded (tlsOS os) (tlsLoad os a.calls.append) (guest a s) := by
  have g := e.geometry
  have l := e.input.leases g
  have f := k.frame.text e
  have link := appendLinked e.link
  refine ⟨?_,?_,?_,?_,⟨by simp [guest],by simp [guest]⟩,?_,?_⟩
  · cases os <;> exact link
  · rw [tlsEntry,←e.located.append];exact k.pc
  · rw [tlsEntry,←e.located.append]
    intro i hi
    have fit : i < prefixSize os.profile := by cases os <;> exact hi
    exact ⟨by simpa only [getElem!_pos Quic.TlsAppend.X86_64.prefixImage i hi] using f.prefixCode i hi,e.executable _ (g.prefixAt fit)⟩
  · rw [k.key e,tlsProfile];exact l.full
  · rw [k.key e]
    intro r hr v hv
    apply e.readable
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact .inr (.inl hv)
    · exact .inr (.inr (.inr (submem (Geometry.inStack g.descriptor.1) hv)))
  · obtain ⟨sub,id,mem,entry,call⟩ := g.subLoad e.link e.located
    refine ⟨tlsLoad os sub,?_,?_,k.body e sub id mem entry call⟩
    · rw [tlsEntry,tlsEntry,entry];cases os <;> rfl
    · rw [tlsCall,tlsCall,call]

end Quic.CryptoOut.X86_64
