import Proofs.QuicCryptoOutARM64Leases
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.ARM64

open Arm64
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 600000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.TlsAppend (atOffset prefixSize imageLength)

theorem Transfer.body (e : Loaded load a) (k : Transfer a s) (sub : Load os.profile)
    (id : sub.linkedEntry = TlsAppend.linkedEntry os.profile)
    (mem : sub.linkedCall ∈ TlsAppend.linkedCalls os.profile)
    (entry : sub.actualEntry = atOffset a.calls.append.actualEntry (prefixSize os.profile))
    (call : sub.actualCall = a.calls.append.actualCall) :
    Quic.TlsAppend.ARM64.Loaded (tlsOS os) (tlsLoad os sub) (Quic.TlsAppend.ARM64.afterPrefix (guest a s)) := by
  have g := e.geometry
  have l := e.input.leases g
  have f := k.frame.text e
  have size : prefixSize os.profile = 8 := by cases os <;> rfl
  have link : TlsAppend.continuation (tlsLoad os sub) = a.b.entry + 176 := by
    rw [subResume e sub call];cases os <;> rfl
  have base : (tlsLoad os sub).actualEntry = atOffset a.b.append 8 := by
    rw [tlsEntry,entry,←e.located.append,size]
  have key := k.suffix e sub entry call
  refine ⟨?_,?_,?_,k.live,?_,?_,?_,⟨by simp [Quic.TlsAppend.ARM64.afterPrefix,guest],by simp [Quic.TlsAppend.ARM64.afterPrefix,guest]⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · cases os <;> exact id
  · cases os <;> exact mem
  · change atOffset s.pc 8 = _
    rw [k.pc,base]
  · rw [link];exact k.link
  · change s.sp.toNat % 16 = 0
    rw [k.sp,frame_eq _ os];exact g.fp_aligned
  · rw [key,tlsProfile];exact l.body
  · rw [base];exact f.bodyCode
  · rw [link];exact (f.wrapper ⟨44,by decide⟩).2.1
  · rw [link];exact (f.wrapper ⟨44,by decide⟩).1
  · change s.mem.canRead (reg s 0) 8 = true
    rw [k.state];exact k.frame.read e _ _ (.inr (.inr (.inl l.count)))
  · change s.mem.canWrite (reg s 0) 8 = true
    rw [k.state];exact k.frame.write e _ _ (.inl l.count)
  · change s.mem.canRead (reg s 2) 8 = true
    rw [k.desc];exact k.frame.read e _ _ (.inr (.inr (.inr g.descriptorCells.1.read)))
  · intro i hi
    change s.mem.canRead (atOffset (reg s 1 + Quic.TlsAppend.ARM64.offsetWord (guest a s)) i) 1 = true
    rw [k.offset e,show ∀ x : Address, x+0=x from fun _ => BitVec.add_zero _,k.msg];exact k.frame.read e _ _ (.inr (.inl (g.sourceAt hi)))
  · intro i hi
    change s.mem.canWrite (atOffset (reg s 0) (8+i)) 1 = true
    rw [k.state];exact k.frame.write e _ _ (.inl (l.writeAt g hi))

theorem Transfer.loaded (e : Loaded load a) (k : Transfer a s) :
    Quic.TlsAppend.ARM64.AlignedLoaded (tlsOS os) (tlsLoad os a.calls.append) (guest a s) := by
  have g := e.geometry
  have l := e.input.leases g
  have f := k.frame.text e
  have link := appendLinked e.link
  refine ⟨?_,?_,?_,?_,?_,⟨by simp [guest],by simp [guest]⟩,?_,?_⟩
  · cases os <;> exact link
  · rw [tlsEntry,←e.located.append];exact k.pc
  · rw [tlsEntry,←e.located.append]
    exact f.prefixCode
  · change s.mem.canRead (atOffset (reg s 2) 8) 8 = true
    rw [k.desc];exact k.frame.read e _ _ (.inr (.inr (.inr g.descriptorCells.2.1.read)))
  · rw [k.key e,tlsProfile];exact l.full
  · rw [k.key e]
    intro i hi
    change s.mem.canRead (atOffset (reg s 1) i) 1 = true
    rw [k.msg];exact k.frame.read e _ _ (.inr (.inl (g.sourceAt hi)))
  · obtain ⟨sub,id,mem,entry,call⟩ := g.subLoad e.link e.located
    refine ⟨tlsLoad os sub,?_,?_,k.body e sub id mem entry call⟩
    · rw [tlsEntry,tlsEntry,entry];cases os <;> rfl
    · rw [tlsCall,tlsCall,call]

end Quic.CryptoOut.ARM64
