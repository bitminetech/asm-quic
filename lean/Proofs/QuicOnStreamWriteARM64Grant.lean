import Proofs.QuicOnStreamWriteARM64Header
import Proofs.QuicOnStreamWriteARM64Ready

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.StreamFree.Registered (subinside)
open Quic.Lookup.ARM64 (Call)

theorem stack_entry (k : LookupReady a s) :
    s.sp = (a.b.lookupBuffers os.profile).low + 32 := by
  rw [k.held.sp]
  cases os <;> change frameBase a.b = frameBase a.b - 0 - 32 + 32 <;> bv_omega


theorem lookup_read (e : Loaded load a) (f : Framed a s) :
    let b := a.b.lookupBuffers os.profile
    ∀ r ∈ [b.ram,b.input,b.frame os.profile], ∀ v n, inside r v n →
      s.mem.canRead v n = true := by
  intro b r h v n inside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  apply f.read e
  rcases h with rfl|rfl|rfl
  · exact .inr (.inl inside)
  · exact .inl (subinside (e.geometry.handle e.input.room) inside)
  · exact .inr (.inr (Geometry.inStack (subinside e.geometry.lookupFrame inside)))

theorem lookup_write (e : Loaded load a) (f : Framed a s) :
    let b := a.b.lookupBuffers os.profile
    ∀ r ∈ [b.result,b.frame os.profile], ∀ v n, inside r v n →
      s.mem.canWrite v n = true := by
  intro b r h v n inside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  apply f.write e
  right
  rcases h with rfl|rfl
  · exact subinside e.geometry.outputFit inside
  · exact subinside e.geometry.lookupFrame inside

theorem lookup_exec (e : Loaded load a) (f : Framed a s) :
    s.mem.canExec a.b.lookup 52 = true := by
  refine (MemoryFrame.executable f _ _).trans ?_
  apply e.executable ((a.b.lookupBuffers os.profile).code os.profile .stream)
    (by simp [Buffers.images])
  have sz : ((a.b.lookupBuffers os.profile).code os.profile .stream).size = 52 := by
    cases os <;> rfl
  rw [inside,sz]
  exact ⟨Nat.le_refl _,Nat.le_refl _⟩

def dataAt (e : Loaded load a) (k : LookupReady a s) :
    Lookup.Data os.profile .stream :=
  lookupData e.link e.located e.incoming.1 e.geometry (k.held.view.transfer e.geometry e.input)
    (Quic.Lookup.ARM64.header s.mem a.b.state)

theorem lookup_call (e : Loaded load a) (k : LookupReady a s) :
    ∃ d : Call (lookupOS os) .stream, d.s = s ∧ d.d.b = a.b.lookupBuffers os.profile ∧
      d.d.l = lookupLoad os a.calls.lookup ∧ d.d.ch = lookupLoad os a.calls.slot ∧
      Slot.Registered.Agrees (lookupValues a.x) d.d.v := by
  have f := k.held.frame
  have code := Framed.text e f
  have words := lookup_words e k.held.view
  have headers := lookup_header e k.held.view
  have base := stack_entry k
  have loaded : Lookup.Loaded (dataAt e k) s.mem.read8 :=
    ⟨code.lookup.1,code.lookup.2.1,code.lookup.2.2⟩
  have read := lookup_read e f
  have write := lookup_write e f
  cases os <;>
    exact ⟨⟨dataAt e k,s,loaded,code.lookupImage,code.slot,lookup_exec e f,
      k.pc,k.held.live,base,k.state,k.handle,k.output,k.link,words.1,words.2.1,words.2.2,
      rfl,read,write⟩,rfl,rfl,rfl,rfl,headers⟩

end Quic.OnStreamWrite.ARM64
