import Proofs.QuicConnTellX86LookupReady

namespace Quic.ConnTell.X86_64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamAt.Registered (TraceEvent)
open X86

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {s t u : Cpu}


variable {a : Invocation os}

open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.HeapAlloc.Registered (offset_in offset_nat)
open Quic.StreamAdvance.X86_64 (bytes_address)
open Quic.TPWrite.X86_64 (read_word)
open Quic.HeapFree.Registered (inside)

open Quic.StreamFree (word)
open Quic.TPRead.Registered (readsImage)

theorem AtLookup.establishEntry (k : AtLookup a s) (e : Loaded l a) (z : LookupImage a)
    {idx : Nat} (data : LookupData os.profile a.b (bytes s.mem) idx) :
    (StreamAt.X86_64.registered (lookupOS os)).admitted (lookupLoad (a.calls (lookupSite os.profile))) s := by
  have g := e.geometry
  have table : inside a.b.state (a.b.arena+928) 8 := g.metadata (d := 928) (by decide)
  have initial := k.input g data
  have apart := g.lookupState
  have pos := k.slot
  have base := k.base
  have index := g.frameRead (inputFit _) (by decide)
  have dst := g.frameWord (outputFit _) (by decide)
  have entry := (lookupLoadEntry (a.calls (lookupSite os.profile))).trans (lookupEntry e)
  have slot := subinside (Geometry.scratchStack _ _) (nestedSlot g)
  have resume := e.located.resume e.link e.incoming.1 g (lookupSite os.profile)
  have canon : canonical (continuation (a.calls (lookupSite os.profile))) = true := by
    apply (e.executable _ _).2
    unfold Executable Region.Contains
    unfold inside at resume
    omega
  have executable := fun i (hi : i < 24) => z.executable _ (offset_in z.valid
    (a := a.b.child .streamAt) (w := 24) (by simp [HeapAlloc.Registered.inside,lookupCode]) hi)
  refine ⟨{
    readable := a.readable
    writable := a.writable
    executable := a.executable
    canonicalReturn := by rw [k.link];exact canon
    directionClear := k.df
    stackExtent := by rw [k.sp];exact subvalid g.stack slot
    inputReadable := by rw [base];exact fun i hi => (e.readable _ (.inl (offset_in g.state table hi))).1
    indexReadable := by rw [pos];exact fun i hi => (e.readable _ (.inr (.inr (.inr (.inr (offset_in g.stack index hi)))))).1
    outputWritable := by rw [k.output];exact fun i hi => (e.writable _ (.inr (.inr (offset_in g.scratch dst hi)))).1
    stackReadable := by rw [k.sp];exact fun i hi => (e.readable _ (.inr (.inr (.inr (.inr (offset_in g.stack slot hi)))))).1
    codeExecutable := by rw [entry];exact fun i hi => (executable i hi).1
    outputStack := by
      rw [k.sp,k.output]
      intro i j hi hj eq
      have hit := offset_in (subvalid g.stack slot) (a := childSP os.profile a.b) (w := 8) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi
      have right := offset_in (subvalid g.scratch dst) (a := scratchAt os.profile a.b 24) (w := 8) ⟨Nat.le_refl _,Nat.le_refl _⟩ hj
      rw [eq] at hit
      simp only [Region.Contains,childSP,g.nested_sp,scratchAt] at hit right
      have addr : (a.b.fp os.profile + BitVec.ofNat 64 (sharedOffset os.profile+24)).toNat =
          (a.b.fp os.profile).toNat + (sharedOffset os.profile+24) := g.cellNat (outputFit _)
      have stk := xstack os
      omega
    running := k.live
    code := by rw [entry];exact k.image z
    pc := k.pc.trans entry.symm
    layout := by
      rw [initial,k.base,k.output,k.arena]
      obtain ⟨r,h,size⟩ := data.layout
      exact ⟨r,h,by rw [h];rfl,by rw [h,size];exact apart⟩
    link := k.link.trans (lookupTarget _)
    inputAligned := by rw [base];exact g.tableAlignment (d := 928) (by decide) (by decide)
    indexAligned := by rw [pos];exact g.cellAligned (inputFit _) (by cases os <;> decide)
    outputAligned := by rw [k.output];exact g.cellAligned (outputFit _) (by cases os <;> decide)
    stackAligned := by rw [k.sp];exact g.nested_aligned.trans (by cases os <;> rfl)
    inputExtent := by rw [base];exact subvalid g.state table
    indexExtent := by rw [pos];exact subvalid g.stack index
    outputExtent := by rw [k.output];exact subvalid g.scratch dst
    codeExtent := by rw [entry];exact z.valid
    outputInput := by rw [k.output,base];exact fun v hit v' => apart v hit (submem table v')
    outputIndex := by rw [k.output,pos];exact g.cellApart (outputFit _) (inputFit _) (by omega)
    outputCode := k.apart e z
    linked := by rw [k.output,k.sp,childSP,xstack,show ∀ v : Address, v-8#64+8 = v from fun v => BitVec.sub_add_cancel v 8];exact k.linked e
  }⟩

end Quic.ConnTell.X86_64
