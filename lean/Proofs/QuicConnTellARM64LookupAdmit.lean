import Proofs.QuicConnTellARM64LookupReady

namespace Quic.ConnTell.ARM64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamAt.Registered (TraceEvent)
open Arm64

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {s t u : Arm64.State}


variable {a : Invocation os}

open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamAdvance.ARM64 (bytes_address MemoryFrame)
open Quic.TPWrite.ARM64 (read_word)
open Quic.HeapFree.Registered (inside)

open Quic.StreamFree (word)
open Quic.TPRead.Registered (readsImage)

theorem AtLookup.establishEntry (k : AtLookup a s) (e : Loaded l a) (z : LookupImage a)
    {idx : Nat} (data : LookupData os.profile a.b (bytes s.mem) idx) :
    (StreamAt.ARM64.registered (lookupOS os)).admitted (lookupLoad (a.calls (lookupSite os.profile))) s := by
  have g := e.geometry
  have table : inside a.b.state (a.b.arena+928) 8 := g.metadata (d := 928) (by decide)
  have initial := k.input g data
  have apart := g.lookupState
  have pos := k.slot
  have base := k.base
  have index := g.frameRead (inputFit _) (by decide)
  have dst := g.frameWord (outputFit _) (by decide)
  have entry := (lookupLoadEntry (a.calls (lookupSite os.profile))).trans (lookupEntry e)
  refine {
    tableReadable := by rw [base];exact k.frame.read e _ _ (.inl table)
    inputReadable := by rw [pos];exact k.frame.read e _ _ (.inr (.inr (.inr (.inr index))))
    outputWritable := by rw [k.output];exact k.frame.write e _ _ (.inr (.inr dst))
    running := k.live
    code := by rw [entry];exact k.image z
    pc := k.pc.trans entry.symm
    layout := by
      rw [initial,k.base,k.output,k.arena]
      obtain ⟨r,h,size⟩ := data.layout
      exact ⟨r,h,by rw [h];rfl,by rw [h,size];exact apart⟩
    link := k.link.trans (lookupTarget _)
    tableAligned := by rw [base];exact g.tableAlignment (d := 928) (by decide) (by decide)
    inputAligned := by rw [pos];exact g.cellAligned (inputFit _) (by cases os <;> decide)
    outputAligned := by rw [k.output];exact g.cellAligned (outputFit _) (by cases os <;> decide)
    stackAligned := by rw [k.sp];exact g.nested_aligned.trans (by cases os <;> rfl)
    tableExtent := by rw [base];exact subvalid g.state table
    inputExtent := by rw [pos];exact subvalid g.stack index
    outputExtent := by rw [k.output];exact subvalid g.scratch dst
    codeExtent := by rw [entry];exact z.valid
    outputTable := by rw [k.output,base];exact fun v hit v' => apart v hit (submem table v')
    outputInput := by rw [k.output,pos];exact g.cellApart (outputFit _) (inputFit _) (by omega)
    outputCode := k.apart e z
    linked := by rw [k.output,k.sp,childSP,show os.profile.stack = 0 by cases os <;> rfl];simpa using k.linked e
  }

end Quic.ConnTell.ARM64
