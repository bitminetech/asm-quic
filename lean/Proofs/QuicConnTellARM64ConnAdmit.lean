import Proofs.QuicConnTellARM64ConnReady

namespace Quic.ConnTell.ARM64
variable {closing : Bool}
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.ConnHandle.Registered (TraceEvent)
open Arm64

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {s t u : Arm64.State}


variable {a : Invocation os} {out : Address}

open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamAdvance.ARM64 (bytes_address MemoryFrame)
open Quic.TPWrite.ARM64 (read_word)
open Quic.HeapFree.Registered (inside)

open Quic.StreamFree (word)
open Quic.TPRead.Registered (readsImage)

theorem AtConn.establishEntry (k : AtConn closing a s out) (e : Loaded l a) (z : ConnImage a)
    {q : Request} (data : HandleData a.b (bytes s.mem) q) :
    (ConnHandle.ARM64.registered (connOS os)).admitted (connLoad (a.calls (connSite os.profile closing))) s := by
  have g := e.geometry
  have table : inside a.b.state (a.b.arena+912) 8 := g.metadata (d := 912) (by decide)
  have initial := k.input g data
  have apart := g.handleSeparate k.dst
  have pos := k.slot
  have base : ConnHandle.ARM64.tablePtr s = a.b.arena+912 := by rw [ConnHandle.ARM64.tablePtr,k.base]
  have entry := (connLoadEntry (a.calls (connSite os.profile closing))).trans (connEntry (closing := closing) e)
  refine {
    tableReadable := by rw [base];exact k.frame.read e _ _ (.inl table)
    generationReadable := by rw [pos];exact k.frame.read e _ _ (.inl g.generationInside)
    outputWritable := by rw [k.output];exact k.frame.write e _ _ (.inr (.inl k.dst))
    running := k.live
    code := by rw [entry];exact k.image z
    pc := k.pc.trans entry.symm
    layout := by rw [initial,k.base,k.output];exact data.layout k.dst _
    link := k.link.trans (connTarget _)
    tableAligned := by rw [base];exact g.tableAlignment (d := 912) (by decide) (by decide)
    generationAligned := by rw [pos];exact g.connectionAligned
    outputAligned := by rw [k.output];exact k.aligned
    stackAligned := by rw [k.sp];exact g.nested_aligned.trans (by cases os <;> rfl)
    tableExtent := by rw [base];exact subvalid g.state table
    generationExtent := by rw [pos];exact subvalid g.state g.generationInside
    outputExtent := by rw [k.output];exact subvalid g.list k.dst
    codeExtent := by rw [entry];exact z.valid
    outputTable := by rw [k.output,base];exact fun v hit v' => apart v hit (submem table v')
    outputCode := k.apart e z
    linked := by rw [k.output];exact k.linked e
  }

end Quic.ConnTell.ARM64
