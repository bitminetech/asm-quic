import Proofs.QuicTPWriteX86Execute

namespace Quic.TPWrite.X86_64

open X86
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {key v : Varint}

theorem Reports.unique {b : Invocation os} {log other : CallLog}
    (r : Reports a k key v log) (u : Reports b k key v other)
    (same : a.b = b.b) (resume : continuation (a.calls k) = continuation (b.calls k)) :
    log = other := by
  obtain ⟨c,s,t,h,d,w⟩ := r.witness
  obtain ⟨f,i,j,g,y,o⟩ := u.witness
  apply TPInt.X86_64.RegisteredTarget.publicTrace (profile os) c f _ t j log other w o
  change c.load.base = f.load.base ∧ TPInt.X86_64.PublicEquivalent c.s f.s
  rw [d.initial,y.initial]
  refine ⟨by rw [d.base,y.base,same],?_⟩
  constructor
  · rw [h.sp,g.sp,same]
  · rw [h.arg,g.arg,same]
  · rw [h.value,g.value,same]
  · rw [h.cap,g.cap,same]
  · rw [h.out,g.out,same]
  · rw [h.link,g.link,resume]
  · rw [h.cap,g.cap,h.available,g.available]
  · rw [h.arg,g.arg,h.idWord,g.idWord]
  · rw [h.value,g.value,h.valueWord,g.valueWord]

end Quic.TPWrite.X86_64
