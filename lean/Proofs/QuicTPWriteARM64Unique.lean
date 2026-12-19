import Proofs.QuicTPWriteARM64Execute

namespace Quic.TPWrite.ARM64

open Arm64
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {key v : Varint}

theorem Reports.unique {b : Invocation os} {log other : CallLog}
    (r : Reports a k key v log) (u : Reports b k key v other)
    (same : a.b = b.b) (resume : continuation (a.calls k) = continuation (b.calls k)) :
    log = other := by
  obtain ⟨c,s,t,h,d,w⟩ := r.witness
  obtain ⟨f,i,j,g,y,o⟩ := u.witness
  apply TPInt.ARM64.RegisteredTarget.publicTrace (profile os) c f _ t j log other w o
  change c.load.base = f.load.base ∧ TPInt.ARM64.PublicEquivalent c.s f.s
  rw [d.initial,y.initial]
  refine ⟨by rw [d.base,y.base,same],?_⟩
  constructor
  · rw [h.sp,g.sp,same]
  · intro n
    match n with
    | ⟨0,_⟩ => exact h.arg.trans ((by rw [same] : field os.profile a.b 0 = field os.profile b.b 0).trans g.arg.symm)
    | ⟨1,_⟩ => exact h.value.trans ((by rw [same] : field os.profile a.b 8 = field os.profile b.b 8).trans g.value.symm)
    | ⟨2,_⟩ => exact h.cap.trans ((by rw [same] : field os.profile a.b 16 = field os.profile b.b 16).trans g.cap.symm)
    | ⟨3,_⟩ => exact h.out.trans ((by rw [same] : field os.profile a.b 32 = field os.profile b.b 32).trans g.out.symm)
  · rw [h.link,g.link,resume]
  · rw [h.cap,g.cap,h.available,g.available]
  · rw [h.arg,g.arg,h.idWord,g.idWord]
  · rw [h.value,g.value,h.valueWord,g.valueWord]

end Quic.TPWrite.ARM64
