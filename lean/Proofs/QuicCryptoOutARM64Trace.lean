import Proofs.QuicCryptoOutARM64TLS
import Proofs.QuicCryptoOutARM64Calls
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
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {es fs : List TlsAppend.Access}

theorem appendUnique {u : State} (x : transition a .append s u)
    (y : transition a .append s t) : u = t := by
  obtain ⟨_,r,run,rfl⟩ := x
  obtain ⟨_,q,other,rfl⟩ := y
  obtain ⟨i,j,_,_,_,_,_,_,fi,rfl,_,_,_,fj,rfl,h,_⟩ := run
  obtain ⟨i',j',_,_,_,_,_,_,fi',rfl,_,_,_,fj',rfl,h',_⟩ := other
  have first := Option.some.inj (fi.symm.trans fi')
  subst i'
  have second := Option.some.inj (fj.symm.trans fj')
  subst j'
  exact (Quic.TlsAppend.ARM64.deterministic h h').2

theorem Transfer.appendPath (k : Transfer a s) (w : appendWitness a s t es) :
    Route engine os.profile a.b (children a) [.transcript es] s t := by
  have run : transition a .append s t := ⟨es,w.2⟩
  exact .call .append (congrArg some k.pc) run ⟨coverage_checked os,w⟩ (fun _ => appendUnique run)

theorem Transfer.invoke (e : Loaded load a) (k : Transfer a s) :
    ∃ es t, appendWitness a s t es := by
  have h := k.loaded e
  obtain ⟨es,t,run⟩ := (coverage_checked os).2.terminationAndBounds.1 (tlsLoad os a.calls.append) (guest a s) h
  exact ⟨es,t.cpu,h,t,run,rfl⟩

theorem Transfer.traceBound (e : Loaded load a) (k : Transfer a s) (w : appendWitness a s t es) :
    es.length ≤ 16 + 6 * a.x.request.count := by
  obtain ⟨h,u,run,_⟩ := w
  have le := (coverage_checked os).2.terminationAndBounds.2 (tlsLoad os a.calls.append) (guest a s) es u h run
  change es.length ≤ (TlsAppend.prefixSites (tlsOS os).profile).length +
    TlsAppend.workBound (tlsOS os).profile (Quic.TlsAppend.ARM64.alignedKey (os := tlsOS os) (tlsLoad os a.calls.append) (guest a s)).count at le
  rw [k.key e] at le
  cases os <;> change es.length ≤ 2 + (14 + 4 * a.x.request.count) at le <;> omega

theorem Transfer.sameTrace {b : Invocation os} {other : Load os.profile} {u v : State}
    (e : Loaded load a) (e' : Loaded other b) (k : Transfer a s) (k' : Transfer b u)
    (w : appendWitness a s t es) (w' : appendWitness b u v fs)
    (same : a.b = b.b) (pub : Public a.x b.x) : es = fs := by
  obtain ⟨h,z,run,_⟩ := w
  obtain ⟨h',z',run',_⟩ := w'
  apply (coverage_checked os).2.publicControlAndAddresses (tlsLoad os a.calls.append) (tlsLoad os b.calls.append)
    (guest a s) (guest b u) es fs z z' h h' run run'
  exact (k.key e).trans (by rw [same,pub.request,pub.used];exact (k'.key e').symm)

end Quic.CryptoOut.ARM64
