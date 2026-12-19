import Proofs.QuicCryptoOutX86Key
import Proofs.QuicCryptoOutLeases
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
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem Transfer.suffix (e : Loaded load a) (k : Transfer a s) (sub : Load os.profile)
    (entry : sub.actualEntry = TlsAppend.atOffset a.calls.append.actualEntry (TlsAppend.prefixSize os.profile))
    (call : sub.actualCall = a.calls.append.actualCall) :
    Quic.TlsAppend.X86_64.key (tlsLoad os sub) (Quic.TlsAppend.X86_64.afterPrefix (guest a s)) =
      TlsAppend.suffixKey os.profile (a.b.key os.profile a.x) := by
  have raw := k.bodyKey e sub call
  rw [entry,←e.located.append] at raw
  suffices Quic.TlsAppend.X86_64.key sub (Quic.TlsAppend.X86_64.afterPrefix (guest a s)) = TlsAppend.suffixKey os.profile (a.b.key os.profile a.x) by cases os <;> exact this
  rw [raw]
  simp only [TlsAppend.suffixKey,Buffers.key,Buffers.appendKey,Nat.sub_zero]

theorem Transfer.resumeAddr (e : Loaded load a) :
    TlsAppend.continuation (tlsLoad os a.calls.append) = a.b.resume os.profile .append := by
  have h : TlsAppend.continuation a.calls.append = a.b.resume os.profile .append :=
    Registered.resume e.link e.located e.incoming.1 .append
  cases os <;> exact h

theorem tlsProfile (os : OS) : (tlsOS os).profile = os.profile := by cases os <;> rfl

theorem tlsEntry (os : OS) (l : Load os.profile) : (tlsLoad os l).actualEntry = l.actualEntry := by
  cases os <;> rfl

theorem tlsCall (os : OS) (l : Load os.profile) : (tlsLoad os l).actualCall = l.actualCall := by
  cases os <;> rfl

theorem subResume (e : Loaded load a) (sub : Load os.profile)
    (call : sub.actualCall = a.calls.append.actualCall) :
    TlsAppend.continuation (tlsLoad os sub) = a.b.resume os.profile .append := by
  rw [← Transfer.resumeAddr e,TlsAppend.continuation,TlsAppend.continuation,tlsCall,tlsCall,call]

end Quic.CryptoOut.X86_64
