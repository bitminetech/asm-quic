import Proofs.QuicCryptoOutARM64Send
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
set_option maxHeartbeats 550000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem Transfer.offset (e : Loaded load a) (k : Transfer a s) :
    Quic.TlsAppend.ARM64.offsetWord (guest a s) = 0 := by
  change s.mem.read64 ((reg s 2) + 8) = 0
  rw [k.desc]
  have hi := e.geometry.descriptorCells.2.1
  exact (read_word _ _ hi.fit).trans k.args.offset

theorem Transfer.stack (k : Transfer a s) : s.sp = a.b.childSP os.profile := by
  rw [k.sp,frame_eq _ os,Buffers.childSP]
  rw [show os.profile.stack = 0 by cases os <;> rfl];bv_omega

theorem Transfer.reads (e : Loaded load a) (k : Transfer a s) :
    (s.mem.read64 (a.b.state + BitVec.ofNat 64 a.x.request.transcript)).toNat = a.x.used ∧
    (s.mem.read64 (a.b.descriptor os.profile)).toNat = a.x.request.count := by
  have used := k.args.used e.geometry e.input (extentBound e)
  have lo := e.geometry.descriptorCells.1
  have current : s.mem.read64 (a.b.state + BitVec.ofNat 64 a.x.request.transcript) = BitVec.ofNat 64 a.x.used :=
    (read_word _ _ used.fit).trans used.value
  have len : s.mem.read64 (a.b.descriptor os.profile) = BitVec.ofNat 64 a.x.request.count :=
    (read_word _ _ lo.fit).trans k.args.count
  have small : a.x.used < 2^64 := Quic.StreamDropRx.readLE_bound _ _ 8
  rw [current,len,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt (count_lt e)]
  exact ⟨rfl,rfl⟩

attribute [local irreducible] Input.used HeapAlloc.readLE

theorem Transfer.bodyKey (e : Loaded load a) (k : Transfer a s) (l : Load os.profile)
    (call : l.actualCall = a.calls.append.actualCall) :
    Quic.TlsAppend.ARM64.key l (Quic.TlsAppend.ARM64.afterPrefix (guest a s)) =
      {a.b.appendKey os.profile a.x.request a.x.used with entry := l.actualEntry, sourceBase := none} := by
  have ret : TlsAppend.continuation l = a.b.resume os.profile .append := by
    have h : TlsAppend.continuation a.calls.append = a.b.resume os.profile .append :=
      Registered.resume e.link e.located e.incoming.1 .append
    unfold TlsAppend.continuation
    rw [call];exact h
  obtain ⟨used,len⟩ := k.reads e
  change (⟨l.actualEntry,TlsAppend.continuation l,reg s 0,reg s 1 + Quic.TlsAppend.ARM64.offsetWord (guest a s),
    reg s 2,s.sp,a.b.msgSize,(s.mem.read64 (reg s 0)).toNat,
    (s.mem.read64 (reg s 2)).toNat,none,0⟩ : TlsAppend.Public) = _
  rw [ret,k.offset e,show ∀ x : Address, x+0=x from fun _ => BitVec.add_zero _,
    k.state,k.msg,k.desc,k.stack,used,len]
  simp only [Buffers.appendKey,guest,Quic.TlsAppend.ARM64.afterPrefix]

theorem Transfer.key (e : Loaded load a) (k : Transfer a s) :
    Quic.TlsAppend.ARM64.alignedKey (os := tlsOS os) (tlsLoad os a.calls.append) (guest a s) =
      a.b.appendKey os.profile a.x.request a.x.used := by
  have raw := k.bodyKey e a.calls.append rfl
  suffices ({Quic.TlsAppend.ARM64.key a.calls.append (Quic.TlsAppend.ARM64.afterPrefix (guest a s)) with
    extent := (Quic.TlsAppend.ARM64.offsetWord (guest a s)).toNat + a.b.msgSize,
    sourceBase := some (reg s 1), sourceOffset := (Quic.TlsAppend.ARM64.offsetWord (guest a s)).toNat} : TlsAppend.Public) = a.b.appendKey os.profile a.x.request a.x.used by cases os <;> exact this
  rw [raw,k.offset e,k.msg,← e.located.append]
  simp [Buffers.appendKey]

end Quic.CryptoOut.ARM64
