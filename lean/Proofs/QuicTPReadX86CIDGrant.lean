import Proofs.QuicTPReadX86CIDBinding
import Proofs.QuicTPReadCIDAccess

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}


structure CIDGrant (a : Invocation os) : Prop where
  code : ∀ k, CIDCode os.profile a.b (cidTail a.b) (cidResume k a.b)
  image : ∀ s, Framed a s → Quic.CidIs.X86_64.HasImage (a.b.child .cid) s.mem
  tail : ∀ s, Framed a s → Quic.Equal.X86_64.HasImage (cidTail a.b) s.mem
  entry : canonical (a.b.child .cid) = true
  mismatch : canonical (Quic.Equal.address (a.b.child .cid) 29) = true
  target : canonical (cidTail a.b) = true
  loop : canonical (Quic.Equal.address (cidTail a.b) 9) = true
  exit : canonical (Quic.Equal.address (cidTail a.b) 38) = true

theorem CIDArrived.certify (h : CIDArrived a s k cur last wire v q)
    (e : Loaded l a) (z : CIDGrant a)
    (allowed : k.allowed (peerContext a) = true) (small : v.length ≤ 20) :
    Quic.CidIs.X86_64.BaselineEntry (cidOS os) (cidCall a k) s := by
  have g := e.geometry
  have code := z.code k
  have key := h.keyEq e allowed small
  obtain ⟨linked,placed,target,ret⟩ := cidBinding e k
  have loan := g.cidLeases k code v.length (k.expected (peerContext a)).length
  rw [← key] at loan
  have osEq : os.profile = (cidOS os).profile := by cases os <;> rfl
  rw [osEq] at loan
  have own : Quic.CidIs.Registered.textSize os.profile = 35 := by cases os <;> rfl
  have other : Quic.Equal.Registered.activeBytes os.profile = 68 := by cases os <;> rfl
  have sep := code.primaryAway
  have base := code.primary
  have endSep := code.tailAway
  have endBase := code.tail
  rw [own] at sep base
  rw [other] at endSep endBase
  have stk : os.profile.stack = 8 := by cases os <;> rfl
  refine ⟨⟨⟨h.pc.trans placed.symm,h.live,?_,?_,?_,?_,?_,?_⟩,linked,h.returning.trans ret.symm,
    ?_,?_,?_,?_⟩,by rw [h.sp,g.child_aligned,stk],⟨[],loan⟩⟩
  · rw [placed];exact z.image s h.frame
  · rw [placed];exact z.mismatch
  · rw [placed];exact z.target
  · rw [h.returning]
    exact (e.executable _ (g.site (d := cidOffset k + 5)
      (by rw [size os];cases k <;> decide))).2
  · rw [h.output,placed]
    exact fun _ hi _ hd => g.cidSeparate base sep hi hd
  · rw [h.output,h.sp]
    exact fun _ hi _ hd => g.cidReturnSeparate hi (by rw [stk];exact hd)
  · rw [target];exact z.tail s h.frame
  · rw [target];exact z.loop
  · rw [target];exact z.exit
  · rw [h.output,target]
    exact fun _ hi _ hd => g.cidSeparate endBase endSep hi hd

end Quic.TPRead.X86_64
