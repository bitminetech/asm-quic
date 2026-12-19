import Proofs.QuicTPReadARM64CIDBinding
import Proofs.QuicTPReadCIDAccess

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}


structure CIDGrant (a : Invocation os) : Prop where
  code : ∀ k, CIDCode os.profile a.b (cidTail a.b) (cidResume k a.b)
  image : ∀ s, Framed a s → Quic.CidIs.ARM64.HasImage (a.b.child .cid) Quic.CidIs.ARM64.jumpWord s.mem
  tail : ∀ s, Framed a s → Quic.Equal.ARM64.HasImage (cidTail a.b) s.mem

theorem CIDArrived.certify (h : CIDArrived a s k cur last wire v q)
    (e : Loaded l a) (z : CIDGrant a)
    (allowed : k.allowed (peerContext a) = true) (small : v.length ≤ 20) :
    Quic.CidIs.ARM64.BaselineEntry (cidOS os) (cidCall a k) s := by
  have g := e.geometry
  have code := z.code k
  have key := h.keyEq e allowed small
  obtain ⟨linked,placed,target,ret⟩ := cidBinding e k
  have loan := g.cidLeases k code v.length (k.expected (peerContext a)).length
  rw [← key] at loan
  have osEq : os.profile = (cidOS os).profile := by cases os <;> rfl
  rw [osEq] at loan
  have own : Quic.CidIs.Registered.textSize os.profile = 52 := by cases os <;> rfl
  have other : Quic.Equal.Registered.activeBytes os.profile = 68 := by cases os <;> rfl
  have sep := code.primaryAway
  have base := code.primary
  have endSep := code.tailAway
  have endBase := code.tail
  rw [own] at sep base
  rw [other] at endSep endBase
  have ptr : s.readReg64 .x0 = a.b.slot os.profile := h.ptr
  have n : s.readReg64 .x1 = cell os.profile a.b (countOffset os.profile) := h.sizePtr
  have recPtr : s.readReg64 .x2 = Quic.Equal.address a.b.connection k.offset := h.record
  have out : s.readReg64 .x3 = cell os.profile a.b (resultOffset os.profile) := h.output
  have span : Quic.CidIs.ARM64.spanCount s ≤ 20 := by
    have count := (h.operands e allowed small).1
    unfold Quic.CidIs.ARM64.spanCount
    split <;> omega
  refine ⟨⟨⟨h.pc.trans placed.symm,h.live,?_,by decide +kernel,?_,?_,?_,?_⟩,linked,
    h.returning.trans ret.symm,?_,?_,?_,?_⟩,by rw [h.sp,g.fp_aligned],⟨[],loan⟩⟩
  · rw [placed];exact z.image s h.frame
  · rw [n]
    exact Framed.read e h.frame _ _ (.inr (.inr (g.frameRead (by cases os <;> decide) (by decide))))
  · rw [recPtr];exact Framed.read e h.frame _ _ (.inl (g.cidWord k))
  · rw [out];exact Framed.write e h.frame _ _ (.inr g.cidOutput)
  · rw [out,placed]
    exact fun _ hi _ hd => g.cidSeparate base sep hi hd
  · rw [target];exact z.tail s h.frame
  · intro i hi
    rw [ptr]
    exact Framed.read e h.frame _ _ (.inr (.inr (g.cidFirst (by omega))))
  · intro i hi
    rw [Quic.CidIs.ARM64.payload,recPtr]
    exact Framed.read e h.frame _ _ (.inl (g.cidSecond k (by omega)))
  · rw [out,target]
    exact fun _ hi _ hd => g.cidSeparate endBase endSep hi hd

end Quic.TPRead.ARM64
