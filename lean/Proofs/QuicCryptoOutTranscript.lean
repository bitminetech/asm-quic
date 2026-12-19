import Proofs.QuicCryptoOutLeases
import Proofs.QuicTlsAppendBaseline
import Proofs.QuicOnOpenStreamResults

namespace Quic.CryptoOut.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile Load)
open Quic.TlsAppend (atOffset countRegion destination dst)
open Quic.StreamFree.Registered (submem subvalid wordAt)

variable {p : Profile} {b : Buffers} {x : Input} {m n prior : Bytes}

def recorded (x : Input) : Bytes :=
  store (append x.prepared x.msg (x.request.transcript + 8) x.used x.request.count)
    x.request.transcript (x.used + x.request.count)

theorem transcriptFits (go : x.Proceed) : TlsAppend.fits x.used x.request.count := by
  have h := (x.enough_iff.mp go.1).1
  unfold TlsAppend.fits
  omega

structure Appended (p : Profile) (b : Buffers) (x : Input) (m n : Bytes) : Prop where
  count : wordAt n (b.tls x) = BitVec.ofNat 64 (x.used + x.request.count)
  copy : ∀ i < x.request.count,
    n (atOffset (dst (b.key p x)) i).toNat = m (atOffset b.msg i).toNat
  kept : ∀ v, ¬ (countRegion (b.key p x)).Contains v → ¬ (destination (b.key p x)).Contains v →
    n v.toNat = m v.toNat

theorem resultCount {q : Profile} (model : TlsAppend.Model q) (key : TlsAppend.Public)
    (s : model.State) (fits : TlsAppend.fits key.used key.count) :
    (TlsAppend.result model key s).2.1 = key.used + key.count := by
  unfold TlsAppend.result TlsAppend.reference
  rw [if_pos fits]

attribute [local irreducible] Input.used HeapAlloc.readLE

set_option maxHeartbeats 350000 in
theorem appendedOfRun {q : Profile} (model : TlsAppend.Model q)
    (eq : Equal (TlsAppend.requirements model))
    {l : Load q} {s t : model.State} {es : List TlsAppend.Access}
    (entry : model.entry l s) (run : model.run l s es t)
    (key : model.key l s = b.key p x) (go : x.Proceed)
    (before : ∀ v : Address, m v.toNat = UInt8.ofBitVec (model.byte s v))
    (after : ∀ v : Address, n v.toNat = UInt8.ofBitVec (model.byte t v))
    (word : model.word t (b.tls x) = wordAt n (b.tls x)) :
    model.abi l s t ∧ Appended p b x m n := by
  have fits : TlsAppend.fits (b.key p x).used (b.key p x).count := transcriptFits go
  have post : TlsAppend.OutputAgrees model (model.key l s) s t :=
    eq.referenceOutput.2 l s es t entry run
  have keep : TlsAppend.Frame model (model.key l s) s t :=
    (eq.memoryBounds l s es t entry run).2.1
  have cp : TlsAppend.fits (model.key l s).used (model.key l s).count →
      ∀ i < (model.key l s).count, model.byte t (atOffset (dst (model.key l s)) i) =
        model.byte s (atOffset (model.key l s).src i) :=
    eq.priorContentsIndependent l s es t entry run
  rw [key] at post keep cp
  refine ⟨eq.callingConvention.2 l s es t entry run,?_,?_,?_⟩
  · rw [← word]
    have hr := post.1
    rw [resultCount model (b.key p x) s fits] at hr
    exact hr
  · intro i hi
    rw [after,before,cp fits _ hi];rfl
  · intro v hc hd
    rw [after,before,keep.2 v hc hd]

theorem Geometry.sourceSafe (g : Geometry p b) {v : Address} (h : b.source.Contains v) :
    untouched p b v :=
  ⟨g.msg b.arena (by simp [Buffers.regions]) v h,
    fun hit => g.msg (b.stack p) (by simp [Buffers.regions]) v h
      (submem (Geometry.scratchStack p b) hit)⟩

theorem sourceMirror (g : Geometry p b) (a : Agrees b prior x)
    (keep : ∀ v : Address, untouched p b v → m v.toNat = prior v.toNat) :
    Mirror b.msgSize (view m b.msg) x.msg := by
  intro i hi
  have same := keep _ (g.sourceSafe (TlsAppend.inside_offset g.sourceValid hi))
  change m (atOffset b.msg i).toNat = prior (atOffset b.msg i).toNat at same
  rw [TlsAppend.offset_nat g.sourceValid hi] at same
  exact same.trans (a.source i hi)

theorem Appended.countLE (h : Appended p b x m n) (go : x.Proceed) (l : Leases p b x) :
    readLE (view n b.state) x.request.transcript 8 =
    readLE (recorded x) x.request.transcript 8 := by
  have fit : x.used + x.request.count < 2^64 :=
    Nat.lt_of_le_of_lt (x.enough_iff.mp go.1).1 (by decide)
  rw [read_view,←l.pos,recorded,stored _ _ _ fit]
  have w := congrArg BitVec.toNat h.count
  change (BitVec.ofNat 64 (readLE n (b.tls x).toNat 8)).toNat = _ at w
  rwa [BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show readLE n (b.tls x).toNat 8 < 2^64 from StreamDropRx.readLE_bound _ _ 8),
      Nat.mod_eq_of_lt fit] at w

end Quic.CryptoOut.Registered
