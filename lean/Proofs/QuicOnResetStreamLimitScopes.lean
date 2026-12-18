import Proofs.QuicOnResetStreamLimitWords

namespace Quic.OnResetStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.PeerStream.Registered (Agree)
open Quic.RxLimits (address)

variable {p : Profile} {b : Buffers} {m mem : Bytes} {v : Address}

structure LimitCell (r : Region) (v : Address) : Prop where
  hit : inside r v 8
  fit : v.toNat + 8 ≤ 2^64
  align : v.toNat % 8 = 0

theorem limitCell {r : Region} {n : Nat} (valid : r.Valid) (fit : inside r v n)
    (align : v.toNat % 8 = 0) (d : Nat) (bound : d + 8 ≤ n) (multiple : d % 8 = 0) :
    LimitCell r (address v d) := by
  have first := subvalid valid fit
  have hit := subinside fit (inside_offset first (d := d) (w := 8) bound (by decide))
  refine ⟨hit,subvalid valid hit,?_⟩
  have pos : (address v d).toNat = v.toNat + d :=
    offset_nat first (d := d) (w := 8) bound (by decide)
  rw [pos]
  omega

theorem limitBack (g : Geometry p b) :
    (b.code p).Contains (b.limitsResume p) := by
  unfold Buffers.limitsResume
  apply g.site
  change _ < (fetchImage p).length
  cases p <;> decide +kernel

theorem limitOutside (g : Geometry p b) :
    ¬ (b.limitsCode p).Contains (b.limitsResume p) :=
  (List.pairwise_cons.mp g.images_apart).1 _ (by simp) _ (limitBack g)

variable (r : Resources b m) (g : Geometry p b) (nz : (resolved r).offset ≠ 0)
include g nz

theorem streamCell (d : Nat) (hd : d ∈ [320,328,336]) :
    LimitCell b.arena (address (limitBuffers r).stream d) := by
  apply limitCell g.state (slotIn r g nz) (limitGeometry r g nz).streamAligned
  all_goals simp at hd; omega

theorem ownerCell (d : Nat) (hd : d ∈ [2128,2136]) :
    LimitCell b.arena (address (limitBuffers r).connection d) := by
  apply limitCell g.state (connIn r g nz) (limitGeometry r g nz).connectionAligned
  all_goals simp at hd; omega

theorem inputCell (d : Nat) (hd : d ∈ [0,8]) :
    LimitCell b.input (address (limitBuffers r).request d) := by
  apply limitCell g.event (receiveIn g) (limitGeometry r g nz).requestAligned
  all_goals simp at hd; omega

theorem limitRead (read : Address → Address)
    (access : ∀ x : Address, x.toNat + 8 ≤ 2^64 → read x = wordAt mem x)
    (req : InputSame b mem m)
    (same : Agree b.extent (view mem b.state) (resolved r).arena) :
    RxLimits.readState read (limitBuffers r) = (limitKey r p).state ∧
    RxLimits.readRequest read (limitBuffers r) = (limitKey r p).request := by
  constructor
  · refine Eq.trans ?_ (creditState r g nz same)
    unfold RxLimits.readState RxLimits.streamSeenOffset RxLimits.streamFinalOffset RxLimits.streamMaxOffset
      RxLimits.connectionSeenOffset RxLimits.connectionMaxOffset
    rw [access _ (streamCell r g nz 320 (by decide)).fit,
      access _ (streamCell r g nz 328 (by decide)).fit,
      access _ (streamCell r g nz 336 (by decide)).fit,
      access _ (ownerCell r g nz 2136 (by decide)).fit,
      access _ (ownerCell r g nz 2128 (by decide)).fit]
  · refine Eq.trans ?_ (req.declaredSize r g)
    unfold RxLimits.readRequest RxLimits.requestFinalOffset RxLimits.requestEndOffset
    rw [access _ (inputCell r g nz 0 (by decide)).fit,
      access _ (inputCell r g nz 8 (by decide)).fit]

end Quic.OnResetStream.Registered
