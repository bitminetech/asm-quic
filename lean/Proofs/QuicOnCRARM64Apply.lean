import Proofs.QuicOnCRJourney
import Proofs.QuicOnCRARM64Check
import Proofs.QuicOnCRARM64Offsets
import Proofs.QuicOnCRARM64Read
import Proofs.QuicOnCRARM64Field
import Proofs.QuicOnCRARM64Advance
import Proofs.QuicOnCRARM64Mask
import Proofs.QuicOnCRARM64Parity
import Proofs.QuicOnCRARM64Control
namespace Quic.OnCR.ARM64

open Arm64
open Quic.Baseline Quic.OnCR.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



variable {other : Bytes} {x y : Point} {es : List Event}

theorem executeHop (e : Loaded load a) (h : Hop a.b (wire a) other x y) :
    Follow a x y := by
  cases h with
  | start h0 h1 => exact doStart e h0 h1
  | context h0 => exact doContext e h0
  | badContext => exact doBadContext e
  | size h0 h1 h2 => exact doSize e h0 h1 h2
  | length h0 h1 h2 => exact doLength e h0 h1 h2
  | exactLen h0 h1 => exact doExactLen e h0 h1
  | trailing => exact doTrailing e
  | ready => exact doReady e
  | loop h0 h1 => exact doLoop e h0 h1
  | test h0 h1 => exact doTest e h0 h1
  | field h0 h1 h2 h3 => exact doField e h0 h1 h2 h3
  | skip h0 => exact doSkip e h0
  | beginScan => exact doBeginScan e
  | scan h0 h1 => exact doScan e h0 h1
  | prior h0 h1 => exact doPrior e h0 h1
  | past h0 => exact doPast e h0
  | place h0 => exact doPlace e h0
  | typeOf h0 => exact doTypeOf e h0
  | limit h0 => exact doLimit e h0
  | mask h0 => exact doMask e h0
  | keep => exact doKeep e
  | sig h0 h1 => exact doSig e h0 h1
  | sigLen h0 => exact doSigLen e h0
  | sigCheck h0 h1 h2 => exact doSigCheck e h0 h1 h2
  | miss => exact doMiss e
  | scheme h0 => exact doScheme e h0
  | more h0 h1 => exact doMore e h0 h1
  | last => exact doLast e
  | found => exact doFound e
  | duplicate => exact doDuplicate e
  | next => exact doNext e
  | complete h0 => exact doComplete e h0
  | reject => exact doReject e

theorem fetchIsInside (e : Loaded load a) (off width : Nat)
    (fits : off + width ≤ 480) (positive : 0 < width) :
    inside (a.b.code os.profile) (a.b.entry + BitVec.ofNat 64 off) width := by
  apply Quic.HeapAlloc.Registered.inside_offset (d := off) e.geometry.code _ positive
  rw [size]; exact fits

theorem noData (e : Loaded load a) (off width : Nat)
    (fits : off + width ≤ 480) (positive : 0 < width) :
    Registered.permitted os.profile a.b ⟨a.b.entry + BitVec.ofNat 64 off, width, []⟩ :=
  ⟨fetchIsInside e off width fits positive,by simp⟩

theorem byteRead (e : Loaded load a) (off width : Nat)
    (fits : off + width ≤ 480) (positive : 0 < width) (i : Nat) (hi : i < a.b.stop) :
    Registered.permitted os.profile a.b
      ⟨a.b.entry + BitVec.ofNat 64 off, width, [(.read,ptr a.b i,1)]⟩ := by
  refine ⟨fetchIsInside e off width fits positive,?_⟩
  intro v hv
  rcases List.mem_singleton.mp hv with rfl
  exact .inr (.inl (payload e hi))

theorem safeHop (e : Loaded load a) (h : Hop a.b (wire a) other x y) :
    Safe os.profile a.b (events a.b x) := by
  cases h with
  | start h0 h1 =>
    exact Safe.cons (noData e 8 4 (by decide) (by decide)) <|
      Safe.cons (noData e 12 4 (by decide) (by decide)) <|
      Safe.nil
  | @context c h0 =>
    have bound0 := h0.1
    exact Safe.cons (byteRead e 16 4 (by decide) (by decide) (a.b.first) (by omega)) <|
      Safe.cons (noData e 20 4 (by decide) (by decide)) <|
      Safe.cons (noData e 24 4 (by decide) (by decide)) <|
      Safe.cons (noData e 28 4 (by decide) (by decide)) <|
      Safe.nil
  | badContext =>
    exact Safe.cons (noData e 32 4 (by decide) (by decide)) <|
      Safe.nil
  | size h0 h1 h2 =>
    exact Safe.cons (noData e 36 4 (by decide) (by decide)) <|
      Safe.cons (noData e 40 4 (by decide) (by decide)) <|
      Safe.cons (noData e 44 4 (by decide) (by decide)) <|
      Safe.cons (noData e 48 4 (by decide) (by decide)) <|
      Safe.cons (noData e 52 4 (by decide) (by decide)) <|
      Safe.nil
  | @length i base v h h0 h1 h2 =>
    have bound0 := h2.1
    exact Safe.cons (byteRead e 56 4 (by decide) (by decide) (i) (by omega)) <|
      Safe.cons (noData e 60 4 (by decide) (by decide)) <|
      Safe.cons (noData e 64 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 68 4 (by decide) (by decide) (i+1) (by omega)) <|
      Safe.cons (noData e 72 4 (by decide) (by decide)) <|
      Safe.cons (noData e 76 4 (by decide) (by decide)) <|
      Safe.cons (noData e 80 4 (by decide) (by decide)) <|
      Safe.cons (noData e 84 4 (by decide) (by decide)) <|
      Safe.nil
  | exactLen h0 h1 =>
    exact Safe.cons (noData e 88 4 (by decide) (by decide)) <|
      Safe.cons (noData e 92 4 (by decide) (by decide)) <|
      Safe.nil
  | trailing =>
    exact Safe.cons (noData e 96 4 (by decide) (by decide)) <|
      Safe.nil
  | ready =>
    exact Safe.cons (noData e 100 4 (by decide) (by decide)) <|
      Safe.cons (noData e 104 4 (by decide) (by decide)) <|
      Safe.nil
  | loop h0 h1 =>
    exact Safe.cons (noData e 108 4 (by decide) (by decide)) <|
      Safe.cons (noData e 112 4 (by decide) (by decide)) <|
      Safe.nil
  | test h0 h1 =>
    exact Safe.cons (noData e 116 4 (by decide) (by decide)) <|
      Safe.cons (noData e 120 4 (by decide) (by decide)) <|
      Safe.cons (noData e 124 4 (by decide) (by decide)) <|
      Safe.nil
  | @field i z base v k d h0 h1 h2 h3 =>
    have bound0 := h2.1
    have bound1 := h3.1
    exact Safe.cons (byteRead e 128 4 (by decide) (by decide) (i) (by omega)) <|
      Safe.cons (noData e 132 4 (by decide) (by decide)) <|
      Safe.cons (noData e 136 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 140 4 (by decide) (by decide) (i+1) (by omega)) <|
      Safe.cons (noData e 144 4 (by decide) (by decide)) <|
      Safe.cons (noData e 148 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 152 4 (by decide) (by decide) (i+2) (by omega)) <|
      Safe.cons (noData e 156 4 (by decide) (by decide)) <|
      Safe.cons (noData e 160 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 164 4 (by decide) (by decide) (i+3) (by omega)) <|
      Safe.cons (noData e 168 4 (by decide) (by decide)) <|
      Safe.cons (noData e 172 4 (by decide) (by decide)) <|
      Safe.cons (noData e 176 4 (by decide) (by decide)) <|
      Safe.cons (noData e 180 4 (by decide) (by decide)) <|
      Safe.nil
  | skip h0 =>
    exact Safe.cons (noData e 184 4 (by decide) (by decide)) <|
      Safe.cons (noData e 188 4 (by decide) (by decide)) <|
      Safe.nil
  | beginScan =>
    exact Safe.cons (noData e 192 4 (by decide) (by decide)) <|
      Safe.nil
  | scan h0 h1 =>
    exact Safe.cons (noData e 196 4 (by decide) (by decide)) <|
      Safe.cons (noData e 200 4 (by decide) (by decide)) <|
      Safe.nil
  | @prior i z base v k n p u h0 h1 =>
    have bound0 := h1.1
    exact Safe.cons (byteRead e 204 4 (by decide) (by decide) (p) (by omega)) <|
      Safe.cons (noData e 208 4 (by decide) (by decide)) <|
      Safe.cons (noData e 212 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 216 4 (by decide) (by decide) (p+1) (by omega)) <|
      Safe.cons (noData e 220 4 (by decide) (by decide)) <|
      Safe.cons (noData e 224 4 (by decide) (by decide)) <|
      Safe.cons (noData e 228 4 (by decide) (by decide)) <|
      Safe.nil
  | @past i z base v k n p d h0 =>
    have bound0 := h0.1
    exact Safe.cons (noData e 232 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 236 4 (by decide) (by decide) (p+2) (by omega)) <|
      Safe.cons (noData e 240 4 (by decide) (by decide)) <|
      Safe.cons (noData e 244 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 248 4 (by decide) (by decide) (p+3) (by omega)) <|
      Safe.cons (noData e 252 4 (by decide) (by decide)) <|
      Safe.cons (noData e 256 4 (by decide) (by decide)) <|
      Safe.cons (noData e 260 4 (by decide) (by decide)) <|
      Safe.cons (noData e 264 4 (by decide) (by decide)) <|
      Safe.nil
  | place h0 =>
    exact Safe.cons (noData e 268 4 (by decide) (by decide)) <|
      Safe.cons (noData e 272 4 (by decide) (by decide)) <|
      Safe.nil
  | typeOf h0 =>
    exact Safe.cons (noData e 276 4 (by decide) (by decide)) <|
      Safe.cons (noData e 280 4 (by decide) (by decide)) <|
      Safe.nil
  | limit h0 =>
    exact Safe.cons (noData e 284 4 (by decide) (by decide)) <|
      Safe.cons (noData e 288 4 (by decide) (by decide)) <|
      Safe.nil
  | mask h0 =>
    exact Safe.cons (noData e 292 4 (by decide) (by decide)) <|
      Safe.cons (noData e 296 4 (by decide) (by decide)) <|
      Safe.cons (noData e 300 4 (by decide) (by decide)) <|
      Safe.cons (noData e 304 4 (by decide) (by decide)) <|
      Safe.cons (noData e 308 4 (by decide) (by decide)) <|
      Safe.cons (noData e 312 4 (by decide) (by decide)) <|
      Safe.cons (noData e 316 4 (by decide) (by decide)) <|
      Safe.nil
  | keep =>
    exact Safe.cons (noData e 320 4 (by decide) (by decide)) <|
      Safe.nil
  | sig h0 h1 =>
    exact Safe.cons (noData e 324 4 (by decide) (by decide)) <|
      Safe.cons (noData e 328 4 (by decide) (by decide)) <|
      Safe.cons (noData e 332 4 (by decide) (by decide)) <|
      Safe.cons (noData e 336 4 (by decide) (by decide)) <|
      Safe.nil
  | @sigLen i z base n h h0 =>
    have bound0 := h0.1
    exact Safe.cons (noData e 340 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 344 4 (by decide) (by decide) (i+4) (by omega)) <|
      Safe.cons (noData e 348 4 (by decide) (by decide)) <|
      Safe.cons (noData e 352 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 356 4 (by decide) (by decide) (i+5) (by omega)) <|
      Safe.cons (noData e 360 4 (by decide) (by decide)) <|
      Safe.cons (noData e 364 4 (by decide) (by decide)) <|
      Safe.cons (noData e 368 4 (by decide) (by decide)) <|
      Safe.nil
  | sigCheck h0 h1 h2 =>
    exact Safe.cons (noData e 372 4 (by decide) (by decide)) <|
      Safe.cons (noData e 376 4 (by decide) (by decide)) <|
      Safe.cons (noData e 380 4 (by decide) (by decide)) <|
      Safe.cons (noData e 384 4 (by decide) (by decide)) <|
      Safe.nil
  | miss =>
    exact Safe.cons (noData e 388 4 (by decide) (by decide)) <|
      Safe.nil
  | @scheme z base n p u h0 =>
    have bound0 := h0.1
    exact Safe.cons (byteRead e 392 4 (by decide) (by decide) (p) (by omega)) <|
      Safe.cons (noData e 396 4 (by decide) (by decide)) <|
      Safe.cons (noData e 400 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 404 4 (by decide) (by decide) (p+1) (by omega)) <|
      Safe.cons (noData e 408 4 (by decide) (by decide)) <|
      Safe.cons (noData e 412 4 (by decide) (by decide)) <|
      Safe.cons (noData e 416 4 (by decide) (by decide)) <|
      Safe.nil
  | more h0 h1 =>
    exact Safe.cons (noData e 420 4 (by decide) (by decide)) <|
      Safe.cons (noData e 424 4 (by decide) (by decide)) <|
      Safe.cons (noData e 428 4 (by decide) (by decide)) <|
      Safe.nil
  | last =>
    exact Safe.cons (noData e 432 4 (by decide) (by decide)) <|
      Safe.nil
  | found =>
    exact Safe.cons (noData e 436 4 (by decide) (by decide)) <|
      Safe.cons (noData e 440 4 (by decide) (by decide)) <|
      Safe.nil
  | duplicate =>
    exact Safe.cons (noData e 444 4 (by decide) (by decide)) <|
      Safe.nil
  | next =>
    exact Safe.cons (noData e 448 4 (by decide) (by decide)) <|
      Safe.cons (noData e 452 4 (by decide) (by decide)) <|
      Safe.nil
  | complete h0 =>
    exact Safe.cons (noData e 456 4 (by decide) (by decide)) <|
      Safe.cons (noData e 460 4 (by decide) (by decide)) <|
      Safe.nil
  | reject =>
    exact Safe.cons (noData e 464 4 (by decide) (by decide)) <|
      Safe.nil

theorem executeItinerary (e : Loaded load a)
    (run : Itinerary (events a.b) a.b (wire a) other x y es) (start : Here a x s) :
    ∃ t, Runs a es s t ∧ Here a y t ∧ Safe os.profile a.b es := by
  induction run generalizing s with
  | step hop =>
    obtain ⟨_,path,last⟩ := executeHop e hop start
    exact ⟨_,path,last,safeHop e hop⟩
  | append _ _ left right =>
    obtain ⟨_,path,mid,hp⟩ := left start
    obtain ⟨_,rest,last,hr⟩ := right mid
    exact ⟨_,path.append rest,last,hp.append hr⟩

end Quic.OnCR.ARM64
