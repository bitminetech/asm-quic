import Proofs.QuicOnCRJourney
import Proofs.QuicOnCRX86Check
import Proofs.QuicOnCRX86Offsets
import Proofs.QuicOnCRX86Read
import Proofs.QuicOnCRX86Field
import Proofs.QuicOnCRX86Advance
import Proofs.QuicOnCRX86Mask
import Proofs.QuicOnCRX86Parity
import Proofs.QuicOnCRX86Control
namespace Quic.OnCR.X86_64

open X86
open Quic.Baseline Quic.OnCR.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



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
    (fits : off + width ≤ 470) (positive : 0 < width) :
    inside (a.b.code os.profile) (a.b.entry + BitVec.ofNat 64 off) width := by
  apply Quic.HeapAlloc.Registered.inside_offset (d := off) e.geometry.code _ positive
  rw [size]; exact fits

theorem noData (e : Loaded load a) (off width : Nat)
    (fits : off + width ≤ 470) (positive : 0 < width) :
    Registered.permitted os.profile a.b ⟨a.b.entry + BitVec.ofNat 64 off, width, []⟩ :=
  ⟨fetchIsInside e off width fits positive,by simp⟩

theorem byteRead (e : Loaded load a) (off width : Nat)
    (fits : off + width ≤ 470) (positive : 0 < width) (i : Nat) (hi : i < a.b.stop) :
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
    exact Safe.cons (noData e 9 3 (by decide) (by decide)) <|
      Safe.cons (noData e 12 6 (by decide) (by decide)) <|
      Safe.nil
  | @context c h0 =>
    have bound0 := h0.1
    exact Safe.cons (byteRead e 18 5 (by decide) (by decide) (a.b.first) (by omega)) <|
      Safe.cons (noData e 23 7 (by decide) (by decide)) <|
      Safe.cons (noData e 30 4 (by decide) (by decide)) <|
      Safe.cons (noData e 34 2 (by decide) (by decide)) <|
      Safe.nil
  | badContext =>
    exact Safe.cons (noData e 36 7 (by decide) (by decide)) <|
      Safe.nil
  | size h0 h1 h2 =>
    exact Safe.cons (noData e 43 3 (by decide) (by decide)) <|
      Safe.cons (noData e 46 4 (by decide) (by decide)) <|
      Safe.cons (noData e 50 3 (by decide) (by decide)) <|
      Safe.cons (noData e 53 4 (by decide) (by decide)) <|
      Safe.cons (noData e 57 3 (by decide) (by decide)) <|
      Safe.cons (noData e 60 6 (by decide) (by decide)) <|
      Safe.nil
  | @length i base v h h0 h1 h2 =>
    have bound0 := h2.1
    exact Safe.cons (byteRead e 66 5 (by decide) (by decide) (i) (by omega)) <|
      Safe.cons (noData e 71 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 75 6 (by decide) (by decide) (i+1) (by omega)) <|
      Safe.cons (noData e 81 3 (by decide) (by decide)) <|
      Safe.cons (noData e 84 3 (by decide) (by decide)) <|
      Safe.cons (noData e 87 3 (by decide) (by decide)) <|
      Safe.cons (noData e 90 6 (by decide) (by decide)) <|
      Safe.nil
  | exactLen h0 h1 =>
    exact Safe.cons (noData e 96 3 (by decide) (by decide)) <|
      Safe.cons (noData e 99 2 (by decide) (by decide)) <|
      Safe.nil
  | trailing =>
    exact Safe.cons (noData e 101 7 (by decide) (by decide)) <|
      Safe.nil
  | ready =>
    exact Safe.cons (noData e 108 3 (by decide) (by decide)) <|
      Safe.cons (noData e 111 3 (by decide) (by decide)) <|
      Safe.nil
  | loop h0 h1 =>
    exact Safe.cons (noData e 114 3 (by decide) (by decide)) <|
      Safe.cons (noData e 117 6 (by decide) (by decide)) <|
      Safe.nil
  | test h0 h1 =>
    exact Safe.cons (noData e 123 3 (by decide) (by decide)) <|
      Safe.cons (noData e 126 4 (by decide) (by decide)) <|
      Safe.cons (noData e 130 3 (by decide) (by decide)) <|
      Safe.cons (noData e 133 6 (by decide) (by decide)) <|
      Safe.nil
  | @field i z base v k d h0 h1 h2 h3 =>
    have bound0 := h2.1
    have bound1 := h3.1
    exact Safe.cons (byteRead e 139 5 (by decide) (by decide) (i) (by omega)) <|
      Safe.cons (noData e 144 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 148 6 (by decide) (by decide) (i+1) (by omega)) <|
      Safe.cons (noData e 154 3 (by decide) (by decide)) <|
      Safe.cons (byteRead e 157 6 (by decide) (by decide) (i+2) (by omega)) <|
      Safe.cons (noData e 163 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 167 6 (by decide) (by decide) (i+3) (by omega)) <|
      Safe.cons (noData e 173 3 (by decide) (by decide)) <|
      Safe.cons (noData e 176 3 (by decide) (by decide)) <|
      Safe.cons (noData e 179 3 (by decide) (by decide)) <|
      Safe.cons (noData e 182 6 (by decide) (by decide)) <|
      Safe.nil
  | skip h0 =>
    exact Safe.cons (noData e 188 6 (by decide) (by decide)) <|
      Safe.cons (noData e 194 6 (by decide) (by decide)) <|
      Safe.nil
  | beginScan =>
    exact Safe.cons (noData e 200 3 (by decide) (by decide)) <|
      Safe.nil
  | scan h0 h1 =>
    exact Safe.cons (noData e 203 3 (by decide) (by decide)) <|
      Safe.cons (noData e 206 2 (by decide) (by decide)) <|
      Safe.nil
  | @prior i z base v k n p u h0 h1 =>
    have bound0 := h1.1
    exact Safe.cons (byteRead e 208 5 (by decide) (by decide) (p) (by omega)) <|
      Safe.cons (noData e 213 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 217 6 (by decide) (by decide) (p+1) (by omega)) <|
      Safe.cons (noData e 223 3 (by decide) (by decide)) <|
      Safe.cons (noData e 226 3 (by decide) (by decide)) <|
      Safe.cons (noData e 229 6 (by decide) (by decide)) <|
      Safe.nil
  | @past i z base v k n p d h0 =>
    have bound0 := h0.1
    exact Safe.cons (byteRead e 235 6 (by decide) (by decide) (p+2) (by omega)) <|
      Safe.cons (noData e 241 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 245 6 (by decide) (by decide) (p+3) (by omega)) <|
      Safe.cons (noData e 251 3 (by decide) (by decide)) <|
      Safe.cons (noData e 254 3 (by decide) (by decide)) <|
      Safe.cons (noData e 257 4 (by decide) (by decide)) <|
      Safe.cons (noData e 261 2 (by decide) (by decide)) <|
      Safe.nil
  | place h0 =>
    exact Safe.cons (noData e 263 4 (by decide) (by decide)) <|
      Safe.cons (noData e 267 6 (by decide) (by decide)) <|
      Safe.nil
  | typeOf h0 =>
    exact Safe.cons (noData e 273 4 (by decide) (by decide)) <|
      Safe.cons (noData e 277 2 (by decide) (by decide)) <|
      Safe.nil
  | limit h0 =>
    exact Safe.cons (noData e 279 4 (by decide) (by decide)) <|
      Safe.cons (noData e 283 6 (by decide) (by decide)) <|
      Safe.nil
  | mask h0 =>
    exact Safe.cons (noData e 289 10 (by decide) (by decide)) <|
      Safe.cons (noData e 299 3 (by decide) (by decide)) <|
      Safe.cons (noData e 302 7 (by decide) (by decide)) <|
      Safe.cons (noData e 309 2 (by decide) (by decide)) <|
      Safe.nil
  | keep =>
    exact Safe.cons (noData e 311 2 (by decide) (by decide)) <|
      Safe.nil
  | sig h0 h1 =>
    exact Safe.cons (noData e 313 7 (by decide) (by decide)) <|
      Safe.cons (noData e 320 3 (by decide) (by decide)) <|
      Safe.cons (noData e 323 4 (by decide) (by decide)) <|
      Safe.cons (noData e 327 3 (by decide) (by decide)) <|
      Safe.cons (noData e 330 2 (by decide) (by decide)) <|
      Safe.nil
  | @sigLen i z base n h h0 =>
    have bound0 := h0.1
    exact Safe.cons (byteRead e 332 6 (by decide) (by decide) (i+4) (by omega)) <|
      Safe.cons (noData e 338 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 342 6 (by decide) (by decide) (i+5) (by omega)) <|
      Safe.cons (noData e 348 3 (by decide) (by decide)) <|
      Safe.cons (noData e 351 7 (by decide) (by decide)) <|
      Safe.cons (noData e 358 2 (by decide) (by decide)) <|
      Safe.nil
  | sigCheck h0 h1 h2 =>
    exact Safe.cons (noData e 360 3 (by decide) (by decide)) <|
      Safe.cons (noData e 363 4 (by decide) (by decide)) <|
      Safe.cons (noData e 367 3 (by decide) (by decide)) <|
      Safe.cons (noData e 370 3 (by decide) (by decide)) <|
      Safe.cons (noData e 373 2 (by decide) (by decide)) <|
      Safe.nil
  | miss =>
    exact Safe.cons (noData e 375 7 (by decide) (by decide)) <|
      Safe.nil
  | @scheme z base n p u h0 =>
    have bound0 := h0.1
    exact Safe.cons (byteRead e 382 5 (by decide) (by decide) (p) (by omega)) <|
      Safe.cons (noData e 387 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 391 6 (by decide) (by decide) (p+1) (by omega)) <|
      Safe.cons (noData e 397 3 (by decide) (by decide)) <|
      Safe.cons (noData e 400 7 (by decide) (by decide)) <|
      Safe.cons (noData e 407 2 (by decide) (by decide)) <|
      Safe.nil
  | more h0 h1 =>
    exact Safe.cons (noData e 409 4 (by decide) (by decide)) <|
      Safe.cons (noData e 413 3 (by decide) (by decide)) <|
      Safe.cons (noData e 416 2 (by decide) (by decide)) <|
      Safe.nil
  | last =>
    exact Safe.cons (noData e 418 2 (by decide) (by decide)) <|
      Safe.nil
  | found =>
    exact Safe.cons (noData e 420 7 (by decide) (by decide)) <|
      Safe.cons (noData e 427 2 (by decide) (by decide)) <|
      Safe.nil
  | duplicate =>
    exact Safe.cons (noData e 429 7 (by decide) (by decide)) <|
      Safe.nil
  | next =>
    exact Safe.cons (noData e 436 3 (by decide) (by decide)) <|
      Safe.cons (noData e 439 5 (by decide) (by decide)) <|
      Safe.nil
  | complete h0 =>
    exact Safe.cons (noData e 444 4 (by decide) (by decide)) <|
      Safe.cons (noData e 448 2 (by decide) (by decide)) <|
      Safe.nil
  | reject =>
    exact Safe.cons (noData e 450 7 (by decide) (by decide)) <|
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

end Quic.OnCR.X86_64
