import Proofs.QuicOnCRJourney
import Proofs.QuicOnCRRISCV64Check
import Proofs.QuicOnCRRISCV64Offsets
import Proofs.QuicOnCRRISCV64Read
import Proofs.QuicOnCRRISCV64Field
import Proofs.QuicOnCRRISCV64Advance
import Proofs.QuicOnCRRISCV64Mask
import Proofs.QuicOnCRRISCV64Parity
import Proofs.QuicOnCRRISCV64Control
noncomputable section
namespace Quic.OnCR.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnCR.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


variable {other : Bytes} {x y : Point} {es : List Event}

theorem executeHop (e : Loaded load a) (h : Hop a.b (wire a) other x y) :
    Follow a load x y := by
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
    (fits : off + width ≤ 342) (positive : 0 < width) :
    inside (a.b.code .linuxRV) (a.b.entry + BitVec.ofNat 64 off) width := by
  apply Quic.HeapAlloc.Registered.inside_offset (d := off) e.geometry.code _ positive
  exact fits

theorem noData (e : Loaded load a) (off width : Nat)
    (fits : off + width ≤ 342) (positive : 0 < width) :
    Registered.permitted .linuxRV a.b ⟨a.b.entry + BitVec.ofNat 64 off, width, []⟩ :=
  ⟨fetchIsInside e off width fits positive,by simp⟩

theorem byteRead (e : Loaded load a) (off width : Nat)
    (fits : off + width ≤ 342) (positive : 0 < width) (i : Nat) (hi : i < a.b.stop) :
    Registered.permitted .linuxRV a.b
      ⟨a.b.entry + BitVec.ofNat 64 off, width, [(.read,ptr a.b i,1)]⟩ := by
  refine ⟨fetchIsInside e off width fits positive,?_⟩
  intro v hv
  rcases List.mem_singleton.mp hv with rfl
  exact .inr (.inl (payload e hi))

theorem safeHop (e : Loaded load a) (h : Hop a.b (wire a) other x y) :
    Safe .linuxRV a.b (events a.b x) := by
  cases h with
  | start h0 h1 =>
    exact Safe.cons (noData e 4 4 (by decide) (by decide)) <|
      Safe.nil
  | @context c h0 =>
    have bound0 := h0.1
    exact Safe.cons (noData e 8 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 12 4 (by decide) (by decide) (a.b.first) (by omega)) <|
      Safe.cons (noData e 16 4 (by decide) (by decide)) <|
      Safe.cons (noData e 20 4 (by decide) (by decide)) <|
      Safe.nil
  | badContext =>
    exact Safe.cons (noData e 24 4 (by decide) (by decide)) <|
      Safe.nil
  | size h0 h1 h2 =>
    exact Safe.cons (noData e 28 4 (by decide) (by decide)) <|
      Safe.cons (noData e 30 2 (by decide) (by decide)) <|
      Safe.cons (noData e 32 4 (by decide) (by decide)) <|
      Safe.cons (noData e 36 4 (by decide) (by decide)) <|
      Safe.nil
  | @length i base v h h0 h1 h2 =>
    have bound0 := h2.1
    exact Safe.cons (noData e 40 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 44 4 (by decide) (by decide) (i) (by omega)) <|
      Safe.cons (noData e 48 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 50 4 (by decide) (by decide) (i+1) (by omega)) <|
      Safe.cons (noData e 54 2 (by decide) (by decide)) <|
      Safe.cons (noData e 56 4 (by decide) (by decide)) <|
      Safe.cons (noData e 58 4 (by decide) (by decide)) <|
      Safe.nil
  | exactLen h0 h1 =>
    exact Safe.cons (noData e 62 4 (by decide) (by decide)) <|
      Safe.nil
  | trailing =>
    exact Safe.cons (noData e 66 2 (by decide) (by decide)) <|
      Safe.nil
  | ready =>
    exact Safe.cons (noData e 68 4 (by decide) (by decide)) <|
      Safe.cons (noData e 70 2 (by decide) (by decide)) <|
      Safe.nil
  | loop h0 h1 =>
    exact Safe.cons (noData e 72 4 (by decide) (by decide)) <|
      Safe.nil
  | test h0 h1 =>
    exact Safe.cons (noData e 76 4 (by decide) (by decide)) <|
      Safe.cons (noData e 80 4 (by decide) (by decide)) <|
      Safe.nil
  | @field i z base v k d h0 h1 h2 h3 =>
    have bound0 := h2.1
    have bound1 := h3.1
    exact Safe.cons (noData e 84 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 88 4 (by decide) (by decide) (i) (by omega)) <|
      Safe.cons (noData e 92 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 94 4 (by decide) (by decide) (i+1) (by omega)) <|
      Safe.cons (noData e 98 2 (by decide) (by decide)) <|
      Safe.cons (noData e 100 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 104 4 (by decide) (by decide) (i+2) (by omega)) <|
      Safe.cons (noData e 108 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 110 4 (by decide) (by decide) (i+3) (by omega)) <|
      Safe.cons (noData e 114 2 (by decide) (by decide)) <|
      Safe.cons (noData e 116 4 (by decide) (by decide)) <|
      Safe.cons (noData e 118 4 (by decide) (by decide)) <|
      Safe.nil
  | skip h0 =>
    exact Safe.cons (noData e 122 4 (by decide) (by decide)) <|
      Safe.cons (noData e 126 4 (by decide) (by decide)) <|
      Safe.nil
  | beginScan =>
    exact Safe.cons (noData e 130 2 (by decide) (by decide)) <|
      Safe.nil
  | scan h0 h1 =>
    exact Safe.cons (noData e 132 4 (by decide) (by decide)) <|
      Safe.nil
  | @prior i z base v k n p u h0 h1 =>
    have bound0 := h1.1
    exact Safe.cons (noData e 136 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 140 4 (by decide) (by decide) (p) (by omega)) <|
      Safe.cons (noData e 144 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 146 4 (by decide) (by decide) (p+1) (by omega)) <|
      Safe.cons (noData e 150 2 (by decide) (by decide)) <|
      Safe.cons (noData e 152 4 (by decide) (by decide)) <|
      Safe.nil
  | @past i z base v k n p d h0 =>
    have bound0 := h0.1
    exact Safe.cons (noData e 156 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 160 4 (by decide) (by decide) (p+2) (by omega)) <|
      Safe.cons (noData e 164 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 166 4 (by decide) (by decide) (p+3) (by omega)) <|
      Safe.cons (noData e 170 2 (by decide) (by decide)) <|
      Safe.cons (noData e 172 4 (by decide) (by decide)) <|
      Safe.cons (noData e 174 2 (by decide) (by decide)) <|
      Safe.cons (noData e 176 4 (by decide) (by decide)) <|
      Safe.nil
  | place h0 =>
    exact Safe.cons (noData e 178 2 (by decide) (by decide)) <|
      Safe.cons (noData e 180 4 (by decide) (by decide)) <|
      Safe.nil
  | typeOf h0 =>
    exact Safe.cons (noData e 184 4 (by decide) (by decide)) <|
      Safe.cons (noData e 186 4 (by decide) (by decide)) <|
      Safe.nil
  | limit h0 =>
    exact Safe.cons (noData e 190 4 (by decide) (by decide)) <|
      Safe.cons (noData e 194 4 (by decide) (by decide)) <|
      Safe.nil
  | mask h0 =>
    exact Safe.cons (noData e 198 4 (by decide) (by decide)) <|
      Safe.cons (noData e 202 2 (by decide) (by decide)) <|
      Safe.cons (noData e 204 4 (by decide) (by decide)) <|
      Safe.cons (noData e 208 4 (by decide) (by decide)) <|
      Safe.cons (noData e 210 4 (by decide) (by decide)) <|
      Safe.cons (noData e 214 4 (by decide) (by decide)) <|
      Safe.cons (noData e 218 4 (by decide) (by decide)) <|
      Safe.cons (noData e 222 4 (by decide) (by decide)) <|
      Safe.nil
  | keep =>
    exact Safe.cons (noData e 226 2 (by decide) (by decide)) <|
      Safe.nil
  | sig h0 h1 =>
    exact Safe.cons (noData e 228 4 (by decide) (by decide)) <|
      Safe.cons (noData e 232 4 (by decide) (by decide)) <|
      Safe.cons (noData e 236 4 (by decide) (by decide)) <|
      Safe.nil
  | @sigLen i z base n h h0 =>
    have bound0 := h0.1
    exact Safe.cons (noData e 240 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 244 4 (by decide) (by decide) (i+4) (by omega)) <|
      Safe.cons (noData e 248 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 250 4 (by decide) (by decide) (i+5) (by omega)) <|
      Safe.cons (noData e 254 2 (by decide) (by decide)) <|
      Safe.cons (noData e 256 4 (by decide) (by decide)) <|
      Safe.cons (noData e 260 4 (by decide) (by decide)) <|
      Safe.nil
  | sigCheck h0 h1 h2 =>
    exact Safe.cons (noData e 264 4 (by decide) (by decide)) <|
      Safe.cons (noData e 268 4 (by decide) (by decide)) <|
      Safe.cons (noData e 270 4 (by decide) (by decide)) <|
      Safe.nil
  | miss =>
    exact Safe.cons (noData e 274 4 (by decide) (by decide)) <|
      Safe.nil
  | @scheme z base n p u h0 =>
    have bound0 := h0.1
    exact Safe.cons (noData e 278 4 (by decide) (by decide)) <|
      Safe.cons (byteRead e 282 4 (by decide) (by decide) (p) (by omega)) <|
      Safe.cons (noData e 286 2 (by decide) (by decide)) <|
      Safe.cons (byteRead e 288 4 (by decide) (by decide) (p+1) (by omega)) <|
      Safe.cons (noData e 292 4 (by decide) (by decide)) <|
      Safe.cons (noData e 294 4 (by decide) (by decide)) <|
      Safe.cons (noData e 298 4 (by decide) (by decide)) <|
      Safe.nil
  | more h0 h1 =>
    exact Safe.cons (noData e 302 2 (by decide) (by decide)) <|
      Safe.cons (noData e 304 4 (by decide) (by decide)) <|
      Safe.nil
  | last =>
    exact Safe.cons (noData e 308 4 (by decide) (by decide)) <|
      Safe.nil
  | found =>
    exact Safe.cons (noData e 310 2 (by decide) (by decide)) <|
      Safe.cons (noData e 312 4 (by decide) (by decide)) <|
      Safe.nil
  | duplicate =>
    exact Safe.cons (noData e 314 4 (by decide) (by decide)) <|
      Safe.nil
  | next =>
    exact Safe.cons (noData e 318 2 (by decide) (by decide)) <|
      Safe.cons (noData e 320 4 (by decide) (by decide)) <|
      Safe.nil
  | complete h0 =>
    exact Safe.cons (noData e 322 2 (by decide) (by decide)) <|
      Safe.cons (noData e 324 4 (by decide) (by decide)) <|
      Safe.nil
  | reject =>
    exact Safe.cons (noData e 328 4 (by decide) (by decide)) <|
      Safe.nil

theorem executeItinerary (e : Loaded load a)
    (run : Itinerary (events a.b) a.b (wire a) other x y es) (start : Here a load x s) :
    ∃ t, Runs a es s t ∧ Here a load y t ∧ Safe .linuxRV a.b es := by
  induction run generalizing s with
  | step hop =>
    obtain ⟨_,path,last⟩ := executeHop e hop start
    exact ⟨_,path,last,safeHop e hop⟩
  | append _ _ left right =>
    obtain ⟨_,path,mid,hp⟩ := left start
    obtain ⟨_,rest,last,hr⟩ := right mid
    exact ⟨_,path.append rest,last,hp.append hr⟩

end Quic.OnCR.RISCV64
