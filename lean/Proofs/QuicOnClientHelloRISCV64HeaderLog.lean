import Proofs.QuicOnClientHelloFrontPublic
import Proofs.QuicOnClientHelloRISCV64BlockRun

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)

open Quic.OnEE (word_read)

def headerLog (b : Buffers) (α : Type) : HeaderPath → PrefixLog α
  | .short => (shortLog b).map Observation.step
  | .version => mismatchLog b (Sum (List Rd8.TraceEvent) α)
  | .random left => truncatedLog b (Sum (List Rd8.TraceEvent) α) (left < 32)
  | .session => nonemptySessionLog b α
  | .missingSize => shortSuiteLengthLog b α
  | .overlong => longSuiteListLog b α
  | .odd data => oddSuiteListLog b data α
  | .methods n body code => afterSuites b n body α ++ (prefixErrorLog b code).map Observation.step
  | .block n body tail =>
    afterSuites b n body α ++
    checkBlockLog b (blockStart b n) (Sum (List Rd8.TraceEvent) α) tail ++
    (prefixErrorLog b 306).map Observation.step
  | .ready data =>
    suitesLog b data α ++
    compressionLog b (cipherEnd b data.length) α [1,0] ++
    checkBlockLog b (blockStart b data.length) (Sum (List Rd8.TraceEvent) α) [0,0]

def HeaderResult (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) : HeaderDecision → Prop
  | .reject code => restores a t ∧ HasWord t 10 (BitVec.ofNat 64 code) ∧
      (∀ ctx retry prior, reference ctx retry prior (incomingWire a.b (bytes a a.initial)) = (code,prior)) ∧
      ∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
        bytes a t v.toNat = bytes a a.initial v.toNat
  | .scan n values exts =>
      PrefixAt l a t (extensionStart a.b n) (cipherMask 0 values) exts 456

theorem validHeaderLog (b : Buffers) (α : Type) {n : Nat} {body zs tail exts : Wire}
    (fit : n ≤ body.length) (count : OnClientHello.byte (body.drop n) = some (1,zs))
    (method : OnClientHello.byte zs = some (0,tail)) (block : exactList OnEE.word tail = some exts) :
    headerLog b α (.ready (body.take n)) =
      afterSuites b n body α ++
        checkBlockLog b (blockStart b n) (Sum (List Rd8.TraceEvent) α) tail := by
  have eq : (body.take n).length = n := by rw [List.length_take,Nat.min_eq_left fit]
  rw [headerLog,eq,afterSuites]
  change _ ++ compressionLog b (cipherEnd b n) α [1,0] ++ _ =
    _ ++ compressionLog b (cipherEnd b n) α (body.drop n) ++ _
  simp only [compressionLog,count,method,checkBlockLog,exactWord block]
  rfl

theorem validHeader (e : Loaded l a) (room : a.b.lengthRoom) (z : DecoderImage a)
    (y : Octet.DecoderImage a) (rest : Children RAMMachine)
    {n : Nat} {data exts : Wire} {values : List Nat}
    (head : Prefix (incomingWire a.b (bytes a a.initial)) n data exts) (parsed : pairs data = some values) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a rest))
      (headerLog a.b rest.Log (.ready data)) a.initial t ∧
      HeaderResult l a t (.scan n values exts) := by
  cases head with
  | read field sid size fit count method block =>
    obtain ⟨s,init,h⟩ := throughCompression e room z y rest field sid size fit parsed
    rw [goodCompression count method,CompressionResult] at h
    obtain ⟨t,run,done⟩ := checkBlock e z (Octet.decodedChildren a rest) h
    rw [block,BlockResult] at done
    rw [validHeaderLog a.b rest.Log fit count method block]
    exact ⟨_,init.append run,done⟩

end Quic.OnClientHello.RISCV64
