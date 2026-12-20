import Proofs.QuicOnClientHelloFrontPublic
import Proofs.QuicOnClientHelloARM64BlockRun

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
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

open Quic.TPRead (Wire)

open Quic.OnEE (word_read)

def headerLog (p : Profile) (b : Buffers) (α : Type) : HeaderPath → PrefixLog α
  | .short => (shortLog p b).map Observation.step
  | .version => mismatchLog p b (Sum (List Rd8.TraceEvent) α)
  | .random left => truncatedLog p b (Sum (List Rd8.TraceEvent) α) (left < 32)
  | .session => nonemptySessionLog p b α
  | .missingSize => shortSuiteLengthLog p b α
  | .overlong => longSuiteListLog p b α
  | .odd data => oddSuiteListLog p b data α
  | .methods n body code => afterSuites p b n body α ++ (prefixErrorLog p b code).map Observation.step
  | .block n body tail =>
    afterSuites p b n body α ++
    checkBlockLog p b (blockStart b n) (Sum (List Rd8.TraceEvent) α) tail ++
    (prefixErrorLog p b 306).map Observation.step
  | .ready data =>
    suitesLog p b data α ++
    compressionLog p b (cipherEnd b data.length) α [1,0] ++
    checkBlockLog p b (blockStart b data.length) (Sum (List Rd8.TraceEvent) α) [0,0]

def HeaderResult (a : Invocation os) (t : Arm64.State) : HeaderDecision → Prop
  | .reject code => restores a t ∧ reg t 0 = BitVec.ofNat 64 code ∧
      (∀ ctx retry prior, reference ctx retry prior (incomingWire a.b (bytes a.initial.mem)) = (code,prior)) ∧
      ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
        bytes t.mem v.toNat = bytes a.initial.mem v.toNat
  | .scan n values exts =>
      PrefixAt a t (extensionStart a.b n) (cipherMask 0 values) exts 656

theorem validHeaderLog (p : Profile) (b : Buffers) (α : Type) {n : Nat} {body zs tail exts : Wire}
    (fit : n ≤ body.length) (count : OnClientHello.byte (body.drop n) = some (1,zs))
    (method : OnClientHello.byte zs = some (0,tail)) (block : exactList OnEE.word tail = some exts) :
    headerLog p b α (.ready (body.take n)) =
      afterSuites p b n body α ++
        checkBlockLog p b (blockStart b n) (Sum (List Rd8.TraceEvent) α) tail := by
  have eq : (body.take n).length = n := by rw [List.length_take,Nat.min_eq_left fit]
  rw [headerLog,eq,afterSuites]
  change _ ++ compressionLog p b (cipherEnd b n) α [1,0] ++ _ =
    _ ++ compressionLog p b (cipherEnd b n) α (body.drop n) ++ _
  simp only [compressionLog,count,method,checkBlockLog,exactWord block]
  rfl

theorem validHeader (e : Loaded l a) (room : a.b.lengthRoom) (z : DecoderImage a)
    (y : Octet.DecoderImage a) (rest : Children Arm64.State)
    {n : Nat} {data exts : Wire} {values : List Nat}
    (head : Prefix (incomingWire a.b (bytes a.initial.mem)) n data exts) (parsed : pairs data = some values) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest))
      (headerLog os.profile a.b rest.Log (.ready data)) a.initial t ∧
      HeaderResult a t (.scan n values exts) := by
  cases head with
  | read field sid size fit count method block =>
    obtain ⟨s,init,h⟩ := throughCompression e room z y rest field sid size fit parsed
    rw [goodCompression count method,CompressionResult] at h
    obtain ⟨t,run,done⟩ := checkBlock e z (Octet.decodedChildren a rest) h
    rw [block,BlockResult] at done
    rw [validHeaderLog os.profile a.b rest.Log fit count method block]
    exact ⟨_,init.append run,done⟩

end Quic.OnClientHello.ARM64
