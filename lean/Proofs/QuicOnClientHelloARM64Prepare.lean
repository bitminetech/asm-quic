import Proofs.QuicOnClientHelloARM64Decision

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
open Arm64
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

open Quic.Put24.Contract (Profile)
open Quic.TPRead (Context)

def message (a : Invocation os) := incomingWire a.b (bytes a.initial.mem)

def retry (a : Invocation os) := sentRetry a.b (bytes a.initial.mem)

def preparationLog (p : Profile) (b : Buffers) (α : Type) (sent : Bool) (wire : Wire)
    (path : HeaderPath) (head : HeaderDecision) :=
  parseLog p b α path head ++
    match parse wire with
    | .error _ => []
    | .ok q => (decisionLog p b sent q).map Observation.step

theorem preparePublic {c d : Context} {v w : Wire} {head other : HeaderDecision}
    (same : PublicMessage c d v w) (pair : PublicDecision c d head other)
    (p : Profile) (b : Buffers) (α : Type) (sent : Bool) (path : HeaderPath) :
    preparationLog p b α sent v path head = preparationLog p b α sent w path other := by
  rw [preparationLog,preparationLog,parsePublic pair]
  have matched := public_parse same
  generalize parse v = left at matched ⊢
  generalize parse w = right at matched ⊢
  cases matched with
  | rejected => rfl
  | accepted seen => simp only [decisionPublic seen]

theorem prepareCost {α : Type} {wire : Wire} {path : HeaderPath} {head : HeaderDecision}
    (plan : Front wire path head) (p : Profile) (b : Buffers) (sent : Bool) (count : α → Nat) :
    cost (matchCharge count) (preparationLog p b α sent wire path head) ≤ 136*wire.length + 874 := by
  have pre := parseCost plan p b count
  rw [preparationLog,costAppend]
  cases parse wire with
  | error code =>
    simp only [show cost (matchCharge count) [] = 0 from rfl]
    omega
  | ok q =>
    simp only [costSteps]
    have := decisionCost p b sent q
    omega

theorem prepareRun (e : Loaded l a) (room : a.b.lengthRoom)
    (z : DecoderImage a) (y : Octet.DecoderImage a) (ap : ProtocolImage a) (sig : SignatureImage a)
    (rest : Children Arm64.State) {path : HeaderPath} {head : HeaderDecision}
    (plan : Front (message a) path head) :
    ∃ t, Route engine os.profile a.b (matcherChildren a rest)
      (preparationLog os.profile a.b rest.Log (retry a) (message a) path head) a.initial t ∧
      Decided a t (HeaderDecision.position a.b head) (prepare (retry a) (message a)) := by
  obtain ⟨u,pre,ready⟩ := parseRun e room z y ap sig rest plan
  change Parsed a u _ (parse (message a)) at ready
  rw [preparationLog,prepare]
  cases parsed : parse (message a) with
  | error code =>
    rw [parsed] at ready
    simp only [List.append_nil]
    exact ⟨u,pre,ready⟩
  | ok q =>
    rw [parsed,Parsed] at ready
    obtain ⟨t,tail,done⟩ := decisionRun e (matcherChildren a rest) ready (parseFits parsed)
    exact ⟨t,pre.append tail,done⟩

end Quic.OnClientHello.ARM64
