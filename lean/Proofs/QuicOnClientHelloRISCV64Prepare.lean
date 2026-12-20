import Proofs.QuicOnClientHelloRISCV64Decision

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
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

open Quic.Put24.Contract (Profile)
open Quic.TPRead (Context)

def message (a : Invocation) := incomingWire a.b (bytes a a.initial)

def retry (a : Invocation) := sentRetry a.b (bytes a a.initial)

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
    (rest : Children RAMMachine) {path : HeaderPath} {head : HeaderDecision}
    (plan : Front (message a) path head) :
    ∃ t, Route engine .linuxRV a.b (matcherChildren a rest)
      (preparationLog .linuxRV a.b rest.Log (retry a) (message a) path head) a.initial t ∧
      Decided l a t (HeaderDecision.position a.b head) (prepare (retry a) (message a)) := by
  obtain ⟨u,pre,ready⟩ := parseRun e room z y ap sig rest plan
  change Parsed l a u _ (parse (message a)) at ready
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

end Quic.OnClientHello.RISCV64
