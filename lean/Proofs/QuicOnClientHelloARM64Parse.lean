import Proofs.QuicOnClientHelloParsed
import Proofs.QuicOnClientHelloARM64HeaderRun
import Proofs.QuicOnClientHelloARM64HeaderCost
import Proofs.QuicOnClientHelloARM64Walk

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

def blockLog (p : Profile) (b : Buffers) (α : Type) :
    HeaderDecision → List (Observation (MatchLog α))
  | .reject _ => []
  | .scan n values exts =>
    (setupLog b).map Observation.step ++
      (walker p b α).log (exts.length/4) (extensionStart b n) (41+n) (initialOffers values) exts

def parseLog (p : Profile) (b : Buffers) (α : Type) (path : HeaderPath) (choice : HeaderDecision) :=
  headerLog p b (MatcherLogs α) path ++ blockLog p b α choice

theorem parsePublic {c d : Context} {left right : HeaderDecision}
    (same : PublicDecision c d left right) (p : Profile) (b : Buffers) (α : Type) (path : HeaderPath) :
    parseLog p b α path left = parseLog p b α path right := by
  cases same with
  | reject => rfl
  | scan n values block =>
    simp only [parseLog,blockLog,block.size]
    rw [Walker.paired _ (walkerPublic p b α) block (initialPublic c d values)]

theorem parseCost {α : Type} {wire : Wire} {path : HeaderPath} {choice : HeaderDecision}
    (plan : Front wire path choice) (p : Profile) (b : Buffers) (count : α → Nat) :
    cost (matchCharge count) (parseLog p b α path choice) ≤ 136*wire.length + 680 := by
  have size := plan.size
  have pre : cost (matchCharge count) (headerLog p b (MatcherLogs α) path) ≤
      24*path.suiteBytes + 512 := headerCost p b path (protocolCharge (signatureCharge count))
  rw [parseLog,costAppend]
  cases choice with
  | reject code =>
    rw [show cost (matchCharge count) (blockLog p b α (.reject code)) = 0 from rfl]
    omega
  | scan n values exts =>
    have sizeEq := plan.scan.1
    have small : (setupLog b).length ≤ 4 := Nat.le_of_ble_eq_true rfl
    have bound := Walker.bound _ (walkerBound p b count) (exts.length/4)
      (extensionStart b n) (41+n) (initialOffers values) exts
    rw [blockLog,costAppend,costSteps]
    omega

def Parsed (a : Invocation os) (t : Arm64.State) (ptr : Address) : Except Nat Offers → Prop
  | .error code => Rejected a t code
  | .ok q => ScanAt a t 1868 q ptr

theorem parseRun (e : Loaded l a) (room : a.b.lengthRoom)
    (z : DecoderImage a) (y : Octet.DecoderImage a) (ap : ProtocolImage a) (sig : SignatureImage a)
    (rest : Children Arm64.State) {path : HeaderPath} {choice : HeaderDecision}
    (plan : Front (incomingWire a.b (bytes a.initial.mem)) path choice) :
    ∃ t, Route engine os.profile a.b (matcherChildren a rest)
      (parseLog os.profile a.b rest.Log path choice) a.initial t ∧
      Parsed a t (HeaderDecision.position a.b choice) (parse (incomingWire a.b (bytes a.initial.mem))) := by
  obtain ⟨u,pre,done⟩ := headerRun e room z y (protocolChildren a (signatureChildren a rest)) plan
  rw [parseLog]
  cases choice with
  | reject code =>
    rw [blockLog,List.append_nil,plan.reject]
    rw [HeaderResult] at done
    exact ⟨u,pre,done.1,done.2.1,fun v miss _ => done.2.2.2 v miss⟩
  | scan n values exts =>
    rw [HeaderResult] at done
    obtain ⟨v,first,start⟩ := setup e (matcherChildren a rest) (values := values) done
    obtain ⟨t,walk,result⟩ := walkRun e room z y ap sig rest (exts.length/4)
      (Nat.le_refl _) start (extensionOffset _ _) (by simp [initialOffers,ShareFits])
    rw [blockLog,plan.scan.2,HeaderDecision.position]
    refine ⟨t,pre.append (first.append walk),?_⟩
    change Parsed a t _ (Quic.OnClientHello.decode (scan (exts.length/4) (41+n) (initialOffers values) exts))
    cases eq : scan (exts.length/4) (41+n) (initialOffers values) exts <;>
      rw [eq] at result <;> exact result

end Quic.OnClientHello.ARM64
