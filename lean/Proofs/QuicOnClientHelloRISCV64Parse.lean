import Proofs.QuicOnClientHelloParsed
import Proofs.QuicOnClientHelloRISCV64HeaderRun
import Proofs.QuicOnClientHelloRISCV64HeaderCost
import Proofs.QuicOnClientHelloRISCV64Walk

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

def blockLog (p : Profile) (b : Buffers) (α : Type) :
    HeaderDecision → List (Observation (MatchLog α))
  | .reject _ => []
  | .scan n values exts =>
    (setupLog b).map Observation.step ++
      (walker p b α).log (exts.length/4) (extensionStart b n) (41+n) (initialOffers values) exts

def parseLog (p : Profile) (b : Buffers) (α : Type) (path : HeaderPath) (choice : HeaderDecision) :=
  headerLog b (MatcherLogs α) path ++ blockLog p b α choice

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
  have pre : cost (matchCharge count) (headerLog b (MatcherLogs α) path) ≤
      24*path.suiteBytes + 512 := headerCost b path (protocolCharge (signatureCharge count))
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

def Parsed (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) (ptr : Address) : Except Nat Offers → Prop
  | .error code => Rejected a t code
  | .ok q => ScanAt l a t 1308 q ptr

theorem parseRun (e : Loaded l a) (room : a.b.lengthRoom)
    (z : DecoderImage a) (y : Octet.DecoderImage a) (ap : ProtocolImage a) (sig : SignatureImage a)
    (rest : Children RAMMachine) {path : HeaderPath} {choice : HeaderDecision}
    (plan : Front (incomingWire a.b (bytes a a.initial)) path choice) :
    ∃ t, Route engine .linuxRV a.b (matcherChildren a rest)
      (parseLog .linuxRV a.b rest.Log path choice) a.initial t ∧
      Parsed l a t (HeaderDecision.position a.b choice) (parse (incomingWire a.b (bytes a a.initial))) := by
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
    change Parsed l a t _ (Quic.OnClientHello.decode (scan (exts.length/4) (41+n) (initialOffers values) exts))
    cases eq : scan (exts.length/4) (41+n) (initialOffers values) exts <;>
      rw [eq] at result <;> exact result

end Quic.OnClientHello.RISCV64
