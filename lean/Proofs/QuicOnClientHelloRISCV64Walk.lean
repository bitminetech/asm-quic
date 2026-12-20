import Proofs.QuicOnClientHelloWalk
import Proofs.QuicOnClientHelloRISCV64Visit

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
open Quic.OnEE (extension extension_size malformed)

def walker (p : Profile) (b : Buffers) (α : Type) : Walker α where
  stop := (gateLog b).map Observation.step
  broken cur n := malformedLog b cur n (Sum (List Rd8.TraceEvent) (MatcherLogs α))
  visit cur off q tag v := visitLog p b cur off q tag v α

theorem walkerPublic (p : Profile) (b : Buffers) (α : Type) : (walker p b α).Public :=
  fun same seen cur off => visitPublic same seen p b cur off α

theorem walkerBound {α : Type} (p : Profile) (b : Buffers) (count : α → Nat) :
    (walker p b α).Bounded count := by
  refine ⟨?_,fun cur n => malformedCost b cur n
    (octetCharge (protocolCharge (signatureCharge count))),fun cur off q tag v =>
      visitCost p b cur off q tag v count⟩
  simp only [walker,costSteps]
  exact Nat.le_of_ble_eq_true rfl

def Scanned (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) (ptr : Address) : Option Offers → Prop
  | none => Rejected a t malformed
  | some q => ScanAt l a t 1308 q ptr

theorem walkRun (e : Loaded l a) (room : a.b.lengthRoom)
    (z : DecoderImage a) (y : Octet.DecoderImage a) (ap : ProtocolImage a) (sig : SignatureImage a)
    (rest : Children RAMMachine) {off : Nat} (n : Nat) (fuel : xs.length / 4 ≤ n)
    (h : LoopAt l a s 458 cur xs q mark)
    (pos : cur = a.b.start + BitVec.ofNat 64 off) (fit : ShareFits off q.share) :
    ∃ t, Route engine .linuxRV a.b (matcherChildren a rest)
      ((walker .linuxRV a.b rest.Log).log n cur off q xs) s t ∧
      Scanned l a t (parameterMark n cur mark xs) (scan n off q xs) := by
  let octets := Octet.decodedChildren a (protocolChildren a (signatureChildren a rest))
  induction n generalizing xs off q cur mark s with
  | zero =>
    cases xs with
    | nil =>
      obtain ⟨t,run,done⟩ := gate e (matcherChildren a rest) h
      exact ⟨t,run,done.scan⟩
    | cons x xs =>
      have bad : extension (x::xs) = none := by
        cases eq : extension (x::xs) with
        | none => rfl
        | some info =>
          obtain ⟨tag,v,ys⟩ := info
          have := extension_size eq
          omega
      exact malformedExtension e z octets h (by simp) bad
  | succ n ih =>
    cases xs with
    | nil =>
      obtain ⟨t,run,done⟩ := gate e (matcherChildren a rest) h
      exact ⟨t,run,done.scan⟩
    | cons x xs =>
      rw [Walker.log,parameterMark,scan]
      cases read : extension (x::xs) with
      | none => exact malformedExtension e z octets h (by simp) read
      | some info =>
        obtain ⟨tag,v,ys⟩ := info
        have size := extension_size read
        obtain ⟨u,pre,done⟩ := visitExtension e room z y ap sig rest h pos fit read
        simp only [Option.bind_eq_bind,Option.bind_some]
        cases choice : offer q tag (off+4) v with
        | none =>
          rw [choice] at done
          simp only [List.append_nil]
          exact ⟨u,pre,done⟩
        | some next =>
          rw [choice] at done
          have valid := offerFits (fit.extend (Nat.le_add_right off 4)) choice
          obtain ⟨t,tail,finish⟩ := ih (xs := ys) (by omega) done (plusPayload pos v) valid
          exact ⟨t,pre.append tail,finish⟩

end Quic.OnClientHello.RISCV64
