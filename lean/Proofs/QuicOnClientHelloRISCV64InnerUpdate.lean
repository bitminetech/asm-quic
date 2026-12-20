import Proofs.QuicOnClientHelloRISCV64InnerFlag

noncomputable section
namespace Quic.OnClientHello.RISCV64.Inner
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
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

open Quic.Put24.Contract (Profile)

def updateLog (kind : OfferList) (p : Profile) (b : Buffers) (n : Nat) : List Event :=
  match kind with
  | .versions => versionCompareLog b ++ (if n = 772 then versionMarkLog b else [])
  | .groups =>
    ((firstGroupCompareLog b ++ (if n = 29 then firstGroupMarkLog b else [])) ++
      secondGroupCompareLog b) ++ (if n = 23 then secondGroupMarkLog b else [])

theorem updateEntry (kind : OfferList) (e : Loaded l a) (c : Children RAMMachine)
    (h : ElementAt l a s (afterField (element kind.header)) cur last xs ys q mark n) :
    ∃ t, Route engine .linuxRV a.b c ((updateLog kind .linuxRV a.b n).map Observation.step) s t ∧
      EntriesAt l a t (loopPC kind.header) cur last xs ys (kind.add q n) mark := by
  cases kind with
  | versions =>
    obtain ⟨u,test,ready⟩ := versionCompare e c h
    by_cases hit : n = 772
    · subst n
      rw [if_pos rfl] at ready
      obtain ⟨t,step,result⟩ := versionMark e c ready
      rw [updateLog,if_pos rfl,List.map_append,OfferList.versionHit]
      exact ⟨t,test.append step,result.entries⟩
    · rw [if_neg hit] at ready
      rw [updateLog,if_neg hit,List.append_nil,OfferList.versionMiss q hit]
      exact ⟨u,test,ready.entries⟩
  | groups =>
    obtain ⟨u,test,ready⟩ := firstGroupCompare e c h
    by_cases first : n = 29
    · subst n
      rw [if_pos rfl] at ready
      obtain ⟨v,step,more⟩ := firstGroupMark e c ready
      obtain ⟨t,next,result⟩ := secondGroupCompare e c more
      rw [if_neg (by decide)] at result
      rw [updateLog,if_pos rfl,if_neg (by decide),List.append_nil,List.map_append,
        List.map_append,OfferList.firstGroup]
      exact ⟨t,(test.append step).append next,result.entries⟩
    · rw [if_neg first] at ready
      obtain ⟨v,next,more⟩ := secondGroupCompare e c ready
      rw [updateLog,if_neg first,List.append_nil]
      by_cases second : n = 23
      · subst n
        rw [if_pos rfl] at more
        obtain ⟨t,step,result⟩ := secondGroupMark e c more
        rw [if_pos rfl,List.map_append,List.map_append,OfferList.secondGroup]
        exact ⟨t,(test.append next).append step,result.entries⟩
      · rw [if_neg second] at more
        rw [if_neg second,List.append_nil,List.map_append,OfferList.groupMiss q first second]
        exact ⟨v,test.append next,more.entries⟩

def listLog (kind : OfferList) (p : Profile) (b : Buffers) (α : Type) :
    Address → Wire → List (Observation (Sum (List Rd16.TraceEvent) α))
  | _, [] => (entryTestLog kind.header p b).map Observation.step
  | _, [_] => (oddLog kind.header p b).map Observation.step
  | cur, hi::lo::xs =>
    (elementLog kind.header p b cur α ++ (updateLog kind p b (suiteCode hi lo)).map Observation.step)
      ++ listLog kind p b α (cur+2) xs

def Offered (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) (last : Address) (ys : Wire)
    (mark : Address) : Option Offers → Prop
  | none => Rejected a t malformed
  | some q => LoopAt l a t 458 last ys q mark

theorem processList {s : RAMMachine} {cur : Address} {xs : Wire} {q : Offers}
    (kind : OfferList) (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h : EntriesAt l a s (loopPC kind.header) cur last xs ys q mark) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (listLog kind .linuxRV a.b rest.Log cur xs) s t ∧
      Offered l a t last ys mark ((pairs xs).map (fun vs => OfferList.record q vs kind)) := by
  match xs with
  | [] =>
    simp only [listLog,pairs,Option.map_some,OfferList.record_nil,Offered]
    exact endEntries kind.header e (decodedChildren a rest) h
  | [hi] =>
    simp only [listLog,pairs,Option.map_none,Offered]
    exact oddEntry kind.header e (decodedChildren a rest) h
  | hi::lo::tail =>
    obtain ⟨u,read,ready⟩ := readElement kind.header e z rest h
    obtain ⟨v,step,more⟩ := updateEntry kind e (decodedChildren a rest) ready
    obtain ⟨t,loop,done⟩ := processList kind e z rest more
    rw [listLog,pairsCons]
    refine ⟨t,(read.append step).append loop,?_⟩
    cases eq : pairs tail <;> simp only [eq,Option.map_some,Option.map_none,OfferList.record_cons] at done ⊢
    all_goals exact done
termination_by xs.length
decreasing_by simp; omega

end Quic.OnClientHello.RISCV64.Inner
