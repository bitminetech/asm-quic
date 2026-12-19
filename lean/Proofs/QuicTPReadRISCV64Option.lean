import Proofs.QuicTPReadRISCV64Gates
import Proofs.QuicTPReadOption

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

def AtError (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) : Prop :=
  ∃ cur wire q, LoopAt l a s 1054 cur wire q

def optionLog (α : Type) (b : Buffers) (cur : Address) (wire : Wire)
    (key : Nat) (ok : Bool) : List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  knownLog α b cur wire key ++
    (if key = 12 then migrationLog b else preferredLog b).map Observation.step ++
    if ok then (if key = 12 then migrationPassLog b else preferredPassLog b).map Observation.step ++
      (resumeLoopLog b).map Observation.step else []

theorem optionLength {α : Type} (charge : α → Nat) (b : Buffers) (cur : Address)
    (wire : Wire) (key : Nat) (ok : Bool)
    (bound : cost (decoderCharge charge) (knownLog α b cur wire key) ≤ 311) :
    cost (decoderCharge charge) (optionLog α b cur wire key ok) ≤ 316 := by
  have length : (if key = 12 then migrationLog b else preferredLog b).length ≤ 2 := by
    split <;> simp [migrationLog,preferredLog]
  have pass : (if key = 12 then migrationPassLog b else preferredPassLog b).length = 1 := by
    split <;> rfl
  have next : (resumeLoopLog b).length = 2 := rfl
  rw [optionLog,costAppend,costAppend,costSteps]
  cases ok
  · change _ + 0 ≤ _
    omega
  · rw [if_pos rfl,costAppend,costSteps,costSteps]
    omega

theorem optionField (e : Loaded l a) (z : DecoderGrant a) (rest : Children RAMMachine)
    (h : LoopAt l a s 66 cur wire q) (ok : field wire = some (key,v,xs))
    (kind : key = 12 ∨ key = 13) (fresh : key ∉ q.seen) :
    let pass := optionOK (context (view (bytes a a.initial) a.b.connection)) key v
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
        (optionLog rest.Log a.b cur wire key pass) s t ∧
      (if pass then LoopAt l a t 66 (cursorAt a.b xs) xs {q with seen := key :: q.seen}
        else AtError l a t) ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (optionLog rest.Log a.b cur wire key pass) ≤ 316 := by
  dsimp only
  obtain ⟨u,first,body,id,n,path,mark,args,_,len,_,_,span,bound⟩ :=
    freshField e z rest h ok (by omega) fresh
  have keep := mark.note (by omega) fresh (by omega)
  have budget := fun charge => optionLength charge a.b cur wire key
    (optionOK (context (view (bytes a a.initial) a.b.connection)) key v) (bound charge)
  rcases kind with rfl|rfl
  · change LoopAt l a u 708 first body _ at keep
    obtain ⟨w,r₁,check,last⟩ := migrationCheck e (decodedChildren a rest) keep args.len args.finish
    have allowed : optionOK (context (view (bytes a a.initial) a.b.connection)) 12 v = true ↔ n.val = 0 := by
      simp [optionOK,len]
    by_cases pass : optionOK (context (view (bytes a a.initial) a.b.connection)) 12 v = true
    · rw [if_pos (allowed.mp pass)] at check
      obtain ⟨y,r₂,advance,next⟩ := migrationPass e (decodedChildren a rest) check last
      obtain ⟨t,r₃,done⟩ := resumeLoop e (decodedChildren a rest) advance next span.remaining
      rw [span.remaining.address] at done
      refine ⟨t,?_,by rw [if_pos pass];exact done,budget⟩
      rw [optionLog,if_pos pass]
      exact (path.append r₁).append (r₂.append r₃)
    · rw [if_neg (mt allowed.mpr pass)] at check
      refine ⟨w,?_,by rw [if_neg pass];exact ⟨_,_,_,check⟩,budget⟩
      rw [optionLog,if_neg pass,List.append_nil]
      exact path.append r₁
  · change LoopAt l a u 714 first body _ at keep
    obtain ⟨w,r₁,check,last⟩ := preferredCheck e (decodedChildren a rest) keep args.finish
    have allowed : optionOK (context (view (bytes a a.initial) a.b.connection)) 13 v = true ↔ (context (view (bytes a a.initial) a.b.connection)).server = false := by
      simp [optionOK]
    by_cases pass : optionOK (context (view (bytes a a.initial) a.b.connection)) 13 v = true
    · rw [if_pos (allowed.mp pass)] at check
      obtain ⟨y,r₂,advance,next⟩ := preferredPass e (decodedChildren a rest) check last
      obtain ⟨t,r₃,done⟩ := resumeLoop e (decodedChildren a rest) advance next span.remaining
      rw [span.remaining.address] at done
      refine ⟨t,?_,by rw [if_pos pass];exact done,budget⟩
      rw [optionLog,if_pos pass]
      exact (path.append r₁).append (r₂.append r₃)
    · rw [if_neg (mt allowed.mpr pass)] at check
      refine ⟨w,?_,by rw [if_neg pass];exact ⟨_,_,_,check⟩,budget⟩
      rw [optionLog,if_neg pass,List.append_nil]
      exact path.append r₁

def repeatedLog (α : Type) (b : Buffers) (cur : Address) (wire : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  fieldLog α b cur wire ++ (duplicateLog b).map Observation.step

theorem repeatedField (e : Loaded l a) (z : DecoderGrant a) (rest : Children RAMMachine)
    (h : LoopAt l a s 66 cur wire q) (ok : field wire = some (key,v,xs))
    (known : key ≤ 16) (duplicate : key ∈ q.seen) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
        (repeatedLog rest.Log a.b cur wire) s t ∧
      AtError l a t ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (repeatedLog rest.Log a.b cur wire) ≤ 298 := by
  obtain ⟨u,first,body,id,n,path,start,args,eq,_,_,_,_,bound⟩ := completeField e z rest h ok
  subst key
  rw [if_neg (Nat.not_lt.mpr known)] at start
  obtain ⟨t,r,check,_⟩ := checkDuplicate e (decodedChildren a rest) start args known
  rw [if_pos duplicate] at check
  refine ⟨_,path.append r,⟨_,_,_,check⟩,?_⟩
  intro charge
  rw [repeatedLog,costAppend,costSteps]
  have len : (duplicateLog a.b).length = 4 := rfl
  have := bound charge
  omega

end Quic.TPRead.RISCV64
