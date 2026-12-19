import Proofs.QuicTPReadRISCV64Iteration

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


variable {q q' : Pending} {y : Wire} {d : Invocation} {k : Load .linuxRV}

variable {handles : Pending → Nat → Prop} {rate : Nat}

theorem stopLoop (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (rest : Children RAMMachine) (layout : a.b = d.b)
    (ctx : PublicContext (peerContext a) (peerContext d))
    (steps : Iterates l k a d rest handles rate)
    (stop : Stops handles (peerContext a) q wire)
    (pub : PublicWire (peerContext a) (peerContext d) wire y)
    (start : erase q = erase q')
    (left : LoopAt l a s 66 cur wire q) (right : LoopAt k d t 66 cur y q') :
    ∃ log : List (Observation (Sum (List Quic.Vget.TraceEvent) rest.Log)), ∃ u u',
      Route engine .linuxRV a.b (decodedChildren a rest) log s u ∧
      Route engine .linuxRV d.b (decodedChildren d rest) log t u' ∧
      AtError l a u ∧ AtError k d u' ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge) log ≤ rate * wire.length + 288 := by
  induction stop generalizing s t y q' cur with
  | malformed bad missing =>
    obtain ⟨log,u,u',path,path',l₁,r₁,bound⟩ := rejectSuffix e f z w rest layout pub bad left right
      (fun empty => ⟨missing empty,by rw [← erased_seen start];exact missing empty⟩)
    exact ⟨log,u,u',path,path',⟨_,_,_,l₁⟩,⟨_,_,_,r₁⟩,fun charge => by have := bound charge;omega⟩
  | @rejected q wire key v xs ok kind failure =>
    obtain ⟨val,ys,ok',sz,value,_⟩ := matchingValue pub ok
    obtain ⟨log,u,u',path,path',l₁,r₁,bound⟩ := steps left right start pub ok ok' sz value kind
    have eq := erased_accept ctx start sz value
    rw [failure] at eq l₁
    cases b : accept (peerContext d) q' key val with
    | some _ => simp [b] at eq
    | none =>
      rw [b] at r₁
      refine ⟨log,u,u',path,path',l₁,r₁,?_⟩
      intro charge
      have := Nat.mul_le_mul_left rate (field_bound ok)
      rw [Nat.add_assoc,Nat.mul_add] at this
      have := bound charge
      omega
  | @next q wire key v xs next ok kind pass _ ih =>
    obtain ⟨val,ys,ok',sz,value,tail⟩ := matchingValue pub ok
    obtain ⟨log,u,u',path,path',l₁,r₁,bound⟩ := steps left right start pub ok ok' sz value kind
    have eq := erased_accept ctx start sz value
    rw [pass] at eq l₁
    cases b : accept (peerContext d) q' key val with
    | none => simp [b] at eq
    | some next' =>
      rw [b] at r₁
      simp only [b,Option.map_some,Option.some.injEq] at eq
      change LoopAt k d u' 66 (cursorAt d.b ys) ys next' at r₁
      have cursor : cursorAt d.b ys = cursorAt a.b xs := by
        rw [cursorAt,cursorAt,layout,tail.size]
      rw [cursor] at r₁
      obtain ⟨suffix,v₁,v₂,p₁,p₂,end₁,end₂,budget⟩ := ih tail eq l₁ r₁
      refine ⟨_,_,_,path.append p₁,path'.append p₂,end₁,end₂,?_⟩
      intro charge
      erw [costAppend]
      have := Nat.mul_le_mul_left rate (field_bound ok)
      rw [Nat.add_assoc,Nat.mul_add] at this
      have := bound charge
      have := budget charge
      omega

theorem stoppedRuns (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (rest : Children RAMMachine) (layout : a.b = d.b)
    (ctx : PublicContext (peerContext a) (peerContext d))
    (steps : Iterates l k a d rest handles rate)
    (pub : PublicWire (peerContext a) (peerContext d) (incomingWire a.b (bytes a a.initial)) (incomingWire d.b (bytes d d.initial)))
    (stop : Stops handles (peerContext a) {} (incomingWire a.b (bytes a a.initial))) :
    ∃ log t u, Rejected a rest log t ∧ Rejected d rest log u ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge) log ≤
        rate * (incomingWire a.b (bytes a a.initial)).length + 336 := by
  let ca := decodedChildren a rest
  let cd := decodedChildren d rest
  obtain ⟨x,p₀,l₀⟩ := loopStart e ca
  obtain ⟨y,q₀,r₀⟩ := loopStart f cd
  have start : d.b.start = a.b.start := by rw [layout]
  rw [start] at r₀
  obtain ⟨log,u,v,p₁,q₁,⟨_,_,_,l₂⟩,⟨_,_,_,r₂⟩,bound⟩ :=
    stopLoop e f z w rest layout ctx steps stop pub rfl l₀ r₀
  have bad := stop.failure
  have bad' := stop.other ctx (q' := {}) rfl pub
  unfold peerContext at bad bad'
  obtain ⟨t,p₃,abi,status,kept,eq⟩ := failure e ca l₂
  obtain ⟨t',q₃,abi',status',kept',eq'⟩ := failure f cd r₂
  have left : Route engine .linuxRV a.b ca (malformedLog a.b log) a.initial t :=
    (p₀.append p₁).append p₃
  have right : Route engine .linuxRV d.b cd (malformedLog d.b log) d.initial t' :=
    (q₀.append q₁).append q₃
  obtain ⟨first,unique⟩ := left.complete e.geometry.separate deterministic abi.1
  obtain ⟨first',unique'⟩ := right.complete f.geometry.separate deterministic abi'.1
  refine ⟨malformedLog a.b log,t,t',
    ⟨left,first,unique,abi,status,kept,by rw [outcome,reference,after,bad];exact ⟨rfl,eq⟩⟩,
    ⟨?_,first',unique',abi',status',kept',by rw [outcome,reference,after,bad'];exact ⟨rfl,eq'⟩⟩,?_⟩
  · rw [layout];exact right
  · intro charge
    apply Nat.le_trans (malformedCost (decoderCharge charge) a.b log)
    have := bound charge
    omega

theorem simpleRuns (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (rest : Children RAMMachine) (layout : a.b = d.b)
    (ctx : PublicContext (peerContext a) (peerContext d))
    (pub : PublicWire (peerContext a) (peerContext d) (incomingWire a.b (bytes a a.initial)) (incomingWire d.b (bytes d d.initial)))
    (stop : Stops simple (peerContext a) {} (incomingWire a.b (bytes a a.initial))) :
    ∃ log t u, Rejected a rest log t ∧ Rejected d rest log u ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge) log ≤
        158 * (incomingWire a.b (bytes a a.initial)).length + 336 :=
  stoppedRuns e f z w rest layout ctx (simpleSteps e f z w rest layout ctx) pub stop

end Quic.TPRead.RISCV64
