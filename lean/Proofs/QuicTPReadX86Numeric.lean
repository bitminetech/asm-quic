import Proofs.QuicTPReadX86ApplyLimit
import Proofs.QuicTPReadNumeric

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


variable {q q' : Pending} {y : Wire} {d : Invocation os} {k : Load os.profile}

variable {key : Nat} {v xs : Wire}

def numberLog (α : Type) (p : Profile) (b : Buffers) (cur : Address) (wire : Wire)
    (key : Nat) (v xs : Wire) (limits : Limits) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  let path := integerLog α p b cur wire key v xs
  match integerValue v with
  | none => path
  | some n =>
    let checked := (path ++ (findLog p b key).map Observation.step) ++
      (effectLog p b key n).map Observation.step
    match integer limits key n.val with
    | none => checked
    | some _ => checked ++ (resumeLoopLog p b).map Observation.step

theorem numberCost {α : Type} (charge : α → Nat) (p : Profile) (b : Buffers) (cur : Address)
    (wire : Wire) (key : Nat) (v xs : Wire) (limits : Limits) (kind : IntegerID key)
    (bound : cost (decoderCharge charge) (integerLog α p b cur wire key v xs) ≤ 451) :
    cost (decoderCharge charge) (numberLog α p b cur wire key v xs limits) ≤ 480 := by
  unfold numberLog
  cases integerValue v with
  | none => exact Nat.le_trans bound (by decide)
  | some n =>
    have := findLength p b key
    have := effectLength p b key n kind
    have back : (resumeLoopLog p b).length = 2 := rfl
    dsimp only
    cases integer limits key n.val
    · rw [costAppend,costAppend,costSteps,costSteps]
      omega
    · rw [costAppend,costAppend,costAppend,costSteps,costSteps,costSteps]
      omega

theorem numberField (e : Loaded l a) (z : DecoderGrant a) (rest : Children Cpu)
    (h : LoopAt a s 108 cur wire q) (ok : field wire = some (key,v,xs))
    (kind : IntegerID key) (fresh : key ∉ q.seen) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
        (numberLog rest.Log os.profile a.b cur wire key v xs q.limits) s t ∧
      AfterField a t xs (accept (peerContext a) q key v) ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (numberLog rest.Log os.profile a.b cur wire key v xs q.limits) ≤ 480 := by
  let c := decodedChildren a rest
  obtain ⟨u,first,body,path,read,remaining,bound⟩ := integerField e z rest h ok kind fresh
  have budget := fun charge => numberCost charge os.profile a.b cur wire key v xs q.limits kind (bound charge)
  rw [integerAccept kind _ _ fresh]
  cases dec : integerValue v with
  | none =>
    rw [dec] at read
    exact ⟨u,by rw [numberLog,dec];exact path,read,budget⟩
  | some n =>
    rw [dec,ValueAt] at read
    obtain ⟨start,args,val⟩ := read
    obtain ⟨w,r,found,data⟩ := findLimit e c start args val kind.known
    obtain ⟨w',r',finish⟩ := applyLimit e c found data kind
    change Applied a w' first (cursorAt a.b xs) body {q with seen := key :: q.seen}
      (integer q.limits key n.val) at finish
    cases test : integer q.limits key n.val with
    | none =>
      rw [test,Applied] at finish
      refine ⟨w',?_,?_,budget⟩
      · simp only [numberLog,dec,test]
        exact (path.append r).append r'
      · simp only [bind,Option.bind,test,AfterField]
        exact finish
    | some l' =>
      rw [test,Applied] at finish
      obtain ⟨t,lastStep,done⟩ := resumeLoop e c finish.1 finish.2 remaining
      refine ⟨t,?_,?_,budget⟩
      · simp only [numberLog,dec,test]
        exact ((path.append r).append r').append lastStep
      · simp only [bind,Option.bind,test,pure,AfterField]
        exact done

theorem numericSteps (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (rest : Children Cpu) (layout : a.b = d.b) (ctx : PublicContext (peerContext a) (peerContext d)) :
    Iterates a d rest numeric 240 := by
  intro s t cur wire y q q' key v val xs ys left right start pub ok ok' sz value kind
  rcases kind with simpleID|⟨scalar,fresh⟩
  · obtain ⟨log,u,u',path,path',h,h',bound⟩ :=
      simpleSteps e f z w rest layout ctx left right start pub ok ok' sz value simpleID
    exact ⟨log,u,u',path,path',h,h',fun charge => by have := bound charge;omega⟩
  have eq := integer_args scalar.known scalar.scalar value
  subst val
  have other : key ∉ q'.seen := by rw [← erased_seen start];exact fresh
  obtain ⟨u,path,h,bound⟩ := numberField e z rest left ok scalar fresh
  obtain ⟨u',path',h',_⟩ := numberField f w rest right ok' scalar other
  obtain ⟨v',ys',match',tail⟩ := matching_field pub ok
  rw [ok'] at match'
  cases match'
  have same : numberLog rest.Log os.profile a.b cur wire key v xs q.limits =
      numberLog rest.Log os.profile d.b cur y key v ys q'.limits := by
    rw [numberLog,numberLog,integerLog_public rest.Log os.profile a.b cur pub ok tail,
      layout,erased_limits start]
  rw [← same] at path'
  exact ⟨_,u,u',path,path',h,h',fun charge => by have := bound charge;omega⟩

theorem numericRuns (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (rest : Children Cpu) (layout : a.b = d.b)
    (ctx : PublicContext (peerContext a) (peerContext d))
    (pub : PublicWire (peerContext a) (peerContext d) (incomingWire a.b (bytes a.initial.mem)) (incomingWire d.b (bytes d.initial.mem)))
    (stop : Stops numeric (peerContext a) {} (incomingWire a.b (bytes a.initial.mem))) :
    ∃ log t u, Rejected a rest log t ∧ Rejected d rest log u ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge) log ≤
        240 * (incomingWire a.b (bytes a.initial.mem)).length + 336 :=
  stoppedRuns e f z w rest layout ctx (numericSteps e f z w rest layout ctx) pub stop

end Quic.TPRead.X86_64
