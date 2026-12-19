import Proofs.QuicTPReadARM64TokenPath
import Proofs.QuicTPReadScan

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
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

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


variable {q q' : Pending} {y : Wire} {d : Invocation os} {k : Load os.profile}


def Scanned (a : Invocation os) (s : Arm64.State) : Option Pending → Prop
  | none => AtError a s
  | some q => LoopAt a s 92 a.b.stop [] q

theorem scanLoop {result : Option Pending} (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (g : CIDGrant a) (g' : CIDGrant d) (rest : Children Arm64.State) (layout : a.b = d.b)
    (ctx : PublicContext (peerContext a) (peerContext d))
    (stop : Scan (peerContext a) q wire result)
    (pub : PublicWire (peerContext a) (peerContext d) wire y)
    (start : erase q = erase q')
    (left : LoopAt a s 92 cur wire q) (right : LoopAt d t 92 cur y q') :
    ∃ log : List (Observation (Sum (List Quic.Vget.TraceEvent) (Sum CIDTrace rest.Log))), ∃ u u' result',
      Route engine os.profile a.b (decodedChildren a (cidChildren a rest)) log s u ∧
      Route engine os.profile d.b (decodedChildren d (cidChildren d rest)) log t u' ∧
      Scanned a u result ∧ Scanned d u' result' ∧ Scan (peerContext d) q' y result' ∧
      result.map erase = result'.map erase ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge (cidCharge charge)) log ≤ 240 * wire.length + 288 := by
  induction stop generalizing s t y q' cur with
  | empty =>
    have nil : y = [] := List.length_eq_zero_iff.mp pub.size.symm
    subst y
    have stop := left.mem.unread.end_iff.mpr rfl
    have stop' := right.mem.unread.end_iff.mpr rfl
    rw [stop] at left
    rw [stop'] at right
    refine ⟨[],s,t,some q',?_,?_,left,right,.empty,congrArg some start,?_⟩
    · exact Route.block (es := []) (.nil _) (by simp)
    · exact Route.block (es := []) (.nil _) (by simp)
    · intro charge;exact Nat.zero_le _
  | @malformed q wire ne bad =>
    obtain ⟨out,other,eq⟩ := (Scan.malformed (c := peerContext a) (q := q) ne bad).paired ctx pub start
    have outEq : out = none := by cases out <;> simp_all only [Option.map_some,Option.map_none,reduceCtorEq]
    subst out
    obtain ⟨log,u,u',path,path',l₁,r₁,bound⟩ := rejectSuffix e f z w (cidChildren a rest) layout pub bad left right
      (fun empty => (ne empty).elim)
    have rebound : Route engine os.profile d.b (decodedChildren d (cidChildren d rest)) log t u' :=
      Route.rebindCID (rest := rest) (run := decoderReturn d) (witness := decoderWitness d)
        (old := cidReturn a) (cert := cidWitness a) (n := 288)
        (cidReturn d) (cidWitness d) path' (bound _)
    exact ⟨log,u,u',none,path,rebound,⟨_,_,_,l₁⟩,⟨_,_,_,r₁⟩,other,rfl,
      fun charge => Nat.le_trans (bound (cidCharge charge)) (by omega)⟩
  | @rejected q wire key v xs ok failure =>
    obtain ⟨val,ys,ok',sz,value,_⟩ := matchingValue pub ok
    obtain ⟨log,u,u',path,path',l₁,r₁,bound⟩ := allSteps e f z w g g' rest layout ctx left right start pub ok ok' sz value
    have eq := erased_accept ctx start sz value
    rw [failure] at eq l₁
    cases b : accept (peerContext d) q' key val with
    | some _ => simp [b] at eq
    | none =>
      rw [b] at r₁
      refine ⟨log,u,u',none,path,path',l₁,r₁,.rejected ok' b,rfl,?_⟩
      intro charge
      have := Nat.mul_le_mul_left 240 (field_bound ok)
      rw [Nat.add_assoc,Nat.mul_add] at this
      have := bound charge
      omega
  | @next q wire key v xs next result ok pass _ ih =>
    obtain ⟨val,ys,ok',sz,value,tail⟩ := matchingValue pub ok
    obtain ⟨log,u,u',path,path',l₁,r₁,bound⟩ := allSteps e f z w g g' rest layout ctx left right start pub ok ok' sz value
    have eq := erased_accept ctx start sz value
    rw [pass] at eq l₁
    cases b : accept (peerContext d) q' key val with
    | none => simp [b] at eq
    | some next' =>
      rw [b] at r₁
      simp only [b,Option.map_some,Option.some.injEq] at eq
      change LoopAt d u' 92 (cursorAt d.b ys) ys next' at r₁
      have cursor : cursorAt d.b ys = cursorAt a.b xs := by
        rw [cursorAt,cursorAt,layout,tail.size]
      rw [cursor] at r₁
      obtain ⟨suffix,v₁,v₂,out,p₁,p₂,end₁,end₂,other,same,budget⟩ := ih tail eq l₁ r₁
      refine ⟨_,_,_,out,path.append p₁,path'.append p₂,end₁,end₂,.next ok' b other,same,?_⟩
      intro charge
      erw [costAppend]
      have := Nat.mul_le_mul_left 240 (field_bound ok)
      rw [Nat.add_assoc,Nat.mul_add] at this
      have := bound charge
      have := budget charge
      omega

end Quic.TPRead.ARM64
