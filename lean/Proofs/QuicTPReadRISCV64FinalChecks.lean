import Proofs.QuicTPReadRISCV64Fields
import Proofs.QuicTPReadScan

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


def Scanned (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) : Option Pending → Prop
  | none => AtError l a s
  | some q => LoopAt l a s 66 a.b.stop [] q

theorem scanLoop {result : Option Pending} (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (g : CIDGrant a) (g' : CIDGrant d) (cp : CopyGrant a) (cp' : CopyGrant d) (layout : a.b = d.b)
    (ctx : PublicContext (peerContext a) (peerContext d))
    (stop : Scan (peerContext a) q wire result)
    (pub : PublicWire (peerContext a) (peerContext d) wire y)
    (start : erase q = erase q')
    (left : LoopAt l a s 66 cur wire q) (right : LoopAt k d t 66 cur y q') :
    ∃ log : List (Observation Trace), ∃ u u' result',
      Route engine .linuxRV a.b (readerChildren a) log s u ∧
      Route engine .linuxRV d.b (readerChildren d) log t u' ∧
      Scanned l a u result ∧ Scanned k d u' result' ∧ Scan (peerContext d) q' y result' ∧
      result.map erase = result'.map erase ∧
      cost charge log ≤ 240 * wire.length + 288 := by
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
    · exact Nat.zero_le _
  | @malformed q wire ne bad =>
    obtain ⟨out,other,eq⟩ := (Scan.malformed (c := peerContext a) (q := q) ne bad).paired ctx pub start
    have outEq : out = none := by cases out <;> simp_all only [Option.map_some,Option.map_none,reduceCtorEq]
    subst out
    obtain ⟨log,u,u',path,path',l₁,r₁,bound⟩ := rejectSuffix e f z w (cidChildren a (copyChildren a)) layout pub bad left right
      (fun empty => (ne empty).elim)
    have cidPath : Route engine .linuxRV d.b
        (decodedChildren d (cidChildren d (copyChildren a))) log t u' :=
      Route.rebindCID (rest := copyChildren a) (run := decoderReturn d) (witness := decoderWitness d)
        (old := cidReturn a) (cert := cidWitness a) (n := 288)
        (cidReturn d) (cidWitness d) path' (bound _)
    have rebound : Route engine .linuxRV d.b (readerChildren d) log t u' :=
      Route.rebindCopy (run := decoderReturn d) (witness := decoderWitness d)
        (cid := cidReturn d) (cert := cidWitness d) (old := copyReturn a) (check := copyWitness a)
        (n := 288) (copyReturn d) (copyWitness d) cidPath (bound _)
    exact ⟨log,u,u',none,path,rebound,⟨_,_,_,l₁⟩,⟨_,_,_,r₁⟩,other,rfl,
      Nat.le_trans (bound (cidCharge List.length)) (by omega)⟩
  | @rejected q wire key v xs ok failure =>
    obtain ⟨val,ys,ok',sz,value,_⟩ := matchingValue pub ok
    obtain ⟨log,u,u',path,path',l₁,r₁,bound⟩ := allSteps e f z w g g' cp cp' layout ctx left right start pub ok ok' sz value
    have eq := erased_accept ctx start sz value
    rw [failure] at eq l₁
    cases b : accept (peerContext d) q' key val with
    | some _ => simp [b] at eq
    | none =>
      rw [b] at r₁
      refine ⟨log,u,u',none,path,path',l₁,r₁,.rejected ok' b,rfl,?_⟩
      have := Nat.mul_le_mul_left 240 (field_bound ok)
      rw [Nat.add_assoc,Nat.mul_add] at this
      omega
  | @next q wire key v xs next result ok pass _ ih =>
    obtain ⟨val,ys,ok',sz,value,tail⟩ := matchingValue pub ok
    obtain ⟨log,u,u',path,path',l₁,r₁,bound⟩ := allSteps e f z w g g' cp cp' layout ctx left right start pub ok ok' sz value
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
      obtain ⟨suffix,v₁,v₂,out,p₁,p₂,end₁,end₂,other,same,budget⟩ := ih tail eq l₁ r₁
      refine ⟨_,_,_,out,path.append p₁,path'.append p₂,end₁,end₂,.next ok' b other,same,?_⟩
      erw [costAppend]
      have := Nat.mul_le_mul_left 240 (field_bound ok)
      rw [Nat.add_assoc,Nat.mul_add] at this
      omega

end Quic.TPRead.RISCV64
