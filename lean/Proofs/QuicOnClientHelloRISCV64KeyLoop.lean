import Proofs.QuicOnClientHelloRISCV64KeyDecision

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
open Quic.OnEE (extension_size)

def keysLog (p : Profile) (b : Buffers) (α : Type) :
    Nat → Address → Nat → Option Share → Wire → List (Observation (Sum (List Rd16.TraceEvent) α))
  | 0, _, _, _, _ => []
  | fuel+1, cur, off, prior, wire =>
    if wire = [] then (entryTestLog .shares p b).map Observation.step
    else match OnEE.extension wire with
    | none => badKeyLog p b cur wire.length α
    | some (tag,key,tail) =>
      visitKeyLog p b cur α {share := prior} tag key.length ++
        keysLog p b α fuel (endOf (cur+4) key) (off+4+key.length)
          (choose prior tag (off+4) key.length) tail

theorem publicKeys {α : Type} (p : Profile) (b : Buffers) (cur : Address) (off : Nat)
    (prior : Option Share) (fuel : Nat) {wire other : Wire} (same : PublicShares wire other) :
    keysLog p b α fuel cur off prior wire = keysLog p b α fuel cur off prior other := by
  induction same generalizing cur off prior fuel with
  | @stop u v size _ l r =>
    cases fuel with
    | zero => rfl
    | succ fuel =>
      have empty : u = [] ↔ v = [] := by rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,size]
      simp only [keysLog,empty,l,r,size]
  | @next u v tag x y tail tail' l r size _ ih =>
    cases fuel with
    | zero => rfl
    | succ fuel =>
      have lx : u ≠ [] := by intro eq; subst u; contradiction
      have ly : v ≠ [] := by intro eq; subst v; contradiction
      simp only [keysLog,if_neg lx,if_neg ly,l,r,endOf,size]
      rw [ih]

theorem keysCost {α : Type} (p : Profile) (b : Buffers) (cur : Address)
    (off : Nat) (prior : Option Share) (fuel : Nat) (wire : Wire) (charge : α → Nat) :
    cost (wordCharge charge) (keysLog p b α fuel cur off prior wire) ≤ 32*wire.length + 160 := by
  induction fuel generalizing cur off prior wire with
  | zero => rw [keysLog];exact Nat.zero_le _
  | succ fuel ih =>
    rw [keysLog]
    split
    · rw [costSteps]
      exact Nat.le_trans (show (entryTestLog .shares p b).length ≤ 160 from Nat.le_of_ble_eq_true rfl)
        (by omega)
    cases read : OnEE.extension wire with
    | none =>
      have small : cost (wordCharge charge) (badKeyLog p b cur wire.length α) ≤ 160 := by
        unfold badKeyLog
        repeat' split
        all_goals
          simp only [shortKeySizeLog,beforeKeySizeLog,keyReadLog,keyHeaderLog,elementLog,
            safeLog,fieldLog,decodeLog,costAppend,costSteps,costNested,wordCharge]
          exact Nat.le_of_ble_eq_true rfl
      exact Nat.le_trans small (by omega)
    | some fields =>
      obtain ⟨tag,key,tail⟩ := fields
      have := extension_size read
      simp only [costAppend]
      have := visitKeyCost p b cur {share := prior} tag key.length charge
      have := ih (endOf (cur+4) key) (off+4+key.length) (choose prior tag (off+4) key.length) tail
      omega

theorem keyLoop (e : Loaded l a) (room : a.b.lengthRoom) (z : DecoderImage a)
    (rest : Children RAMMachine) (fuel off : Nat) {wire : Wire}
    (h : EntriesAt l a s (loopPC .shares) cur last wire ys q mark)
    (pos : cur = a.b.start + BitVec.ofNat 64 off) (fits : ShareFits off q.share)
    (enough : wire.length / 4 < fuel) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (keysLog .linuxRV a.b rest.Log fuel cur off q.share wire) s t ∧
      Offered l a t last ys mark ((shares fuel off q.share wire).map (fun best => {q with share := best})) := by
  induction fuel generalizing s cur wire q off with
  | zero => omega
  | succ fuel ih =>
    rw [keysLog]
    cases wire with
    | nil =>
      rw [if_pos rfl]
      exact endEntries .shares e (decodedChildren a rest) h
    | cons b bs =>
      rw [if_neg (by simp)]
      cases read : OnEE.extension (b::bs) with
      | none =>
        simp only [shares,read,Bind.bind,Option.bind]
        exact badKey e room z rest h (by simp) read
      | some fields =>
        obtain ⟨tag,key,tail⟩ := fields
        have := extension_size read
        obtain ⟨u,step,more⟩ := visitKey e room z rest h pos fits read
        have loc : endOf (cur+4) key = a.b.start + BitVec.ofNat 64 (off+4+key.length) := by
          simp only [endOf,pos,BitVec.ofNat_add,BitVec.add_assoc]
          rfl
        have valid : ShareFits (off+4+key.length) (chooseKey q tag (off+4) key.length).share :=
          chooseFits (fits.extend (show off ≤ off+4 by omega)) _ _
        obtain ⟨t,run,done⟩ := ih (off+4+key.length) more loc valid (by omega)
        simp only [shares,read,Bind.bind,Option.bind]
        exact ⟨t,step.append run,done⟩

end Quic.OnClientHello.RISCV64.Inner
